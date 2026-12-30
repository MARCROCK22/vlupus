package ide

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// columns tells which columns are called like the renamed fields. V takes their names from the
// fields, but the databases that exist already do not change with the program: the queries
// about them fail when it runs.
func (r *renamer) columns(renamed []*sema.Object) (notes []string) {
	renamed = slices.DeleteFunc(slices.Clone(renamed), func(o *sema.Object) bool {
		return o.Kind != sema.FieldObj || o.Owner == nil || o.Owner.Kind != sema.StructObj || !o.NamesColumn()
	})
	for column, in := range r.tables(renamed, func(add func(string), t table) {
		for _, c := range t.columns {
			if slices.ContainsFunc(renamed, c.field.Same) {
				add(c.name)
			}
		}
	}) {
		notes = append(notes, fmt.Sprintf("`%s` is also a column of %s: in a database that already exists it keeps that name, and the queries with the new one fail. Change it there too, or write @[sql: '%s'] after the field.",
			column, listed(in), column))
	}
	slices.Sort(notes)
	return notes
}

// tableNames is columns for a struct: V also takes from it the name of its table, and those of
// its columns in the tables of the structs that embed it. These can also embed another name of it.
func (r *renamer) tableNames(renamed []*sema.Object) (notes []string) {
	renamed = slices.DeleteFunc(slices.Clone(renamed), func(o *sema.Object) bool { return o.Kind != sema.StructObj && o.Kind != sema.AliasObj || o.Lang != "" })
	const itself = "" // which is no column
	found := r.tables(renamed, func(add func(string), t table) {
		if slices.ContainsFunc(renamed, t.of.Same) {
			if name := t.of.Table(); name != "" && name != strings.ToLower(r.name) {
				add(itself)
			}
		}
		for _, c := range t.columns {
			if c.in != nil && c.field.NamesColumn() && slices.ContainsFunc(renamed, c.in.Same) {
				add(c.name)
			}
		}
	})
	if in := found[itself]; in != nil {
		name := strings.ToLower(in[0])
		notes = append(notes, fmt.Sprintf("`%s` is also the table `%s`: in a database that already exists it keeps that name, and the queries with the new one fail. Change it there too, or write @[table: '%s'] before the struct.",
			in[0], name, name))
	}
	delete(found, itself)
	if len(found) == 0 {
		return notes
	}
	columns := slices.Sorted(maps.Keys(found))
	var in []string
	for _, tables := range found {
		in = append(in, tables...)
	}
	slices.Sort(in)
	in = slices.Compact(in)
	if len(columns) == 1 {
		return append(notes, fmt.Sprintf("`%s` is also a column of %s, with the name of the struct: in a database that already exists it keeps it, and the queries with the new one fail. Change it there too, or write @[sql: '%s'] after the field.",
			columns[0], listed(in), columns[0]))
	}
	return append(notes, fmt.Sprintf("%s are also columns of %s, with the name of the struct: in a database that already exists they keep it, and the queries with the new one fail. Change them there too, or write their names after the fields, as @[sql: '%s'].",
		listed(columns), listed(in), columns[0]))
}

// listed writes some names, the first three if there are many.
func listed(names []string) string {
	more := ""
	if n := len(names); n > 3 {
		names, more = names[:3], fmt.Sprintf(" and %d more", n-3)
	}
	return "`" + strings.Join(names, "`, `") + "`" + more
}

// table is a struct that a query uses as one.
type table struct {
	of      *sema.Object
	columns []column
}

type column struct {
	name  string
	field *sema.Object
	in    *sema.Object // the struct that the table embeds and has the field, nil if it is its own
}

// tables looks at the tables of the programs that use some objects. names adds what it finds in
// one, and the answer has the structs of the tables where each was found.
func (r *renamer) tables(objs []*sema.Object, names func(add func(string), t table)) map[string][]string {
	if len(objs) == 0 {
		return nil
	}
	var files, all []string
	for _, o := range objs {
		if !everywhere(r.s, o) && importable(r.s, o) == "" { // it is a program of a file
			files = append(files, o.Pkg.Key)
			continue
		}
		if all == nil {
			all = r.s.Naming(r.ctx, r.roots, []string{r.path}, "sql", "new_query")
		}
		files = append(files, seeing(r.s, slices.Clone(all), o)...)
	}
	slices.Sort(files)
	files = slices.Compact(files)
	found := make([]map[string][]string, len(files))
	cache.Parallel(len(files), func(i int) {
		if r.ctx.Err() != nil {
			return
		}
		w, p, u := r.s.PackageOf(files[i])
		if p == nil {
			return
		}
		var list []sema.Type
		for _, x := range tablesIn(r.s.File(files[i]).Unit().File) {
			list = append(list, w.Named(p, u, x))
		}
		found[i] = map[string][]string{}
		seen := map[*sema.Object]bool{}
		for len(list) > 0 {
			t := list[0]
			list = list[1:]
			of := w.DeclOf(p, t)
			if of == nil || of.Kind != sema.StructObj || seen[of] {
				continue
			}
			seen[of] = true
			columns, more := columnsOf(w, p, t)
			names(func(name string) { found[i][name] = append(found[i][name], of.Name) }, table{of, columns})
			list = append(list, more...)
		}
	})
	out := map[string][]string{}
	for _, f := range found {
		for name, in := range f {
			out[name] = append(out[name], in...)
		}
	}
	for name, in := range out {
		slices.Sort(in)
		out[name] = slices.Compact(in)
	}
	return out
}

// columnsOf returns the columns of the table of the struct t, and the types of the rows of other
// tables that V reads with those of this one. V puts there the fields of the structs that it
// embeds, but not what these embed.
func columnsOf(w *sema.World, p *sema.Package, t sema.Type) (out []column, others []sema.Type) {
	add := func(in *sema.Object, m sema.Member) {
		if m.Obj.Column() == "" {
			return
		}
		of := w.Under(p, sema.Strip(m.Type))
		switch list := of.(type) {
		case nil, *sema.Fixed:
			return
		case *sema.Array: // it has no column: the other table says of which row each is
			others = append(others, list.Elem)
			return
		}
		if o := w.DeclOf(p, of); o != nil && o.Kind == sema.StructObj && (o.Name != "Time" || o.Pkg.Name != "time") {
			others = append(others, of)
		}
		name := m.Name
		if in != nil {
			name = in.Name + "." + name
		}
		out = append(out, column{name, m.Obj, in})
	}
	for _, m := range w.Fields(p, t) {
		if m.Obj == nil {
			continue
		}
		if m.Obj.Kind == sema.FieldObj {
			add(nil, m)
			continue
		}
		for _, f := range w.Fields(p, m.Type) {
			if f.Obj != nil && f.Obj.Kind == sema.FieldObj {
				add(m.Obj, f)
			}
		}
	}
	return out, others
}

// tablesIn returns what a file uses as a table: in a block of `sql`, or in orm.new_query[User](db).
func tablesIn(f *syntax.File) (out []syntax.Expr) {
	for _, d := range f.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.SqlStmt:
				if n.Table != nil {
					out = append(out, n.Table)
				}
				out = append(out, n.Joined...)
			case *syntax.Index:
				if fn, ok := n.X.(*syntax.Selector); ok && fn.Sel.Name == "new_query" && len(n.Args) == 1 {
					if m, ok := fn.X.(*syntax.Ident); ok && m.Name == "orm" {
						out = append(out, n.Args[0])
					}
				}
			}
			return true
		})
	}
	return out
}
