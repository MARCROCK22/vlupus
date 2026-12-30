package ide

import (
	"fmt"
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
	if len(renamed) == 0 {
		return nil
	}
	var files, all []string
	for _, o := range renamed {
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
	found := make([]map[string][]string, len(files)) // the structs that have each column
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
			table := w.DeclOf(p, t)
			if table == nil || table.Kind != sema.StructObj || seen[table] {
				continue
			}
			seen[table] = true
			columns, more := columnsOf(w, p, t, renamed)
			for _, column := range columns {
				found[i][column] = append(found[i][column], table.Name)
			}
			list = append(list, more...)
		}
	})
	tables := map[string][]string{}
	for _, f := range found {
		for column, in := range f {
			tables[column] = append(tables[column], in...)
		}
	}
	for column, in := range tables {
		slices.Sort(in)
		in = slices.Compact(in)
		more := ""
		if n := len(in); n > 3 {
			in, more = in[:3], fmt.Sprintf(" and %d more", n-3)
		}
		notes = append(notes, fmt.Sprintf("`%s` is also a column of `%s`%s: in a database that already exists it keeps that name, and the queries with the new one fail. Change it there too, or write @[sql: '%s'] after the field.",
			column, strings.Join(in, "`, `"), more, column))
	}
	slices.Sort(notes)
	return notes
}

// columnsOf returns the names that some fields have as columns of the table of the struct t, and
// the types of the rows of other tables that V reads with those of this one. V puts there the
// fields of the structs that it embeds, but not what these embed.
func columnsOf(w *sema.World, p *sema.Package, t sema.Type, fields []*sema.Object) (out []string, others []sema.Type) {
	add := func(before string, m sema.Member) {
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
		if slices.ContainsFunc(fields, m.Obj.Same) {
			out = append(out, before+m.Name)
		}
	}
	for _, m := range w.Fields(p, t) {
		if m.Obj != nil && m.Obj.Kind == sema.FieldObj {
			add("", m)
			continue
		}
		for _, in := range w.Fields(p, m.Type) {
			if in.Obj != nil && in.Obj.Kind == sema.FieldObj {
				add(m.Name+".", in)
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
