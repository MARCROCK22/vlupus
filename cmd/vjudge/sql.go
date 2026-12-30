package main

import (
	"context"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// V says nothing about the names in a block of sql, but in the C that it writes each query
// has its table and the columns that it names, by what they are for. Those of vlupus have to
// be the same. And V has to refuse a column that does not exist where vlupus does.
func init() {
	tracks["sql"] = func(c *corpus, r *report) error {
		s := cache.New(project.Detect(c.root))
		programs := map[string][]string{}
		for _, path := range c.files {
			if f := s.File(path); strings.Contains(f.Text(), "sql") && len(statementsIn(f.Unit().File)) > 0 {
				if _, pkg, _ := s.PackageOf(path); pkg != nil {
					programs[pkg.Key] = append(programs[pkg.Key], path)
				} else {
					r.bad("no package", c.rel(path), "")
				}
			}
		}
		keys := slices.Sorted(maps.Keys(programs))
		v := compiler{root: c.root, longest: usual}
		names := make([][]wrongColumn, len(keys))
		cache.Parallel(len(keys), func(i int) {
			flags := vflags(s.File(programs[keys[i]][0]).Text())
			text, why := v.toC(keys[i], flags...)
			if strings.Contains(why, "shared library") { // it is a module
				text, why = v.toC(keys[i], append(flags, "-shared")...)
			}
			q := &queries{c: c, r: r, s: s, list: queriedIn(text), seen: map[wrongColumn]bool{}}
			for _, path := range programs[keys[i]] {
				q.file(keys[i], path, why)
			}
			for _, a := range q.list {
				if a.verb == "" {
					r.bad("a query of V that the judge does not understand", c.rel(keys[i]), "%s %v: %s", a.table, a.names, a.text)
				} else if !a.used {
					r.nothing("queries of the modules that the program imports", 1)
				}
			}
			for x := range q.seen {
				names[i] = append(names[i], x)
			}
		})
		all := slices.Concat(names...)
		cache.Parallel(len(all), func(i int) { all[i].judge(c, r, s, v, i) })
		return nil
	}
}

// wrongColumn is the name of a column to change into one that does not exist.
type wrongColumn struct {
	program, path, what, name string
	end                       int
}

// judge compares what V and vlupus say of the program with the other name.
func (x wrongColumn) judge(c *corpus, r *report, s *cache.Snapshot, v compiler, i int) {
	f := s.File(x.path)
	at := place(c, x.path, f.Lines(), x.end-len(x.name))
	edited := f.Edited(x.end, x.end, "zz")
	if x.program != x.path {
		r.skip("wrong columns in modules, which other programs import", 1)
		return
	}
	dir, base := filepath.Split(x.path)
	program := filepath.Join(dir, fmt.Sprintf("zz%d_%s", i, base))
	defer os.Remove(program)
	if err := os.WriteFile(program, []byte(edited.Text()), 0o644); err != nil {
		r.bad("no file", at, "%v", err)
		return
	}
	_, why := v.toC(program, vflags(edited.Text())...)
	ours := ""
	for _, d := range ide.Diagnostics(s.WithEdited(edited, 1), x.path) {
		if d.Severity == sema.Error && d.Span.Pos() <= x.end && x.end <= d.Span.End() {
			ours = d.Msg
		}
	}
	switch {
	case strings.HasPrefix(why, silent):
		r.bad("V does not answer", at, "%s: %s", x.name, why)
	case ours == "" && why == "":
		r.ok("a wrong column that both accept: "+x.what, 1)
	case ours == "":
		r.miss("a wrong column of "+x.what+": "+why, at, "%s", x.name)
	case why == "":
		r.bad("V accepts a wrong column of "+x.what, at, "%s: %s", x.name, ours)
	default:
		r.ok("a wrong column that both refuse: "+x.what, 1)
	}
}

// toC returns the C that V writes for a program, or why it does not.
func (v compiler) toC(what string, flags ...string) (text, why string) {
	out := filepath.Join(os.TempDir(), fmt.Sprintf("judge%x.c", hash(what)))
	defer os.Remove(out)
	ctx, cancel := context.WithTimeout(context.Background(), v.longest)
	defer cancel()
	cmd := exec.CommandContext(ctx, filepath.Join(v.root, "v"), append(flags, "-gc", "none", "-no-skip-unused", "-o", out, what)...)
	cmd.Dir = v.root
	cmd.Env = append(os.Environ(), "VCOLORS=never", "VMODULES="+filepath.Join(v.root, "none"))
	said, err := cmd.CombinedOutput()
	b, _ := os.ReadFile(out)
	if len(b) > 0 {
		return string(b), ""
	}
	if msg := refusal(string(said)); msg != "" {
		return "", general(msg)
	}
	return "", silent + fmt.Sprint(err)
}

// refusal is the first error in what V says. Those it finds when it writes the C have no place,
// and come after a line that counts them.
func refusal(said string) string {
	counted := false
	for line := range strings.Lines(said) {
		line = strings.TrimSpace(line)
		if _, msg, ok := strings.Cut(line, "error: "); ok {
			return msg
		}
		if counted && line != "" {
			return line
		}
		counted = counted || strings.HasPrefix(line, "type checker found ") && strings.HasSuffix(line, " error(s):")
	}
	return ""
}

// silent is what toC says before how V ended, if it does not say why.
const silent = "without an error: "

// queried is a query as V writes it in C.
type queried struct {
	verb, table string
	// names has the columns by what they are for: select, on, where, set, order, of what it
	// computes, data of a dynamic one or one with a join, and math of a value that begins with
	// its column.
	names map[string][]string
	fault string // what it fails with when it runs
	used  bool
	text  string // of C
}

// nameInC is a name in the C, and where it is.
type nameInC struct {
	at   int
	name string
}

var (
	texts   = regexp.MustCompile(`_SL\((_str_\d+), ("(?:[^"\\]|\\.)*"), \d+\)`)
	begins  = regexp.MustCompile(`orm__(new_query|v_sql_create_table|v_sql_drop_table)_T_(\w+)\(|orm__v_sql_query_data_add\(|orm__InfixType\)\{\.name = (_str_\d+)`)
	method  = regexp.MustCompile(`orm__QueryBuilder_\w+__([a-z_]+)\($`)
	kept    = regexp.MustCompile(`(\w+) = $`)
	aText   = regexp.MustCompile(`_str_\d+`)
	compare = regexp.MustCompile(`([\w.]+) (?:=|<>|<|>|<=|>=|IN|NOT IN|LIKE|ILIKE|IS) `)
)

// partner returns where the parenthesis that is open before at is closed, or where stop is
// before that.
func partner(c string, at int, stop ...byte) int {
	for depth := 0; at < len(c); at++ {
		b := c[at]
		if depth == 0 && slices.Contains(stop, b) {
			return at
		}
		switch b {
		case '"', '\'':
			for at++; at < len(c) && c[at] != b; at++ {
				if c[at] == '\\' {
					at++
				}
			}
		case '(', '{', '[':
			depth++
		case ')', '}', ']':
			if depth == 0 {
				return at
			}
			depth--
		}
	}
	return len(c)
}

// queriedIn lists the queries in the C of a program.
func queriedIn(c string) (list []*queried) {
	text := map[string]string{}
	for _, m := range texts.FindAllStringSubmatch(c, -1) {
		text[m[1]], _ = strconv.Unquote(m[2])
	}
	names := func(s string) (out []string) {
		for _, n := range aText.FindAllString(s, -1) {
			out = append(out, text[n])
		}
		return out
	}
	var data, math []nameInC // they are written before the query that has them, or in it
	for _, m := range begins.FindAllStringSubmatchIndex(c, -1) {
		if m[6] >= 0 {
			math = append(math, nameInC{m[6], text[c[m[6]:m[7]]]})
		} else if at := partner(c, m[1], ',') + 2; m[2] < 0 && text[aText.FindString(c[at:partner(c, at, ',')])] != "" {
			data = append(data, nameInC{at, text[c[at:partner(c, at, ',')]]})
		}
	}
	slices.SortFunc(data, func(a, b nameInC) int { return a.at - b.at })
	take := func(from *[]nameInC, end int) (out []string) {
		n, _ := slices.BinarySearchFunc(*from, end, func(x nameInC, end int) int { return x.at - end })
		for _, x := range (*from)[:n] {
			out = append(out, x.name)
		}
		*from = (*from)[n:]
		return out
	}
	for _, m := range begins.FindAllStringSubmatchIndex(c, -1) {
		if m[2] < 0 {
			continue
		}
		a := &queried{table: c[m[4]:m[5]], names: map[string][]string{}}
		add := func(what string, n []string) { a.names[what] = append(a.names[what], n...) }
		switch c[m[2]:m[3]] {
		case "v_sql_create_table":
			a.verb = "create"
		case "v_sql_drop_table":
			a.verb = "drop"
		}
		from, to := m[0], partner(c, m[1])
		if strings.HasPrefix(c[to:], ") {") || a.verb == "" && strings.HasPrefix(c[to:], ");") {
			continue // where it is declared
		}
		hasData := false
		for a.verb == "" { // what is called with it, from the inside
			before := c[max(0, from-300):from]
			f := method.FindStringSubmatch(before)
			if f == nil {
				v := kept.FindStringSubmatch(before)
				if v == nil {
					break
				}
				next := strings.Index(c[to:], "("+v[1]+",") // it goes on in another line
				if next < 0 {
					break
				}
				from = to + next + 1
				to = from + len(v[1]) - 1
				continue
			}
			from -= len(f[0])
			args := c[to+1 : partner(c, to+1)]
			to += 1 + len(args)
			n := names(args)
			switch f[1] {
			case "v_sql_select_fields", "v_sql_select_qualified_fields":
				add("select", n)
			case "v_sql_join_from":
				add("on", n[len(n)-2:])
			case "v_sql_where_condition":
				for _, x := range compare.FindAllStringSubmatch(n[0]+" ", -1) {
					add("where", x[1:])
				}
			case "v_sql_where_query_data", "v_sql_where_mapped_query_data", "v_sql_qualified_where_query_data", "v_sql_set_query_data":
				hasData = true
			case "v_sql_order":
				add("order", n[:1])
			case "v_sql_set_primitive":
				add("set", n[:1])
			case "v_sql_error":
				a.fault = n[0]
			case "sum", "avg", "min", "max":
				add("of", n)
				a.verb = f[1]
			case "count":
				a.verb = f[1]
			case "query":
				a.verb = "select"
			case "v_sql_update_many_and_zero":
				add("where", n[:1])
				add("set", n[1:])
				a.verb = "update"
			default:
				for _, verb := range []string{"insert", "upsert", "update", "delete"} {
					if strings.HasPrefix(f[1], "v_sql_"+verb) {
						a.verb = verb
					}
				}
			}
		}
		if hasData {
			add("data", take(&data, to))
		}
		add("math", take(&math, to))
		slices.Sort(a.names["math"]) // V writes them in another order than the conditions
		a.text = c[max(0, from-100):min(len(c), to+100)]
		list = append(list, a)
	}
	return list
}

// queries judges the blocks of sql of a program.
type queries struct {
	c    *corpus
	r    *report
	s    *cache.Snapshot
	in   *sema.Info
	list []*queried
	seen map[wrongColumn]bool
}

type sqlStatement struct {
	*syntax.SqlStmt
	apart   bool // it is in a $if
	generic bool // it is in a function for several types
	loop    bool // it is in a $for
}

func statementsIn(f *syntax.File) (out []sqlStatement) {
	for _, d := range f.Decls {
		fn, _ := d.(*syntax.FnDecl)
		generic := fn != nil && (len(fn.TypeParams) > 0 || fn.Receiver != nil && isGeneric(fn.Receiver.Type))
		var up []syntax.Node
		var visit func(n syntax.Node)
		visit = func(n syntax.Node) {
			up = append(up, n)
			if s, ok := n.(*syntax.SqlStmt); ok {
				loop := slices.ContainsFunc(up, func(n syntax.Node) bool { f, ok := n.(*syntax.ForIn); return ok && f.Comptime })
				out = append(out, sqlStatement{s, inIf(up), generic, loop})
			}
			syntax.Children(n, visit)
			up = up[:len(up)-1]
		}
		visit(d)
	}
	return out
}

// column is a place that names one.
type column struct {
	id  *syntax.Ident
	use *sema.Use
}

// is reports whether V calls it name: it writes the name of the field, or that of its column.
func (c column) is(name string) bool {
	name = name[strings.LastIndexAny(name, ".:")+1:]
	return name == c.id.Name || c.use != nil && c.use.Obj != nil && (name == c.use.Obj.Name || name == c.use.Obj.Column())
}

func (q *queries) column(x syntax.Expr) (out []column) {
	if s, ok := x.(*syntax.Selector); ok {
		x = s.Sel
	}
	if id, ok := x.(*syntax.Ident); ok {
		out = append(out, column{id, q.in.UseAt(id.Pos())})
	}
	return out
}

// columns lists those of a statement, by what they are for.
func (q *queries) columns(s sqlStatement) map[string][]column {
	out := map[string][]column{}
	add := func(what string, x syntax.Expr) { out[what] = append(out[what], q.column(x)...) }
	for _, x := range s.Columns {
		switch {
		case s.Table != nil && x.Pos() > s.Table.Pos():
			add("on", x)
		case s.Gives != "":
			add("of", x)
		default:
			add("select", x)
		}
	}
	for _, x := range s.By {
		add("order", x)
	}
	compared := func(what string, list []*syntax.Binary) {
		for _, b := range list {
			add(what, b.X)
			first := b.Y
			for y, ok := first.(*syntax.Binary); ok; y, ok = first.(*syntax.Binary) {
				first = y.X
			}
			if id, ok := first.(*syntax.Ident); ok && first != b.Y {
				if c := q.column(id)[0]; c.use != nil && c.use.Obj != nil && c.use.Obj.Kind == sema.FieldObj {
					out["math"] = append(out["math"], c)
				}
			}
		}
	}
	compared("set", s.Sets)
	if !s.Dynamic && len(s.Joined) > 0 {
		compared("data", s.Tests)
	} else if !s.Dynamic {
		compared("where", s.Tests)
	}
	for _, x := range s.Data {
		if id, ok := x.(*syntax.Ident); ok {
			x = q.stored(id)
		}
		if m, ok := x.(*syntax.MapLit); ok {
			for _, k := range m.Keys {
				tests(k, func(x syntax.Expr) { add("data", x) })
			}
		}
	}
	if s.Dynamic {
		compared("data", s.Tests)
	}
	slices.SortFunc(out["math"], func(a, b column) int { return strings.Compare(a.id.Name, b.id.Name) })
	return out
}

// stored returns the value that the variable id is declared with.
func (q *queries) stored(id *syntax.Ident) syntax.Expr {
	u := q.in.UseAt(id.Pos())
	if u == nil || u.Obj == nil {
		return nil
	}
	for _, n := range q.in.Unit.File.PathTo(u.Obj.Span.Pos()) {
		if d, ok := n.(*syntax.DefineStmt); ok && len(d.Vars) == 1 && d.Vars[0].Name.Pos() == u.Obj.Span.Pos() {
			return d.Rhs[0]
		}
	}
	return nil
}

// tests calls f for the columns in a condition of a dynamic query.
func tests(x syntax.Expr, f func(syntax.Expr)) {
	switch x := x.(type) {
	case *syntax.Paren:
		tests(x.X, f)
	case *syntax.Binary:
		if x.Op == syntax.AndAnd || x.Op == syntax.OrOr {
			tests(x.X, f)
			tests(x.Y, f)
		} else {
			f(x.X)
		}
	case *syntax.If:
		for _, b := range x.Branches {
			for _, s := range b.Body.Stmts {
				switch s := s.(type) {
				case *syntax.ExprStmt:
					tests(s.X, f)
				case *syntax.AssignStmt:
					f(s.Lhs[0])
				}
			}
		}
	}
}

func (q *queries) file(key, path, why string) {
	f := q.s.File(path)
	q.in = q.s.Check(path)
	q.words(f)
	colors := map[int]string{}
	for _, t := range ide.Tokens(q.s, path) {
		colors[t.Span.Pos()] = ide.TokenTypes[t.Type]
	}
	var left []sema.Diag // the queries that V leaves out, for vlupus
	for _, d := range q.in.Diags() {
		if d.Code == "sql" && d.Severity == sema.Warning && !strings.HasPrefix(d.Msg, "V does not read") {
			left = append(left, d)
		}
	}
	for _, s := range statementsIn(f.Unit().File) {
		at := place(q.c, path, f.Lines(), s.Pos())
		columns := q.columns(s)
		skip := func(why string, some map[string][]column) {
			n := 0
			for _, list := range some {
				n += len(list)
			}
			q.r.skip("columns of "+why, n)
		}
		if why != "" {
			q.r.skip("queries of a program that V does not compile: "+why, 1)
			skip("a program that V does not compile", columns)
			continue
		}
		verb := s.Verb
		if s.Gives != "" {
			verb = s.Gives
		}
		var table *sema.Object
		if s.Table != nil {
			x := s.Table
			if i, ok := x.(*syntax.Index); ok { // Row[int]
				x = i.X
			}
			if c := q.column(x); len(c) > 0 && c[0].use != nil {
				table = c[0].use.Obj
			}
		}
		if table == nil {
			q.r.bad("a query without a table", at, "%s", oneLiner(s.Text(f.Text())))
			continue
		}
		v := q.find(verb, table, columns)
		if v == nil {
			switch {
			case s.loop:
				q.r.skip("queries in a $for, which V leaves out", 1)
				skip("a query in a $for, which V leaves out", columns)
			case s.generic:
				q.r.skip("queries of a generic function that the program does not call", 1)
				skip("a generic function that the program does not call", columns)
			case s.apart:
				q.r.skip("queries in a $if", 1)
				skip("queries in a $if", columns)
			default:
				var close []string
				for _, a := range q.list {
					if !a.used && a.verb == verb && ofTable(a.table, table) {
						close = append(close, fmt.Sprint(a.names, a.fault))
					}
				}
				q.r.bad("a query that V does not have", at, "%s: V has %s", oneLiner(s.Text(f.Text())), strings.Join(close, " or "))
			}
			continue
		}
		q.r.ok("tables of a query", 1)
		if i := slices.IndexFunc(left, func(d sema.Diag) bool { return s.P <= d.Span.P && d.Span.E <= s.E }); i >= 0 {
			q.r.bad("a warning about a query that V writes", at, "%s", left[i].Msg)
		} else {
			q.r.ok("queries that V writes, without a warning", 1)
		}
		if v.used = !s.generic; v.fault != "" {
			skip("a condition that V leaves to fail when it runs: "+general(v.fault), map[string][]column{"where": columns["where"]})
			delete(columns, "where")
		}
		for what, list := range columns {
			for _, c := range list {
				at := place(q.c, path, f.Lines(), c.id.Pos())
				q.one(at, what, c, table)
				if c.use != nil && c.use.Obj != nil {
					q.shown(at, path, what, c, colors[c.id.Pos()])
				}
				if !s.generic {
					q.seen[wrongColumn{key, path, what, c.id.Name, c.id.End()}] = true
				}
			}
		}
	}
}

func oneLiner(s string) string { return strings.Join(strings.Fields(s), " ") }

// find returns the query of V with that table and those columns, nil if there is none.
//
// The C does not say of which line a query is. When several have the same verb, table and columns,
// the first is taken for the first statement. To swap them would change nothing of what is
// compared: a column leads to a field by its name and its table, which are the same in both. And
// each query of V is for one statement, so if one is missing or left over, it is told. What this
// cannot notice is that V takes two such statements for each other, as they only differ in the
// values, which are not compared. If V leaves the `where` of one of them to fail when it runs, it
// may be that of the other the one that is counted as not judged.
func (q *queries) find(verb string, table *sema.Object, columns map[string][]column) *queried {
	for _, a := range q.list {
		if a.used || a.verb != verb || !ofTable(a.table, table) {
			continue
		}
		same := true
		for _, what := range []string{"select", "on", "where", "set", "order", "of", "data", "math"} {
			if a.fault == "" || what != "where" && what != "math" {
				same = same && slices.EqualFunc(a.names[what], columns[what], func(name string, c column) bool { return c.is(name) })
			}
		}
		if same {
			return a
		}
	}
	return nil
}

// ofTable reports whether V calls the type o name in a query: Row[int] is Row_int, and that of a
// module, a.b.Row, is b__Row or a__b__Row.
func ofTable(name string, o *sema.Object) bool {
	if o.Kind == sema.TypeParamObj {
		return true
	}
	if in := o.Unit.Module; in != "main" {
		name = "__" + name
		_, after, ok := strings.Cut(name, "__"+in[strings.LastIndexByte(in, '.')+1:]+"__"+o.Name)
		return ok && (after == "" || after[0] == '_')
	}
	return name == o.Name || strings.HasPrefix(name, o.Name+"_")
}

// one judges what vlupus says of a column that V takes for one of table.
func (q *queries) one(at, what string, c column, table *sema.Object) {
	switch {
	case table.Kind == sema.TypeParamObj:
		q.r.skip("columns of a type parameter: each call gives the table", 1)
	case c.use == nil || c.use.Obj == nil:
		q.r.bad("nothing for a column of "+what, at, "%s of %s", c.id.Name, table.Name)
	case c.use.Obj.Kind != sema.FieldObj:
		q.r.bad("not a field for a column of "+what, at, "%s of %s", c.id.Name, table.Name)
	case sema.Plain(c.id.Name) != c.use.Obj.Name && c.id.Name != c.use.Obj.Column():
		q.r.bad("another field for a column of "+what, at, "%s of %s: %s", c.id.Name, table.Name, c.use.Obj.Name)
	case what != "on" && what != "data" && what != "order" && what != "select" && !q.has(table, c.use.Obj.Owner, 4):
		q.r.bad("the field of another table for a column of "+what, at, "%s of %s", c.id.Name, table.Name)
	default:
		q.r.ok("columns of "+what, 1)
	}
}

// shown judges what the editor gets at a column.
func (q *queries) shown(at, path, what string, c column, color string) {
	off, o := c.id.Pos(), c.use.Obj
	l := ide.Definition(q.s, path, off)
	h := ide.Hover(q.s, path, off)
	switch {
	case color != "property":
		q.r.bad("another color for a column of "+what, at, "%s: %s", c.id.Name, color)
	case len(l) != 1 || o.Unit == nil || l[0].File.Path != o.Unit.Path || l[0].Span.Pos() != o.Span.Pos():
		q.r.bad("another definition for a column of "+what, at, "%s: %v", c.id.Name, l)
	case h == nil || !strings.Contains(h.Code, o.Name+" ") || !strings.Contains(h.Code, "// field of "):
		q.r.bad("another hover for a column of "+what, at, "%s: %v", c.id.Name, h)
	case !slices.ContainsFunc(ide.Highlight(q.s, path, off), func(r ide.Reference) bool { return r.Span.Pos() == off }):
		q.r.bad("not highlighted, a column of "+what, at, "%s", c.id.Name)
	default:
		q.r.ok("definition, hover, color and highlight of a column", 1)
	}
}

// has reports whether the table is the struct owner, or embeds it.
func (q *queries) has(table, owner *sema.Object, depth int) bool {
	if table.Same(owner) {
		return true
	}
	if depth == 0 || table.Unit == nil || table.Node == nil {
		return false
	}
	in := q.s.Check(table.Unit.Path)
	found := false
	syntax.Walk(table.Node, func(n syntax.Node) bool {
		if id, ok := n.(*syntax.Ident); ok && !found && in != nil && id.Pos() != table.Span.Pos() {
			if u := in.UseAt(id.Pos()); u != nil && u.Obj != nil && u.Obj.Kind.IsType() && !u.Obj.Same(table) {
				found = q.has(u.Obj, owner, depth-1)
			}
		}
		return !found
	})
	return found
}

// sqlWords are those of the language of the queries.
var sqlWords = strings.Fields(`and asc avg by count create delete desc distinct drop dynamic from full ilike in inner insert into is join
	left like limit max min offset on or order outer right select set sum table update upsert where`)

// words makes sure that every name in a block of sql is a word of SQL, or is in the tree.
func (q *queries) words(f *cache.File) {
	file := f.Unit().File
	for _, d := range file.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			b, ok := n.(*syntax.Sql)
			if !ok {
				return true
			}
			in := map[int]bool{}
			for _, s := range b.Stmts {
				syntax.Walk(s, func(n syntax.Node) bool {
					if id, ok := n.(*syntax.Ident); ok {
						in[id.Pos()] = true
					}
					return true
				})
			}
			toks, _, _ := syntax.Tokens(file.Src, b.Body.Pos(), b.Body.End())
			for _, t := range toks {
				word := file.Src[t.Pos:t.End]
				switch {
				case in[int(t.Pos)]:
					q.r.ok("names that are in the tree", 1)
				case t.Kind == syntax.Name && slices.Contains(sqlWords, word):
					q.r.ok("words of SQL", 1)
				case t.Kind == syntax.Name:
					q.r.bad("a name that is not in the tree", place(q.c, f.Path, f.Lines(), int(t.Pos)), "%s", word)
				}
			}
			return true
		})
	}
}
