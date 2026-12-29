package ide

import (
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// V programs name things in places that are not V: SQL, assembly and templates.
// The server does not analyze them, but it can say where a name appears.

// inC returns the names that C can give to a declaration, none if it has none of its own:
// a module can have more than one path. The code of V can use them as well: C.log__Logger
// is the type of module log.
func inC(s *cache.Snapshot, o *sema.Object) (names []string) {
	if isLocal(o) || o.Kind == sema.FieldObj || language(o) != "" || o.Unit == nil || o.Unit.Module == "" {
		return nil
	}
	of := "__"
	if t, ok := s.World(s.Config.Target).OwnerOf(o).(*sema.Named); ok {
		of += t.Name + "__"
	}
	for _, m := range s.ModulesNamed(o.Pkg.Dir, o.Unit.Module) {
		if m.Dir == o.Pkg.Dir && m.Name() == o.Unit.Module {
			names = append(names, strings.ReplaceAll(m.Path, ".", "__")+of+o.Name)
		}
	}
	if names == nil {
		names = []string{o.Unit.Module + of + o.Name}
	}
	return names
}

// mention is a place that may name something.
type mention struct {
	from syntax.Span // the V code that leads to it
	Location
	column bool // it is the field of another struct with the same table
}

// foreign finds the name of o in the parts of a declaration that are not V, in the
// templates it uses, and in the texts for x.$name() if o is a member, or for the name of a
// type if it is one.
func foreign(s *cache.Snapshot, in *sema.Info, f *cache.File, d syntax.Stmt, o *sema.Object) (out []mention) {
	name := o.Name
	add := func(from syntax.Span, list []Location) {
		for _, l := range list {
			out = append(out, mention{from, l, false})
		}
	}
	compares := o.Kind.IsType() && askedName.MatchString(f.Text()[d.Pos():d.End()])
	syntax.Walk(d, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Sql:
			add(n.Span, inQuery(f, n.Body, o))
		case *syntax.Asm:
			add(n.Span, inAsm(f, n.Body, o))
		case *syntax.MapLit:
			if n.Orm { // the conditions of a dynamic `where`, for a sql later
				add(n.Span, words(f, n.Span, name))
			}
		case *syntax.StructDecl:
			own := o.Kind == sema.FieldObj && o.Owner != nil && o.Owner.Node == n
			for _, a := range n.Attrs {
				if own && indexAttr.MatchString(a.Text(f.Text())) {
					add(a.Span, words(f, a.Span, name))
				}
			}
			for _, x := range n.Fields {
				for _, a := range x.Attrs {
					if relates(x, a, f.Text(), o) {
						add(a.Span, words(f, a.Span, name))
					}
				}
				if !own && x.Name != nil && sema.Plain(x.Name.Name) == name && shareTable(n, f.Text(), o) {
					out = append(out, mention{n.Span, Location{f, x.Name.Span}, true})
				}
			}
		case *syntax.StringLit:
			if compares && saysType(n.Span.Text(f.Text()), o) {
				add(n.Span, words(f, n.Span, name))
			}
		case *syntax.ComptimeSelector:
			if isMember(o) && textOf(in, d, f.Text(), n.Name, 0) == name {
				syntax.Walk(d, func(x syntax.Node) bool {
					if lit, ok := x.(*syntax.StringLit); ok && textOf(in, d, f.Text(), lit, 0) == name {
						add(n.Span, words(f, lit.Span, name))
					}
					return true
				})
			}
		}
		return true
	})
	templatesOf(s, in, f, d, func(from syntax.Span, path string, _ bool) {
		add(from, inTemplate(s, path, name, map[string]bool{}))
	})
	return out
}

// askedName finds where code asks for the name of a type: typeof(x).name, T.name or x.type_name().
var askedName = regexp.MustCompile(`\btypeof\b|\b[A-Z]\.name\b|\.type_name\(`)

// saysType reports whether a text is the name that V gives to the type o: 'veb.RawHtml', or
// 'App' for one of the program.
func saysType(lit string, o *sema.Object) bool {
	name := strings.TrimLeft(strings.Trim(lit, `'"`), "&[]?!")
	mod, of := "", name
	if i := strings.LastIndexByte(name, '.'); i >= 0 {
		mod, of = name[:i], name[i+1:]
	}
	in := ""
	if o.Unit != nil {
		in = o.Unit.Module
	}
	return of == o.Name && (mod == in || mod == "" && in == "main" || strings.HasSuffix(mod, "."+in))
}

var (
	tableAttr = regexp.MustCompile(`(?:^|[\[;])\s*table:\s*['"]([^'"]+)`)
	indexAttr = regexp.MustCompile(`(?:^|[\[;])\s*index:`) // of several columns
)

// shareTable reports whether the ORM has a struct and the one with the field o in the same
// table, since one of them says so. The columns have the names of the fields.
func shareTable(d *syntax.StructDecl, src string, o *sema.Object) bool {
	if o.Kind != sema.FieldObj || o.Owner == nil || d.Name == nil {
		return false
	}
	of, ok := o.Owner.Node.(*syntax.StructDecl)
	if !ok || of.Name == nil {
		return false
	}
	table := func(d *syntax.StructDecl, src string) (string, bool) {
		for _, a := range d.Attrs {
			if m := tableAttr.FindStringSubmatch(a.Text(src)); m != nil {
				return m[1], true
			}
		}
		return strings.ToLower(d.Name.Name), false
	}
	a, named := table(d, src)
	b, too := table(of, o.Unit.File.Src)
	return a == b && (named || too)
}

// relates reports whether an attribute of the field x, `fkey: 'team_id'` or
// `references: 'Team(id)'`, can name o: with these the ORM relates two structs.
func relates(x *syntax.Field, a *syntax.Attr, src string, o *sema.Object) bool {
	text := a.Text(src)
	refers := strings.Contains(text, "references")
	if o.Kind != sema.FieldObj || o.Owner == nil {
		return refers && o.Kind == sema.StructObj
	}
	if !refers && !strings.Contains(text, "fkey") {
		return false
	}
	return mentions(strings.ToLower(text+" "+x.Text(src)), strings.ToLower(o.Owner.Name))
}

// templatesOf calls each with the templates that a declaration uses, and whether V finds
// them by the name of the function.
func templatesOf(s *cache.Snapshot, in *sema.Info, f *cache.File, d syntax.Stmt, each func(from syntax.Span, path string, own bool)) {
	template := func(from syntax.Span, args []syntax.Expr) {
		file := ""
		if len(args) > 0 {
			if file = textOf(in, d, f.Text(), args[0], 0); file == "" {
				return
			}
		} else if fn, ok := d.(*syntax.FnDecl); ok { // the one named after the function
			file = fn.Name.Name + ".html"
		}
		dir := filepath.Dir(f.Path)
		path := templatePath(s, dir, file)
		if path == "" && len(args) == 0 {
			path = templatePath(s, dir, strings.ReplaceAll(file, "_", "/"))
		}
		if path != "" {
			each(from, path, len(args) == 0)
		}
	}
	syntax.Walk(d, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.ComptimeCall: // $tmpl('a.txt')
			if n.Name.Name == "tmpl" || n.Name.Name == "html" {
				template(n.Span, n.Args)
			}
		case *syntax.Call: // $veb.html()
			if sel, ok := n.Fn.(*syntax.Selector); ok && sel.Sel.Name == "html" {
				if c, ok := sel.X.(*syntax.ComptimeCall); ok && (c.Name.Name == "veb" || c.Name.Name == "vweb") {
					var args []syntax.Expr
					for _, a := range n.Args {
						args = append(args, a.X)
					}
					template(n.Span, args)
				}
			}
		}
		return true
	})
}

// textOf returns the text that V works out for x when it compiles, "" if it does not know it:
// what x says, or what constants, variables and os.join_path make of others. x is in the
// declaration d of the file of in, or in a constant of its module if d is nil.
func textOf(in *sema.Info, d syntax.Stmt, src string, x syntax.Expr, depth int) string {
	if depth > 9 {
		return ""
	}
	again := func(x syntax.Expr) string { return textOf(in, d, src, x, depth+1) }
	of := func(at int) *sema.Object {
		if u := in.UseAt(at); d != nil && u != nil {
			return u.Obj
		}
		return nil
	}
	var o *sema.Object
	switch x := x.(type) {
	case *syntax.StringLit:
		if len(x.Parts) == 0 {
			return strings.Trim(x.Span.Text(src), `'"`)
		}
	case *syntax.Paren:
		return again(x.X)
	case *syntax.Binary:
		if a, b := again(x.X), again(x.Y); x.Op == syntax.Plus && a != "" && b != "" {
			return a + b
		}
	case *syntax.Call:
		if sel, ok := x.Fn.(*syntax.Selector); ok && strings.HasPrefix(sel.Sel.Name, "join_path") {
			var parts []string
			for _, a := range x.Args {
				parts = append(parts, again(a.X))
			}
			if !slices.Contains(parts, "") {
				return filepath.Join(parts...)
			}
		}
	case *syntax.Selector:
		if x.Sel.Name == "path_separator" {
			return string(filepath.Separator)
		}
		o = of(x.Sel.Pos())
	case *syntax.Ident:
		if o = of(x.Pos()); d == nil {
			o = in.Pkg.Lookup(sema.Plain(x.Name))
		}
	}
	if o == nil || o.Magic {
		return ""
	}
	if c, ok := o.Node.(*syntax.ConstSpec); ok {
		return textOf(in, nil, o.Unit.File.Src, c.Value, depth+1)
	}
	if o.Kind != sema.VarObj {
		return ""
	}
	value := ""
	syntax.Walk(d, func(n syntax.Node) bool {
		if s, ok := n.(*syntax.DefineStmt); ok {
			for i, v := range s.Vars {
				if v.Name.Span == o.Span && i < len(s.Rhs) {
					value = again(s.Rhs[i])
				}
			}
		}
		return true
	})
	return value
}

var templateCall = regexp.MustCompile(`\$(tmpl|html|v?w?eb\.html)\(`)

func hasTemplate(src string) bool {
	return strings.Contains(src, "$") && templateCall.MatchString(src)
}

// templatePath finds a template the way V does: next to the code, in templates/,
// and in the same places of the project.
func templatePath(s *cache.Snapshot, dir, file string) string {
	if filepath.IsAbs(file) {
		return file
	}
	bases := []string{dir, filepath.Join(dir, "templates")}
	for up := dir; ; up = filepath.Dir(up) { // a template may include others
		if filepath.Base(up) == "templates" {
			bases = append(bases, up)
			break
		}
		if up == filepath.Dir(up) {
			break
		}
	}
	if root := project.Root(s, dir); root != "" {
		bases = append(bases, root, filepath.Join(root, "templates"))
	}
	for _, base := range bases {
		if p := filepath.Join(base, filepath.FromSlash(file)); s.File(p) != nil {
			return p
		}
	}
	return ""
}

var (
	// inserted is where V code begins in a template. `$name` and `@@name` are text there.
	inserted = regexp.MustCompile(`@|\$\{`)
	// condition is the V code of `@if x { <b>the rest</b> }`.
	condition = regexp.MustCompile(`^@(?:if|for|else)\b.*? \{ `)
)

var includes = regexp.MustCompile(`@(?:include|html)\b[\s(]*['"]([^'"]+)['"]`)

// inTemplate finds name in the lines of a template that hold V code, and in the
// templates it includes.
func inTemplate(s *cache.Snapshot, path, name string, seen map[string]bool) []Location {
	if path == "" || seen[path] {
		return nil
	}
	seen[path] = true
	f := s.File(path)
	if f == nil {
		return nil
	}
	var out []Location
	at := 0
	for line := range strings.Lines(f.Text()) {
		for m := inserted.FindStringIndex(line); m != nil; m = inserted.FindStringIndex(line) {
			at, line = at+m[0], line[m[0]:]
			to := len(line)
			if m := condition.FindStringIndex(line); m != nil {
				to = m[1]
			}
			for _, l := range words(f, syntax.Span{P: int32(at), E: int32(at + to)}, name) {
				if before := f.Text()[:l.Span.Pos()]; !strings.HasSuffix(before, "$") && !strings.HasSuffix(before, "@@") {
					out = append(out, l)
				}
			}
			at, line = at+to, line[to:]
		}
		at += len(line)
	}
	for _, m := range includes.FindAllStringSubmatch(f.Text(), -1) {
		file := m[1]
		if filepath.Ext(file) == "" {
			file += ".html"
		}
		out = append(out, inTemplate(s, templatePath(s, filepath.Dir(path), file), name, seen)...)
	}
	return out
}

// words finds a name in a stretch of a file.
func words(f *cache.File, sp syntax.Span, name string) []Location {
	var out []Location
	text := sp.Text(f.Text())
	for i := 0; i < len(text); {
		j := strings.Index(text[i:], name)
		if j < 0 {
			break
		}
		from := i + j
		to := from + len(name)
		if (from == 0 || !isWord(text[from-1])) && (to == len(text) || !isWord(text[to])) {
			out = append(out, Location{f, syntax.Span{P: sp.P + int32(from), E: sp.P + int32(to)}})
		}
		i = to
	}
	return out
}

var (
	// inSQL have a meaning in a query, where a column or a variable may have the same name.
	inSQL = strings.Fields(`select create drop insert upsert delete update dynamic distinct table into from set
		where order by asc desc limit offset join inner left right full outer on count sum avg min max`)
	// takeName are the words of SQL that go before a name.
	takeName = strings.Fields(`select distinct insert upsert into from table update set where by limit offset join on in like ilike is`)
)

// inQuery finds the name of something in the code of a query, but not in what its texts say
// nor where it is a word of SQL, as in `create table User`.
func inQuery(f *cache.File, body syntax.Span, o *sema.Object) []Location {
	tokens, _, _ := syntax.Tokens(f.Text(), body.Pos(), body.End())
	text := func(i int) string {
		if i < 0 || i >= len(tokens) {
			return ""
		}
		return f.Text()[tokens[i].Pos:tokens[i].End]
	}
	var isName func(i int) bool // and not a word of SQL: `order by limit limit 5`
	isName = func(i int) bool {
		switch before := text(i - 1); {
		case before == "" || before == "{":
			return false
		case before == "select" || before == "distinct": // sum(age)
			return text(i+1) != "(" && text(i) != "count"
		case isWord(before[0]):
			return slices.Contains(takeName, before) && !isName(i-1)
		default:
			return !strings.ContainsAny(before[len(before)-1:], "'\"`)]}")
		}
	}
	return slices.DeleteFunc(words(f, body, o.Name), func(l Location) bool {
		i := slices.IndexFunc(tokens, func(t syntax.Token) bool { return t.Pos <= l.Span.P && l.Span.E <= t.End })
		if i < 0 {
			return false
		}
		if tokens[i].Kind != syntax.String {
			if isMember(o) && o.Kind != sema.FieldObj {
				return text(i-1) != "."
			}
			return slices.Contains(inSQL, o.Name) && !isName(i)
		}
		said := true
		at := tokens[i].Pos
		syntax.Interpolations(f.Text()[at:tokens[i].End], func(from, to int) {
			said = said && !(from <= int(l.Span.P-at) && int(l.Span.E-at) <= to)
		})
		return said
	})
}

// inAsm finds the name of something in assembly, where the parser does not see it: a label, or
// a value in a text of the code, as in "movl %[x], 1", unless [x] is what it calls another one.
func inAsm(f *cache.File, body syntax.Span, o *sema.Object) []Location {
	if o.Kind == sema.LabelObj {
		return words(f, body, o.Name)
	}
	src := f.Text()
	if regexp.MustCompile(`[^%\w]\[` + o.Name + `\]\s*"`).MatchString(body.Text(src)) {
		return nil
	}
	return slices.DeleteFunc(words(f, body, o.Name), func(l Location) bool {
		return !asmValue.MatchString(src[max(body.Pos(), l.Span.Pos()-3):l.Span.Pos()])
	})
}

var asmValue = regexp.MustCompile(`%\w?\[$`)

// reach returns the stretches of a file where a local can be named.
func reach(in *sema.Info, o *sema.Object) []syntax.Span {
	var out []syntax.Span
	for _, sc := range in.Scopes() {
		for _, x := range sc.Vars {
			if x.Same(o) {
				out = append(out, syntax.Span{P: max(sc.Span.P, o.Span.P), E: sc.Span.E}) // from its declaration on
			}
		}
	}
	return out
}
