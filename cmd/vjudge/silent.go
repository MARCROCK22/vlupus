package main

import (
	"cmp"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"unicode"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Where V does not say what a name stands for, the judge is the list of all that is
// declared: if only one of those could be meant, that has to be the answer.

// better tells why the place at of vlupus is right although V leads the name at off to v,
// which has the same name. V looks for the names after a dot, and others, by their text.
func (n *namesOf) better(off int, name string, at, v spot) string {
	if at.path == "" || !n.names(at, name) || !n.names(v, name) {
		return ""
	}
	ours, theirs, here := n.declared(at, name), n.declared(v, name), spot{n.rel, off}
	src := n.f.Text()
	switch {
	case at == here && (ours.kind != "local" || theirs.kind != "local"):
		return "declarations, for which V leads to another one of that name"
	case ours.kind == "local" && theirs.kind != "local" && at.path == here.path && at.off < off &&
		(ours.in == nil || off < ours.in.End()) && !strings.HasSuffix(src[:off], "."):
		return "local variables, for which V leads to what the module declares with that name"
	case ours.kind == "field" && theirs.kind == "method" && !strings.HasPrefix(src[off+len(name):], "("):
		return "fields that are not called, for which V leads to the method of that name"
	case ours.lang != "" && ours.lang == theirs.lang && ours.kind == theirs.kind && ours.owner == theirs.owner:
		return "names of C, for which V leads to another declaration of the same"
	}
	return ""
}

// silent judges the place that vlupus leads a name to, if any, when V does not say.
func (n *namesOf) silent(a answer, ours spot, bad func(string)) {
	path := n.f.Unit().File.PathTo(a.off)
	n.elsewhere = false
	could, sure := n.meant(path, a.name)
	is := slices.ContainsFunc(could, func(d declared) bool { return d.spot == ours })
	brings := brings(path, a.name)
	switch around, words := n.around(a.off), n.unread(path, a); {
	case ours.path != "" && brings >= 0 && ours == spot{n.rel, brings}:
		n.r.ok(n.quiet+": it, err and the like, which lead to what brings them", 1)
	case ours.path != "" && is && (sure || len(could) == 1):
		n.r.ok(n.quiet+": the only declaration that it could be", 1)
	case ours.path != "" && !is && magic[a.name]:
		n.skip(n.quiet+" about it, err and the like", a)
	case ours.path != "" && is:
		n.skip(n.quiet+" and several types have that member: "+around, a)
	case ours.path != "" && sure && len(could) > 0 && could[0].owner != "":
		n.skip(n.quiet+" and the type that has it is not that of its declaration: "+around, a)
	case ours.path != "" && sure:
		bad("another, and " + n.quiet)
	case ours.path != "":
		bad("not a declaration of that name, and " + n.quiet)
	case words != "":
		n.skip("neither knows the names in "+words, a)
	case n.magical(path, a.name) != "":
		n.r.ok("neither says anything: "+n.magical(path, a.name), 1)
	case foreign(path, a.name) != "":
		n.r.ok("neither says anything: "+foreign(path, a.name), 1)
	case len(could) == 0:
		n.r.ok("neither says anything: nothing that it could be is declared", 1)
	case could[0].lang != "":
		n.skip("neither finds a name of C that other modules declare", a)
	case given[a.name] && (!sure || could[0].kind == "field"): // Header.from(1), where Header has a value from
		n.r.ok("neither says anything: methods that V writes, such as str", 1)
	case sure && inIf(path):
		n.skip("neither knows what is in a $if that may not be there", a)
	case strings.HasSuffix(n.rel, ".js.v"):
		n.skip("neither says anything of the code for JavaScript", a)
	case n.elsewhere:
		n.skip("neither knows what is only declared for another system or with a flag", a)
	case sure:
		bad("nothing, and " + n.quiet)
	default:
		n.skip("neither knows what the name before it is: "+around, a)
	}
}

// brings returns where the innermost thing is that gives a meaning to it, index, a, b or err
// at the end of path: the method of a list, `init:` or the block for an error. It is -1 if
// there is none.
func brings(path []syntax.Node, name string) int {
	for i := len(path) - 2; i > 0; i-- {
		switch p := path[i].(type) {
		case *syntax.OrExpr:
			if name == "err" && path[i+1] == syntax.Node(p.Body) {
				return p.Body.Pos()
			}
		case *syntax.IfBranch:
			x, ok := path[i-1].(*syntax.If)
			at := 0
			if ok {
				at = slices.Index(x.Branches, p)
			}
			if name != "err" || at == 0 || path[i+1] != syntax.Node(p.Body) {
				continue
			}
			if _, ok := x.Branches[at-1].Cond.(*syntax.Guard); ok {
				return p.Body.Pos()
			}
		case *syntax.Arg:
			call, _ := path[i-1].(*syntax.Call)
			if p.Name != nil && p.Name.Name == "init" && (name == "index" || name == "it") {
				return p.Name.Pos()
			} else if call == nil {
				continue
			}
			sel, ok := call.Fn.(*syntax.Selector)
			sorts := ok && strings.HasPrefix(sel.Sel.Name, "sort")
			if sorts && (name == "a" || name == "b") || ok && !sorts && name == "it" && overAll[sel.Sel.Name] {
				return sel.Sel.Pos()
			}
		}
	}
	return -1
}

// overAll has the methods of lists that take an expression about `it`.
var overAll = map[string]bool{"filter": true, "map": true, "any": true, "all": true, "count": true}

// unread tells the language of a word that could be a name of V, if it is not V.
func (n *namesOf) unread(path []syntax.Node, a answer) string {
	if len(path) == 0 {
		return ""
	}
	_, isLocal := n.local(a.name, a.off)
	switch path[len(path)-1].(type) {
	case *syntax.Asm:
		if isLocal {
			return "assembly"
		}
	case *syntax.Ident:
		if b, ok := path[len(path)-2].(*syntax.Binary); ok && b.X == path[len(path)-1] && slices.ContainsFunc(path, func(x syntax.Node) bool { m, ok := x.(*syntax.MapLit); return ok && m.Orm }) {
			return "conditions of a query that is in another place"
		}
	}
	return ""
}

// given has the methods that V writes for the types that do not have them: str for all,
// wait for threads and the rest for the enums that are flags.
var given = map[string]bool{"str": true, "wait": true, "has": true, "all": true, "set": true, "set_all": true, "clear": true,
	"clear_all": true, "toggle": true, "is_empty": true, "zero": true, "from": true, "from_string": true, "free": true, "clone": true,
	"type_name": true, "type_idx": true}

// magical tells what gives a member to a value that has no declaration of it.
func (n *namesOf) magical(path []syntax.Node, name string) string {
	if len(path) < 2 {
		return ""
	}
	sel, ok := path[len(path)-2].(*syntax.Selector)
	if !ok || path[len(path)-1] != syntax.Node(sel.Sel) {
		return ""
	}
	if id, ok := sel.X.(*syntax.Ident); ok && len(id.Name) == 1 && unicode.IsUpper(rune(id.Name[0])) && ofTypes[name] {
		return "what a type parameter has, such as T.name"
	}
	if t := n.typeOf(sel.X).text; name == "len" && (strings.HasPrefix(t, "map[") || strings.HasPrefix(t, "chan ")) {
		return "the length of maps and channels"
	}
	return ""
}

// ofTypes has what the language tells of a type.
var ofTypes = map[string]bool{"name": true, "idx": true, "typ": true, "unaliased_typ": true, "indirections": true, "key_type": true,
	"value_type": true, "element_type": true, "pointee_type": true, "payload_type": true}

var provided = regexp.MustCompile(`^@[A-Z_]+$`)

// foreign tells what the names are that nothing declares, "" if this is not one.
func foreign(path []syntax.Node, name string) string {
	if len(path) == 0 {
		return ""
	}
	id := path[len(path)-1]
	switch id.(type) {
	case *syntax.Attr:
		return "words of attributes"
	case *syntax.Asm:
		return "words of assembly"
	case *syntax.Sql, *syntax.SqlStmt: // sql makes sure of it
		return "words of SQL"
	case *syntax.StringLit:
		return "formats"
	case *syntax.ChanType:
		return "chan and thread"
	}
	if provided.MatchString(name) {
		return "values that the compiler provides, such as @FILE"
	}
	if len(path) < 2 {
		return ""
	}
	switch p := path[len(path)-2].(type) {
	case *syntax.ComptimeType:
		return "kinds of types, such as $array"
	case *syntax.Arg:
		if x, ok := path[len(path)-3].(*syntax.StructLit); ok && (name == "init" || name == "cap" || name == "len") {
			switch x.Type.(type) {
			case *syntax.ArrayType, *syntax.ChanType:
				return "len, cap and init of lists and channels"
			}
		}
	case *syntax.ModuleDecl:
		return "the module that a file says to be of"
	case *syntax.ImportDecl:
		return "folders that lead to a module"
	case *syntax.For, *syntax.ForIn, *syntax.LabelStmt, *syntax.Branch:
		return "labels"
	case *syntax.Selector:
		if b, ok := p.X.(*syntax.Builtin); ok && b.Kind == syntax.KwTypeOf {
			return "what typeof has"
		}
		if f, ok := path[len(path)-3].(*syntax.ForIn); ok && f.Comptime && f.X == syntax.Expr(p) {
			return "what a $for goes over"
		}
	}
	for i := len(path) - 2; i > 0; i-- {
		switch p := path[i].(type) {
		case *syntax.Unary, *syntax.Binary, *syntax.Postfix, *syntax.Paren:
			continue
		case *syntax.IfBranch:
			if x, ok := path[i-1].(*syntax.If); ok && x.Comptime && p.Body != path[i+1] {
				return "flags of $if"
			}
		}
		break
	}
	return ""
}

// inIf reports whether a place is in the body of a $if.
func inIf(path []syntax.Node) bool {
	for i := 1; i < len(path)-1; i++ {
		b, ok := path[i].(*syntax.IfBranch)
		if x, isIf := path[i-1].(*syntax.If); ok && isIf && x.Comptime && path[i+1] == syntax.Node(b.Body) {
			return true
		}
	}
	return false
}

func (n *namesOf) filter(name string, f func(d declared) bool) []declared {
	return only(n.known[strings.TrimPrefix(name, "@")], f)
}

func only(list []declared, f func(d declared) bool) (out []declared) {
	for _, d := range list {
		if f(d) {
			out = append(out, d)
		}
	}
	return out
}

// built tells whether V compiles what declares something when it compiles this file.
func (n *namesOf) built(d declared) bool {
	dir := filepath.Dir(d.path)
	if n.sources[dir] == nil {
		n.sources[dir] = n.target.Sources(n.folders[dir])
	}
	return d.path == n.rel || slices.Contains(n.sources[dir], filepath.Base(d.path))
}

// meant lists the declarations that the name at the end of path could stand for. It is
// not sure of them if it does not know the type that has it.
func (n *namesOf) meant(path []syntax.Node, name string) (could []declared, sure bool) {
	could, sure = n.all(path, name)
	// In a $if it can be the C function that the same module declares for that flag.
	beside := func(d declared) bool {
		return d.lang != "" && filepath.Dir(d.path) == filepath.Dir(n.rel) && inIf(path)
	}
	if built := only(could, func(d declared) bool { return n.built(d) || beside(d) }); len(built) > 0 {
		could = built
	}
	if len(could) > 0 && len(only(could, func(d declared) bool { return n.built(d) && !d.apart })) == 0 {
		n.elsewhere = true
	}
	return could, sure
}

func (n *namesOf) all(path []syntax.Node, name string) (could []declared, sure bool) {
	if len(path) < 2 {
		return nil, false
	}
	if _, ok := path[len(path)-1].(*syntax.MapType); ok {
		return n.free("map", -1), true
	}
	id, ok := path[len(path)-1].(*syntax.Ident)
	if !ok {
		return nil, false
	}
	d := n.declared(spot{n.rel, id.Pos()}, name)
	if d.lang != "" {
		return n.filter(name, func(x declared) bool { return x.lang == d.lang && x.owner == d.owner }), true
	} else if d.kind != "local" {
		return []declared{d}, true
	}
	var owner typed
	if table := tableOf(path); table != nil {
		of := n.written(table)
		of.text, _, _ = strings.Cut(of.text, "[")
		could = only(n.members(of, name, 4), func(d declared) bool { return d.kind == "field" })
		return could, len(could) > 0 || n.undeclared(of)
	}
	switch p := path[len(path)-2].(type) {
	case *syntax.Selector:
		if p.Sel != id {
			return n.free(name, id.Pos()), true
		}
		if x, ok := p.X.(*syntax.Ident); ok {
			if x.Name == "C" || x.Name == "JS" {
				return n.filter(name, func(d declared) bool { return d.lang == x.Name && d.owner == "" }), true
			}
			_, isLocal := n.local(x.Name, x.Pos())
			if in := n.module(x.Name); in != "" && !isLocal {
				return n.filter(name, func(d declared) bool { return d.owner == "" && d.lang == "" && inModule(d, in) }), true
			}
			if !isLocal && x.Name == moduleOf(n.f.Unit().File) { // its own, unless it also names a value
				isValue := func(d declared) bool { return d.kind == "value" }
				if out := n.free(name, -1); len(only(n.free(x.Name, -1), isValue)) == 0 || len(only(out, isValue)) > 0 && !n.isGlobal(x.Name) {
					return out, true
				}
			}
		}
		owner = n.typeOf(p.X)
	case *syntax.For, *syntax.ForIn, *syntax.LabelStmt, *syntax.Branch:
		if x, ok := p.(*syntax.ForIn); ok && x.Label != id {
			return n.free(name, id.Pos()), true // for x in id {
		} else if x, ok := p.(*syntax.For); ok && x.Label != id {
			return n.free(name, id.Pos()), true // for id {
		}
		return only(n.own[name], func(d declared) bool {
			return d.kind == "label" && (d.in == nil || d.in.Pos() <= id.Pos() && id.Pos() < d.in.End())
		}), true
	case *syntax.EnumVal:
		owner = n.wanted(path[:len(path)-1])
		for strings.HasPrefix(owner.text, "[") {
			owner = owner.item()
		}
	case *syntax.Arg:
		if p.Name != id {
			return n.free(name, id.Pos()), true
		}
		owner = n.literal(path[:len(path)-2])
	case *syntax.Builtin:
		if p.Kind != syntax.KwOffsetOf || p.Args[0] == syntax.Expr(id) {
			return n.free(name, id.Pos()), true
		}
		owner = n.written(p.Args[0])
	default:
		return n.free(name, id.Pos()), true
	}
	if owner.text != "" {
		if could := n.members(owner, name, 4); len(could) > 0 || n.undeclared(owner) {
			return could, true
		}
	}
	return n.filter(name, func(d declared) bool { return d.owner != "" }), false
}

// tableOf returns the table of a query that the name at the end of path is a column of, nil if it
// is another thing.
func tableOf(path []syntax.Node) syntax.Expr {
	id := path[len(path)-1].(syntax.Expr)
	if at := slices.IndexFunc(path, func(n syntax.Node) bool { m, ok := n.(*syntax.MapLit); return ok && m.Orm }); at > 0 {
		is := false
		for _, k := range path[at].(*syntax.MapLit).Keys {
			syntax.Terms(k, nil, func(b *syntax.Binary) { is = is || b.X == id })
		}
		if !is {
			return nil
		}
		return tableFor(path[:at+1])
	}
	i := slices.IndexFunc(path, func(n syntax.Node) bool { _, ok := n.(*syntax.SqlStmt); return ok })
	if i < 0 {
		return nil
	}
	s := path[i].(*syntax.SqlStmt)
	if slices.Contains(s.Columns, id) || slices.Contains(s.By, id) {
		return s.Table
	}
	for _, x := range slices.Concat(s.Sets, s.Tests) {
		first := x.Y // `age` in age = age + 1 is the column too
		for y, ok := first.(*syntax.Binary); ok; y, ok = first.(*syntax.Binary) {
			first = y.X
		}
		if x.X == id || first == id && first != x.Y {
			if of, ok := x.X.(*syntax.Ident); ok && of.Name == id.(*syntax.Ident).Name {
				return s.Table
			}
		}
	}
	return nil
}

// tableFor returns the table that the conditions at the end of path are about: that of the query
// they are in, or of the one that takes the variable which has them.
func tableFor(path []syntax.Node) (table syntax.Expr) {
	switch in := path[len(path)-2].(type) {
	case *syntax.SqlStmt:
		return in.Table
	case *syntax.DefineStmt:
		syntax.Walk(path[0], func(n syntax.Node) bool {
			if s, ok := n.(*syntax.SqlStmt); ok && s.Pos() > in.Pos() && table == nil {
				for _, x := range s.Data {
					if id, ok := x.(*syntax.Ident); ok && id.Name == in.Vars[0].Name.Name {
						table = s.Table
					}
				}
			}
			return true
		})
	}
	return table
}

// free lists what a name can stand for that nothing comes before.
func (n *namesOf) free(name string, off int) []declared {
	if d, ok := n.local(strings.TrimPrefix(name, "@"), off); ok {
		return []declared{d}
	}
	// rand has a function string, which the type string does not lead to.
	isType := off >= 0 && name != "byte" && slices.Contains(n.basic, name) && !strings.HasPrefix(n.f.Text()[off+len(name):], "(")
	return n.visible(n.filter(name, func(d declared) bool { return d.owner == "" && d.lang == "" && (!isType || d.kind == "type") }), name, n.rel)
}

// visible keeps the declarations that a file sees without the name of a module: its own,
// those of its folder, what it imports by name and those of builtin.
func (n *namesOf) visible(list []declared, name, file string) []declared {
	dir, mod := filepath.Dir(file), "main"
	if f := n.s.File(filepath.Join(n.c.root, file)); f != nil {
		mod = moduleOf(f.Unit().File)
	}
	for _, in := range []func(d declared) bool{
		func(d declared) bool { return d.path == file },
		func(d declared) bool { return filepath.Dir(d.path) == dir && d.mod == mod && n.built(d) },
		func(d declared) bool {
			return slices.ContainsFunc(n.imports(file), func(im *syntax.ImportDecl) bool {
				return slices.ContainsFunc(im.Syms, func(id *syntax.Ident) bool { return id.Name == name }) && inModule(d, importPath(im))
			})
		},
		func(d declared) bool { return inModule(d, n.builtin()) },
		func(d declared) bool { return strings.HasSuffix(file, ".vsh") && inModule(d, "vlib/os") },
		func(d declared) bool { return filepath.Dir(d.path) == dir && d.mod == mod },
	} {
		if out := only(list, in); len(out) > 0 {
			return out
		}
	}
	return nil
}

func (n *namesOf) imports(file string) []*syntax.ImportDecl {
	if f := n.s.File(filepath.Join(n.c.root, file)); f != nil {
		return f.Unit().File.Imports
	}
	return nil
}

func importPath(im *syntax.ImportDecl) string {
	var path []string
	for _, id := range im.Path {
		path = append(path, id.Name)
	}
	return strings.Join(path, "/")
}

// builtin is the module that every file sees.
func (n *namesOf) builtin() string {
	if n.target.Backend == "js" {
		return "vlib/builtin/js"
	}
	return "vlib/builtin"
}

func inModule(d declared, module string) bool {
	return strings.HasSuffix("/"+filepath.ToSlash(filepath.Dir(d.path)), "/"+module)
}

// module returns the path of the module that this file gives a name to.
func (n *namesOf) module(name string) string {
	for _, im := range n.f.Unit().Imports {
		if im.Name == name {
			dir := strings.ReplaceAll(im.Path, ".", "/")
			if slices.Equal(n.folders["vlib/"+dir], []string{"alias.v"}) { // x.json2 is now json2
				return filepath.Base(dir)
			}
			return dir
		}
	}
	return ""
}

func (n *namesOf) isGlobal(name string) bool {
	return slices.ContainsFunc(n.free(name, -1), func(d declared) bool {
		f := n.s.File(filepath.Join(n.c.root, d.path))
		path := f.Unit().File.PathTo(d.off)
		_, ok := path[len(path)-2].(*syntax.GlobalSpec)
		return ok
	})
}

// typed is a type as the code of a file writes it, or as V does if there is no file.
type typed struct{ text, file string }

// near keeps the declarations that are of the module of a type.
func (n *namesOf) near(t typed, list []declared) []declared {
	module, owner := split(t.text)
	file := t.file
	switch {
	case strings.HasPrefix(owner, "["):
		return only(list, func(d declared) bool {
			return filepath.Dir(d.path) == filepath.Dir(cmp.Or(file, n.rel)) || inModule(d, n.builtin())
		})
	case module == "C" || module == "JS":
		return only(list, func(d declared) bool { return d.lang == module })
	case module != "" && module != "main":
		in := module
		for _, im := range n.imports(file) {
			if path := importPath(im); path == module || strings.HasSuffix(path, "/"+module) || im.Alias != nil && im.Alias.Name == module {
				in = path
			}
		}
		return only(list, func(d declared) bool { return inModule(d, in) })
	}
	return n.visible(list, owner, cmp.Or(file, n.rel))
}

// undeclared reports whether nothing that this file can use declares a type of a module.
func (n *namesOf) undeclared(t typed) bool {
	_, name := split(t.text)
	if name == "" || !unicode.IsUpper(rune(name[0])) || len(name) == 1 {
		return false
	}
	if slices.ContainsFunc(n.own[name], func(d declared) bool { return d.kind == "local" }) { // a type parameter
		return false
	}
	return len(n.near(t, n.filter(name, func(d declared) bool { return d.kind == "type" }))) == 0
}

// members lists what a type has with a name, or those that it embeds or is made of.
func (n *namesOf) members(t typed, name string, depth int) (out []declared) {
	_, owner := split(t.text)
	of := func(list []declared) []declared { return n.near(t, list) }
	out = of(n.filter(name, func(d declared) bool { return d.owner == owner }))
	if len(out) > 0 || depth == 0 {
		return out
	}
	if strings.HasPrefix(owner, "[") {
		return n.members(typed{"array", ""}, name, 0)
	}
	for _, d := range of(n.filter(owner, func(d declared) bool { return d.kind == "type" })) {
		for _, up := range d.ups {
			more := n.members(typed{up, d.path}, name, depth-1)
			if d.sum { // it has the fields that all of them have
				if more = only(more, func(d declared) bool { return d.kind == "field" }); len(more) == 0 {
					return nil
				}
			}
			out = append(out, more...)
		}
	}
	return out
}

// typeOf returns the type of a value, an empty one if it is not simple to tell.
func (n *namesOf) typeOf(x syntax.Expr) typed {
	switch x := x.(type) {
	case *syntax.Ident:
		return n.typeAt(x)
	case *syntax.Selector:
		return n.typeAt(x.Sel)
	case *syntax.Paren:
		return n.typeOf(x.X)
	case *syntax.MutExpr:
		return n.typeOf(x.X)
	case *syntax.Unary:
		return n.typeOf(x.X)
	case *syntax.Postfix:
		return n.typeOf(x.X).held()
	case *syntax.OrExpr:
		return n.typeOf(x.X).held()
	case *syntax.Call:
		t := n.typeOf(x.Fn)
		if strings.HasPrefix(t.text, "fn ") {
			_, t = t.signature()
		}
		if sel, ok := x.Fn.(*syntax.Selector); ok && t.text == "array" { // list.reverse()
			return n.typeOf(sel.X)
		}
		return t // of a cast if it is not a function
	case *syntax.Index:
		t := n.typeOf(x.X)
		if len(x.Args) == 1 {
			if _, part := x.Args[0].(*syntax.Range); part && strings.HasPrefix(t.text, "[") {
				return typed{"[]" + t.item().text, t.file}
			} else if part || strings.HasPrefix(t.text, "fn ") {
				return t
			}
		}
		return t.item()
	case *syntax.PrefixType, *syntax.ArrayType, *syntax.MapType: // of a cast
		return n.written(x)
	case *syntax.StructLit:
		return n.written(x.Type)
	case *syntax.AsExpr:
		return n.written(x.Type)
	case *syntax.StringLit:
		if x.Prefix != 'c' {
			return typed{"string", ""}
		}
	case *syntax.Unsafe:
		return n.last(x.Body)
	case *syntax.If:
		return n.last(x.Branches[0].Body)
	case *syntax.ArrayLit:
		if len(x.Elems) > 0 {
			t := n.typeOf(x.Elems[0])
			return typed{"[]" + t.text, t.file}
		}
	}
	return typed{}
}

// last returns the type of the value that a block gives.
func (n *namesOf) last(b *syntax.Block) typed {
	if len(b.Stmts) > 0 {
		if s, ok := b.Stmts[len(b.Stmts)-1].(*syntax.ExprStmt); ok {
			return n.typeOf(s.X)
		}
	}
	return typed{}
}

func (n *namesOf) written(x syntax.Expr) typed {
	if x == nil {
		return typed{}
	}
	return typed{n.f.Text()[x.Pos():x.End()], n.rel}
}

// typeAt returns the type of what a name of the file stands for, the name of a type itself.
func (n *namesOf) typeAt(id *syntax.Ident) typed {
	if n.deep > 8 {
		return typed{}
	}
	n.deep++
	defer func() { n.deep-- }()
	if i, ok := n.asked[id.Pos()]; ok && n.list[i].hover != "" {
		first, rest, _ := strings.Cut(n.list[i].hover, " ")
		switch first {
		case "fn":
			return typed{"fn " + rest, n.list[i].def}
		case "struct", "union", "enum", "interface", "type":
			first, _, _ = strings.Cut(rest, " ")
			return typed{first, n.list[i].def}
		case "const", "__global", "mut":
			_, rest, _ = strings.Cut(rest, " ")
		default:
			if owner, _, ok := strings.Cut(first, "."); ok { // Color.red = 0
				return typed{owner, ""}
			}
		}
		return typed{rest, ""}
	}
	could, sure := n.meant(n.f.Unit().File.PathTo(id.Pos()), id.Name)
	switch {
	case len(could) == 0 && id.Name == "err":
		return typed{"IError", ""}
	case len(could) == 0 && slices.Contains(n.basic, id.Name):
		return typed{id.Name, ""}
	case len(could) == 0 && provided.MatchString(id.Name):
		return typed{"string", ""}
	case len(could) == 0 || !sure:
		return typed{}
	}
	d := could[0]
	if d.path == n.rel {
		d = n.declared(d.spot, id.Name) // which has its value
	}
	switch {
	case d.typ != "":
		return typed{d.typ, d.path}
	case d.kind == "type":
		return typed{id.Name, d.path}
	case d.value != nil && d.item:
		return n.typeOf(d.value).item()
	case d.value != nil:
		return n.typeOf(d.value).held()
	}
	return typed{}
}

// literal returns the type that a name of a field belongs to: that of the literal at the
// end of path, or of the last parameter of the function that is called.
func (n *namesOf) literal(path []syntax.Node) typed {
	switch x := path[len(path)-1].(type) {
	case *syntax.StructLit:
		if x.Type != nil {
			return n.written(x.Type)
		}
		return n.wanted(path)
	case *syntax.Call:
		if params, _ := n.typeOf(x.Fn).signature(); len(params) > 0 {
			return params[len(params)-1]
		}
	}
	return typed{}
}

// wanted returns the type that the value at the end of path has to have.
func (n *namesOf) wanted(path []syntax.Node) typed {
	x := path[len(path)-1]
	is := func(e syntax.Expr) bool { return syntax.Node(e) == x }
	for i := len(path) - 2; i > 0; i-- {
		switch p := path[i].(type) {
		case *syntax.Binary:
			other := p.X
			if is(other) {
				other = p.Y
			}
			if t := n.typeOf(other); t.text != "" {
				return t
			}
		case *syntax.MatchBranch:
			if m, ok := path[i-1].(*syntax.Match); ok && slices.ContainsFunc(p.Conds, is) {
				return n.typeOf(m.Subject)
			}
		case *syntax.Arg:
			if p.Name != nil {
				return n.typeAt(p.Name)
			}
			if c, ok := path[i-1].(*syntax.Call); ok {
				params, _ := n.typeOf(c.Fn).signature()
				if at := min(slices.Index(c.Args, p), len(params)-1); at >= 0 {
					return params[at]
				}
			}
			return typed{}
		case *syntax.AssignStmt:
			if at := slices.IndexFunc(p.Rhs, is); at >= 0 && at < len(p.Lhs) {
				return n.typeOf(p.Lhs[at])
			}
			return typed{}
		case *syntax.Field:
			return n.written(p.Type)
		case *syntax.Return:
			for _, f := range slices.Backward(path[:i]) {
				switch f := f.(type) {
				case *syntax.FnDecl:
					return n.written(f.Ret).held()
				case *syntax.FnLit:
					return n.written(f.Ret).held()
				}
			}
		case *syntax.FnDecl, *syntax.FnLit, *syntax.Call, *syntax.Index, *syntax.Selector:
			return typed{}
		}
		x = path[i]
	}
	return typed{}
}

var typeName = regexp.MustCompile(`^(?:mut |shared |atomic |[&?!]|'\w+ |\.\.\.)*(\[.*|(?:([\w.]*)\.)?@?(\w+))`)

// split returns the module and the name of a type: `list` and `Node` of `&list.Node[int]`.
// The name of a list is all of it.
func split(typ string) (module, name string) {
	m := typeName.FindStringSubmatch(strings.TrimSpace(typ))
	if m == nil {
		return "", ""
	} else if m[3] == "" {
		return "", m[1]
	}
	return m[2], m[3]
}

// held returns the type of the value that an option or a result has.
func (t typed) held() typed { return typed{strings.TrimLeft(t.text, "?!"), t.file} }

// item returns the type of what a list or a map of some type has.
func (t typed) item() typed {
	text := strings.TrimLeft(strings.TrimPrefix(t.text, "mut "), "&?!.")
	if list := strings.TrimPrefix(text, "map"); strings.HasPrefix(list, "[") {
		return typed{list[closing(list)+1:], t.file}
	} else if text == "string" {
		return typed{"u8", ""}
	}
	return typed{}
}

// closing returns where the bracket ends that a text begins with.
func closing(s string) int {
	depth := 0
	for i := range len(s) {
		switch s[i] {
		case '(', '[':
			depth++
		case ')', ']':
			if depth--; depth == 0 {
				return i
			}
		}
	}
	return len(s) - 1
}

// signature returns the types of the parameters of `fn name(a int, b string) bool`, and what
// it returns.
func (t typed) signature() (params []typed, ret typed) {
	open := strings.IndexByte(t.text, '(')
	if open < 0 || !strings.HasPrefix(t.text, "fn ") {
		return nil, typed{}
	}
	text := t.text[open:]
	end := closing(text)
	for from, i := 1, 1; i <= end; i++ {
		if c := text[i]; i < end && (c == '(' || c == '[') {
			i += closing(text[i:])
		} else if i == end || c == ',' {
			p := strings.TrimPrefix(strings.TrimSpace(text[from:i]), "mut ")
			if name, typ, ok := strings.Cut(p, " "); ok && name != "fn" && name != "map" && !strings.ContainsAny(name, "&[.") {
				p = typ
			}
			if p != "" {
				params = append(params, typed{p, t.file})
			}
			from = i + 1
		}
	}
	return params, typed{strings.TrimSpace(text[end+1:]), t.file}
}
