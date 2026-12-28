package main

import (
	"path/filepath"
	"regexp"
	"slices"
	"strings"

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
	could, sure := n.meant(path, a.name)
	is := slices.ContainsFunc(could, func(d declared) bool { return d.spot == ours })
	switch {
	case ours.path != "" && is && (sure || len(could) == 1):
		n.r.ok(n.quiet+": the only declaration that it could be", 1)
	case ours.path != "" && !is && magic[a.name]:
		n.skip(n.quiet+" about it, err and the like", a)
	case ours.path != "" && is:
		n.skip(n.quiet+" and several types have that member: "+n.around(a.off), a)
	case ours.path != "" && sure:
		bad("another, and " + n.quiet)
	case ours.path != "":
		bad("not a declaration of that name, and " + n.quiet)
	case n.inside(path, a):
		n.skip("neither knows the names in "+strings.TrimPrefix(foreign(path, a.name), "words of "), a)
	case foreign(path, a.name) != "":
		n.r.ok("neither says anything: "+foreign(path, a.name), 1)
	case len(could) == 0:
		n.r.ok("neither says anything: nothing that it could be is declared", 1)
	case sure:
		bad("nothing, and " + n.quiet)
	default:
		n.skip("neither knows what the name before it is: "+n.around(a.off), a)
	}
}

// inside tells whether a word of SQL or assembly could be a name of V.
func (n *namesOf) inside(path []syntax.Node, a answer) bool {
	_, isLocal := n.local(a.name, a.off)
	switch path[len(path)-1].(type) {
	case *syntax.Asm:
		return isLocal
	case *syntax.Sql:
		return isLocal || len(n.filter(a.name, func(d declared) bool { return d.kind == "field" })) > 0
	}
	return false
}

var provided = regexp.MustCompile(`^@[A-Z_]+$`)

// foreign tells what the names are that nothing declares, "" if this is not one.
func foreign(path []syntax.Node, name string) string {
	id := path[len(path)-1]
	switch id.(type) {
	case *syntax.Attr:
		return "words of attributes"
	case *syntax.Asm:
		return "words of assembly"
	case *syntax.Sql:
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

func (n *namesOf) filter(name string, f func(d declared) bool) (out []declared) {
	for _, d := range n.known[strings.TrimPrefix(name, "@")] {
		if f(d) {
			out = append(out, d)
		}
	}
	return out
}

// meant lists the declarations that the name at the end of path could stand for. It is
// not sure of them if it does not know the type that has it.
func (n *namesOf) meant(path []syntax.Node, name string) (could []declared, sure bool) {
	id, ok := path[len(path)-1].(*syntax.Ident)
	if !ok || len(path) < 2 {
		return nil, false
	}
	here := spot{n.rel, id.Pos()}
	if d := n.declared(here, name); d.kind != "local" && d.lang == "" {
		return []declared{d}, true
	}
	owner := ""
	switch p := path[len(path)-2].(type) {
	case *syntax.Selector:
		if p.Sel != id {
			return n.free(name, id.Pos()), true
		}
		if x, ok := p.X.(*syntax.Ident); ok {
			if x.Name == "C" || x.Name == "JS" {
				return n.filter(name, func(d declared) bool { return d.lang == x.Name && d.owner == "" }), true
			}
			if _, isLocal := n.local(x.Name, x.Pos()); !isLocal && n.module(x.Name) != "" {
				in := "/" + n.module(x.Name)
				return n.filter(name, func(d declared) bool {
					return d.owner == "" && d.lang == "" && strings.HasSuffix("/"+filepath.ToSlash(filepath.Dir(d.path)), in)
				}), true
			}
		}
		owner = n.typeOf(p.X)
	case *syntax.EnumVal:
		owner = n.wanted(path[:len(path)-1])
		for strings.HasPrefix(owner, "[") {
			owner = item(owner)
		}
	case *syntax.Arg:
		if p.Name != id {
			return n.free(name, id.Pos()), true
		}
		owner = n.literal(path[:len(path)-2])
	case *syntax.FnDecl, *syntax.StructDecl, *syntax.InterfaceDecl, *syntax.TypeDecl:
		if d := n.declared(here, name); d.lang != "" {
			return n.filter(name, func(x declared) bool { return x.lang == d.lang && x.owner == d.owner }), true
		}
		return n.free(name, id.Pos()), true
	default:
		return n.free(name, id.Pos()), true
	}
	if owner != "" {
		if could := n.members(owner, name, 4); len(could) > 0 {
			return could, true
		}
	}
	return n.filter(name, func(d declared) bool { return d.owner != "" }), false
}

// free lists what a name can stand for that nothing comes before.
func (n *namesOf) free(name string, off int) []declared {
	if d, ok := n.local(strings.TrimPrefix(name, "@"), off); ok {
		return []declared{d}
	}
	for _, in := range []func(d declared) bool{
		func(d declared) bool { return d.path == n.rel },
		func(d declared) bool { return filepath.Dir(d.path) == filepath.Dir(n.rel) },
		func(d declared) bool { return filepath.ToSlash(filepath.Dir(d.path)) == "vlib/builtin" },
		func(d declared) bool {
			for _, im := range n.f.Unit().File.Imports {
				if slices.ContainsFunc(im.Syms, func(id *syntax.Ident) bool { return id.Name == name }) && inModule(d, importPath(im)) {
					return true
				}
			}
			return false
		},
	} {
		if out := n.filter(name, func(d declared) bool { return d.owner == "" && d.lang == "" && in(d) }); len(out) > 0 {
			return out
		}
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

func inModule(d declared, module string) bool {
	return strings.HasSuffix("/"+filepath.ToSlash(filepath.Dir(d.path)), "/"+module)
}

// module returns the path of the module that this file gives a name to.
func (n *namesOf) module(name string) string {
	for _, im := range n.f.Unit().Imports {
		if im.Name == name {
			return strings.ReplaceAll(im.Path, ".", "/")
		}
	}
	return ""
}

// members lists what a type has with a name, or those that it embeds or is made of.
func (n *namesOf) members(typ, name string, depth int) (out []declared) {
	module, owner := split(typ)
	if module != "" && n.module(module) != "" {
		module = n.module(module)
	}
	// near keeps those of the module of the type, if it has any
	near := func(list []declared) []declared {
		for _, in := range []func(d declared) bool{
			func(d declared) bool { return module != "" && inModule(d, module) },
			func(d declared) bool { return module == "" && filepath.Dir(d.path) == filepath.Dir(n.rel) },
		} {
			if out := slices.DeleteFunc(slices.Clone(list), func(d declared) bool { return !in(d) }); len(out) > 0 {
				return out
			}
		}
		return list
	}
	out = near(n.filter(name, func(d declared) bool { return d.owner == owner }))
	if len(out) == 0 && depth > 0 {
		for _, t := range near(n.filter(owner, func(d declared) bool { return d.kind == "type" && d.owner == "" })) {
			for _, up := range t.ups {
				out = append(out, n.members(up, name, depth-1)...)
			}
		}
	}
	return out
}

// typeOf returns the type of a value, "" if it is not simple to tell.
func (n *namesOf) typeOf(x syntax.Expr) string {
	text := func(x syntax.Expr) string {
		if x == nil {
			return ""
		}
		return n.f.Text()[x.Pos():x.End()]
	}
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
		return strings.TrimLeft(n.typeOf(x.X), "?!")
	case *syntax.OrExpr:
		return strings.TrimLeft(n.typeOf(x.X), "?!")
	case *syntax.Call:
		t := n.typeOf(x.Fn)
		if strings.HasPrefix(t, "fn ") {
			_, t = signature(t)
		}
		return t
	case *syntax.Index:
		t := n.typeOf(x.X)
		if len(x.Args) == 1 {
			if _, part := x.Args[0].(*syntax.Range); part || strings.HasPrefix(t, "fn ") {
				return t
			}
		}
		return item(t)
	case *syntax.StructLit:
		return text(x.Type)
	case *syntax.AsExpr:
		return text(x.Type)
	case *syntax.StringLit:
		return "string"
	case *syntax.ArrayLit:
		if len(x.Elems) > 0 {
			return "[]" + n.typeOf(x.Elems[0])
		}
	}
	return ""
}

// typeAt returns the type of what a name of the file stands for, the name of a type itself.
func (n *namesOf) typeAt(id *syntax.Ident) string {
	if n.deep > 8 {
		return ""
	}
	n.deep++
	defer func() { n.deep-- }()
	if i, ok := n.asked[id.Pos()]; ok && n.list[i].hover != "" {
		first, rest, _ := strings.Cut(n.list[i].hover, " ")
		switch first {
		case "fn":
			return "fn " + rest
		case "struct", "union", "enum", "interface", "type":
			first, _, _ = strings.Cut(rest, " ")
			return first
		case "const", "__global", "mut":
			_, rest, _ = strings.Cut(rest, " ")
			return rest
		}
		if owner, _, ok := strings.Cut(first, "."); ok { // Color.red = 0
			return owner
		}
		return rest
	}
	could, sure := n.meant(n.f.Unit().File.PathTo(id.Pos()), id.Name)
	if len(could) == 0 || !sure && len(could) > 1 {
		return ""
	}
	switch d := could[0]; {
	case d.typ != "":
		return d.typ
	case d.kind == "type":
		return id.Name
	case d.value != nil && d.item:
		return item(n.typeOf(d.value))
	case d.value != nil:
		return strings.TrimLeft(n.typeOf(d.value), "?!")
	}
	return ""
}

// literal returns the type that a name of a field belongs to: that of the literal at the
// end of path, or of the last parameter of the function that is called.
func (n *namesOf) literal(path []syntax.Node) string {
	switch x := path[len(path)-1].(type) {
	case *syntax.StructLit:
		if x.Type != nil {
			return n.typeOf(x)
		}
		return n.wanted(path)
	case *syntax.Call:
		if params, _ := signature(n.typeOf(x.Fn)); len(params) > 0 {
			return params[len(params)-1]
		}
	}
	return ""
}

// wanted returns the type that the value at the end of path has to have.
func (n *namesOf) wanted(path []syntax.Node) string {
	text := func(x syntax.Expr) string {
		if x == nil {
			return ""
		}
		return n.f.Text()[x.Pos():x.End()]
	}
	x := path[len(path)-1]
	for i := len(path) - 2; i > 0; i-- {
		switch p := path[i].(type) {
		case *syntax.Binary:
			other := p.X
			if syntax.Node(other) == x {
				other = p.Y
			}
			if t := n.typeOf(other); t != "" {
				return t
			}
		case *syntax.MatchBranch:
			if m, ok := path[i-1].(*syntax.Match); ok && slices.ContainsFunc(p.Conds, func(c syntax.Expr) bool { return syntax.Node(c) == x }) {
				return n.typeOf(m.Subject)
			}
		case *syntax.Arg:
			if p.Name != nil {
				return n.typeAt(p.Name)
			}
			c, ok := path[i-1].(*syntax.Call)
			if !ok {
				return ""
			}
			params, _ := signature(n.typeOf(c.Fn))
			if len(params) == 0 {
				return ""
			}
			return params[min(slices.Index(c.Args, p), len(params)-1)]
		case *syntax.AssignStmt:
			if at := slices.IndexFunc(p.Rhs, func(r syntax.Expr) bool { return syntax.Node(r) == x }); at >= 0 && at < len(p.Lhs) {
				return n.typeOf(p.Lhs[at])
			}
			return ""
		case *syntax.Field:
			return text(p.Type)
		case *syntax.Return:
			for _, f := range slices.Backward(path[:i]) {
				switch f := f.(type) {
				case *syntax.FnDecl:
					return text(f.Ret)
				case *syntax.FnLit:
					return text(f.Ret)
				}
			}
		case *syntax.FnDecl, *syntax.FnLit, *syntax.Call, *syntax.Index, *syntax.Selector:
			return ""
		}
		x = path[i]
	}
	return ""
}

var typeName = regexp.MustCompile(`^(?:mut |shared |atomic |[&?!]|\.\.\.)*(?:\[\w*\]|(map)\[|(?:([\w.]*)\.)?@?(\w+))`)

// split returns the module and the name of a type: `list` and `Node` of `&list.Node[int]`.
func split(typ string) (module, name string) {
	m := typeName.FindStringSubmatch(strings.TrimSpace(typ))
	switch {
	case m == nil:
		return "", ""
	case m[1]+m[3] == "":
		return "", "array"
	}
	return m[2], m[1] + m[3]
}

// item returns the type of what a list or a map of some type has.
func item(typ string) string {
	typ = strings.TrimLeft(strings.TrimPrefix(typ, "mut "), "&?!.")
	key, isMap := strings.CutPrefix(typ, "map")
	if i := closing(key); strings.HasPrefix(key, "[") && i > 0 {
		return key[i+1:]
	} else if typ == "string" && !isMap {
		return "u8"
	}
	return ""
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
	return -1
}

// signature returns the types of the parameters of `fn name(a int, b string) bool`, and what
// it returns.
func signature(typ string) (params []string, ret string) {
	open := strings.IndexByte(typ, '(')
	if open < 0 || !strings.HasPrefix(typ, "fn ") {
		return nil, ""
	}
	typ = typ[open:]
	end := closing(typ)
	if end < 0 {
		return nil, ""
	}
	depth, from := 0, 1
	add := func(p string) {
		p = strings.TrimPrefix(strings.TrimSpace(p), "mut ")
		if name, t, ok := strings.Cut(p, " "); ok && name != "fn" && !strings.HasPrefix(name, "&") {
			p = t
		}
		if p != "" {
			params = append(params, p)
		}
	}
	for i := 1; i < end; i++ {
		switch typ[i] {
		case '(', '[':
			depth++
		case ')', ']':
			depth--
		case ',':
			if depth == 0 {
				add(typ[from:i])
				from = i + 1
			}
		}
	}
	add(typ[from:end])
	return params, strings.TrimSpace(typ[end+1:])
}
