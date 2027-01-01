package ide

import (
	"cmp"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// afterMembers is the place of the pieces of code that are made of what is before a dot.
const afterMembers = 5

// postfix offers code made of the value before the dot at start-1, to which path leads. It goes in
// its place: items.for! is a loop. Most of it is only for a value that is a whole statement.
func (c *completer) postfix(start int, path []syntax.Node) {
	i := len(path) - 1
	for ; i > 0; i-- {
		if s, ok := path[i].(*syntax.Selector); ok && s.X.End() < start && start <= s.Sel.Pos() {
			break
		}
	}
	if i <= 0 || c.bare {
		return
	}
	s := path[i].(*syntax.Selector)
	if s.X != c.owner {
		return
	}
	x, t := c.src[s.X.Pos():s.X.End()], sema.Settled(c.owns)
	_, isType := sema.AsType(t)
	if _, isModule := sema.AsModule(t); t == nil || t == sema.Void || isType || isModule || strings.Contains(x, "\n") {
		return
	}
	cut := Edit{Span: c.here(syntax.Span{P: int32(s.X.Pos()), E: int32(start)})}
	offer := func(label string, write func(p *pen, d *draft) bool) { c.piece(label, afterMembers, write, cut) }
	code := func(before, after string) func(*pen, *draft) bool {
		return func(_ *pen, d *draft) bool { d.add(before + x + after); return true }
	}
	block := func(before, after string) func(*pen, *draft) bool {
		return func(_ *pen, d *draft) bool { d.add(before + x + after); d.body(); return true }
	}

	if c.shut(s.X, path[:i]) {
		return
	}
	in := surroundingsOf(path[:i])
	w, pkg := c.in.World, c.in.Pkg
	u := w.Under(pkg, t)
	inside, fails := t, false // what it is once that it is there
	switch o := u.(type) {
	case *sema.Option:
		inside, fails = o.Elem, true
	case *sema.Result:
		inside, fails = o.Elem, true
	}
	around := path[i-1]
	if x, ok := around.(*syntax.Postfix); ok && x.End() == c.off && i > 1 {
		i-- // the ! of items.for! is part of what is typed
		around = path[i-1]
	}
	_, statement := around.(*syntax.ExprStmt)
	statement = statement && !valued(path[:i])
	if start < s.Sel.Pos() { // the name is taken from the next line, with what follows it there
		statement = opens(path[:slices.Index(path, syntax.Node(s))+1])
	}
	if fails {
		if all := c.handlers(in, u, statement || refers(around)); len(all) > 0 {
			offer("or!", func(_ *pen, d *draft) bool { d.add(x + " "); all[0].in(d); return true })
		}
	}
	if !statement {
		return
	}
	fixed := false // V does not let another variable have it
	if id, ok := s.X.(*syntax.Ident); ok {
		use, o := c.in.UseAt(id.Pos()), w.DeclOf(pkg, t)
		fixed = use != nil && use.Obj != nil && c.lent(path, use.Obj, t) || o != nil && o.HasAttr("nocopy")
		if list, ok := u.(*sema.Fixed); ok && !fixed {
			switch t := w.Under(pkg, list.Elem).(type) {
			case *sema.Pointer:
				fixed = true
			case *sema.Basic:
				fixed = t == sema.Voidptr || t == sema.Byteptr || t == sema.Charptr
			}
		}
	}
	fn, _ := path[0].(*syntax.FnDecl)
	allocates := fn == nil || sema.Allocates(fn, c.src)
	names := func(d *draft) { // the variables for what it gives
		all, types := []string(nil), []sema.Type{inside}
		if several, ok := inside.(*sema.Tuple); ok {
			types = several.Elems
		}
		for _, t := range types {
			all = append(all, c.fresh(path, called(t), all...))
		}
		d.each(all)
	}
	if inside != sema.Void && !fixed {
		offer("var!", func(_ *pen, d *draft) bool {
			names(d)
			d.add(" := " + x)
			switch y := s.X.(type) {
			case *syntax.Call: // V copies the map that a cast gives
				if _, isMap := w.Under(pkg, inside).(*sema.Map); isMap && fails {
					if ci := c.in.CallAt(int(y.LParen) + 1); ci == nil || ci.Call != y {
						return false
					}
				}
			case *syntax.Ident, *syntax.Selector, *syntax.Index:
				switch w.Under(pkg, inside).(type) {
				case *sema.Array, *sema.Map:
					if fails || !allocates {
						return false
					}
					d.add(".clone()")
				}
			}
			if fails {
				d.add(" ")
				c.handlers(in, u, false)[0].in(d)
			}
			return true
		})
		if fails && guards(s.X) && t == u { // not an alias
			offer("if!", func(_ *pen, d *draft) bool {
				d.add("if ")
				names(d)
				d.add(" := " + x + " ")
				d.body()
				return true
			})
		}
	}
	if _, ok := u.(*sema.Result); ok {
		return
	}
	if _, several := u.(*sema.Tuple); !several && inside != sema.Void && u != sema.Char && allocates && !c.prints(path, t) {
		offer("print!", code("println(", ")"))
	}
	given := cmp.Or(c.in.WrittenType(s.X), t)
	if ret := c.returns(in); ret != nil && !in.deferred && (sema.Same(ret, given) || w.Fits(pkg, ret, given)) {
		offer("return!", code("return ", ""))
	}
	loop := func(label string, elem sema.Type, first string) {
		offer(label, func(_ *pen, d *draft) bool {
			d.add("for ")
			var names []string
			if first != "" {
				names = append(names, c.fresh(path, first))
			}
			d.each(append(names, c.fresh(path, each(s.X, elem), names...)))
			d.add(" in " + x + " ")
			d.body()
			return true
		})
	}
	switch u := u.(type) {
	case *sema.Option:
		offer("ifnone!", block("if ", " == none "))
	case *sema.Array:
		loop("for!", u.Elem, "")
		loop("fori!", u.Elem, "i")
		if c.changes(s.X) {
			offer("append!", func(_ *pen, d *draft) bool { d.add(x + " << "); d.end(); return true })
		}
	case *sema.Fixed:
		if u.Len >= 0 { // V does not know there what a.reverse() is
			loop("for!", u.Elem, "")
			loop("fori!", u.Elem, "i")
		}
	case *sema.Map:
		loop("for!", u.Val, "key")
	case *sema.Basic:
		switch u {
		case sema.Bool:
			offer("if!", block("if ", " "))
		case sema.String:
			loop("for!", sema.U8, "")
			loop("fori!", sema.U8, "i")
		case sema.Int:
			offer("for!", func(_ *pen, d *draft) bool {
				if n, ok := c.in.Number(s.X); ok && n < 0 { // it would do nothing
					return false
				}
				d.add("for ")
				d.stop(c.fresh(path, "i"))
				d.add(" in 0 .. " + x + " ")
				d.body()
				return true
			})
		}
	case *sema.Pointer:
		offer("ifnil!", block("if ", " == "+null+" "))
		offer("ifnotnil!", block("if ", " != "+null+" "))
	case *sema.Named:
		if o := w.DeclOf(pkg, u); o != nil && matchable(u, o) {
			offer("match!", func(p *pen, d *draft) bool { return p.match(d, x, o) })
		}
	}
}

// valued reports whether the statement that path leads to is what the block around gives, as in
// x := if a { b } else { c }.
func valued(path []syntax.Node) bool {
	for i := len(path) - 1; i > 2; i-- { // path[i] is the statement
		b, ok := path[i-1].(*syntax.Block)
		if !ok || b.Stmts[len(b.Stmts)-1] != path[i] {
			return false
		}
		switch path[i-2].(type) {
		case *syntax.IfBranch, *syntax.MatchBranch:
			i--
		case *syntax.OrExpr, *syntax.Unsafe, *syntax.Lock:
		default:
			return false
		}
		if i -= 2; i == 0 {
			return false
		}
		if _, ok := path[i-1].(*syntax.ExprStmt); !ok {
			return true
		}
	}
	return false
}

// guards reports whether x can come after `if v :=`.
func guards(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Call:
		_, cast := x.Fn.(*syntax.PrefixType)
		return !cast
	case *syntax.Ident, *syntax.Selector, *syntax.Index, *syntax.Unary:
		return true
	}
	return false
}

// shut reports whether x is shared, or part of something that is, and no lock around lets the
// code at the end of path read it.
func (c *completer) shut(x syntax.Expr, path []syntax.Node) bool {
	for {
		id := (*syntax.Ident)(nil)
		var in syntax.Expr
		switch x := x.(type) {
		case *syntax.Ident:
			id = x
		case *syntax.Selector:
			id, in = x.Sel, x.X
		case *syntax.Index:
			in = x.X
		case *syntax.Paren:
			in = x.X
		default:
			return false
		}
		if id != nil {
			if u := c.in.UseAt(id.Pos()); u != nil && u.Obj != nil && u.Obj.Shared() {
				return !c.locked(c.src[x.Pos():x.End()], path)
			}
		}
		if x = in; x == nil {
			return false
		}
	}
}

// locked reports whether there is a lock for what is written as x around the end of path.
func (c *completer) locked(x string, path []syntax.Node) bool {
	return slices.ContainsFunc(path, func(n syntax.Node) bool {
		l, ok := n.(*syntax.Lock)
		return ok && slices.ContainsFunc(l.Exprs, func(y syntax.Expr) bool { return c.src[y.Pos():y.End()] == x })
	})
}

// prints reports whether the function that path leads to is one of those that println calls for
// a value of type t: its str(), or what that calls. V does not let them print one.
func (c *completer) prints(path []syntax.Node, t sema.Type) bool {
	w, pkg := c.in.World, c.in.Pkg
	d, _ := path[0].(*syntax.FnDecl)
	for d != nil {
		switch u := t.(type) {
		case *sema.Pointer:
			t = u.Elem
			continue
		case *sema.Option:
			t = u.Elem
			continue
		case *sema.Array:
			t = u.Elem
			continue
		case *sema.Fixed:
			t = u.Elem
			continue
		case *sema.Map:
			t = u.Val
			continue
		}
		break
	}
	o := w.DeclOf(pkg, t)
	if o == nil && pkg.SameModule(w.Builtin) { // where the numbers have their methods
		return true
	}
	if d == nil || o == nil || o.Pkg == nil || !o.Pkg.SameModule(pkg) {
		return false
	}
	var calls []*sema.Object
	add := func(o *sema.Object) {
		if o != nil && !slices.Contains(calls, o) {
			calls = append(calls, o)
		}
	}
	add(w.MemberOf(pkg, o, "str"))
	for i := 0; i < len(calls); i++ {
		f, ok := calls[i].Node.(*syntax.FnDecl)
		if !ok || f.Body == nil {
			continue
		}
		in := calls[i].Unit.File
		if f.Name.Name == d.Name.Name && methodOf(f, in.Src) == methodOf(d, c.src) {
			return true
		}
		in.FillIn(f.Body.Span)
		syntax.Walk(f.Body, func(n syntax.Node) bool {
			if call, ok := n.(*syntax.Call); ok {
				switch f := call.Fn.(type) {
				case *syntax.Ident:
					add(o.Pkg.Function(f.Name))
				case *syntax.Selector:
					add(w.MemberOf(pkg, o, f.Sel.Name))
				}
			}
			return true
		})
	}
	return false
}

// methodOf returns the name of the type that d is a method of, "" if it is none.
func methodOf(d *syntax.FnDecl, src string) string {
	if d.Receiver == nil {
		return ""
	}
	return strings.TrimLeft(src[d.Receiver.Type.Pos():d.Receiver.Type.End()], "&")
}

// match writes one of x, of the enum or the sum type o, with all of its branches.
func (p *pen) match(d *draft, x string, o *sema.Object) bool {
	var patterns []string
	members, before := p.in.World.MembersOf(o), ""
	if o.Kind == sema.SumObj {
		if before = p.typ(p.in.World.TypeOf(o)); before == "" {
			return false
		}
	}
	for _, v := range members {
		patterns = append(patterns, before+"."+v.Spelled())
	}
	if len(members) == 0 {
		for _, t := range p.in.World.Variants(o) {
			patterns = append(patterns, p.typ(t))
		}
	}
	if len(patterns) == 0 || slices.Contains(patterns, "") {
		return false
	}
	d.add("match " + x + " {\n")
	for _, pattern := range patterns {
		d.add("\t" + pattern + " {")
		d.stop("")
		d.add("}\n")
	}
	if o.HasAttr("non_exhaustive") && o.Pkg != p.in.Pkg && !o.HasAttr("flag") { // it may have more in the future
		d.add("\telse {")
		d.stop("")
		d.add("}\n")
	}
	d.add("}")
	return true
}

// opens reports whether a statement begins with the value that path leads to.
func opens(path []syntax.Node) bool {
	x := path[len(path)-1]
	for _, n := range slices.Backward(path) {
		if _, ok := n.(*syntax.Block); ok {
			break
		} else if n.Pos() != x.Pos() {
			return false
		}
	}
	return true
}

// handler is a block for what has no value, with something to write in the middle.
type handler struct{ before, value, after string }

func (h handler) in(d *draft) {
	if d.add(h.before); h.value != "" || strings.HasSuffix(h.before, "'") {
		d.stop(h.value)
	}
	d.add(h.after)
}

// refers reports whether the code around a value takes its address or shares it. V wants then a
// reference in its place, or something that is shared already.
func refers(around syntax.Node) bool {
	switch n := around.(type) {
	case *syntax.Unary:
		return n.Op == syntax.Amp
	case *syntax.DefineStmt:
		return slices.ContainsFunc(n.Vars, func(b *syntax.Binding) bool { return b.Kind == syntax.KwShared })
	}
	return false
}

// handlers returns the ways to go on when a value of type t, an option or a result, is not there.
// The first one is what the function around does more often. bare tells that no value can be given.
func (c *completer) handlers(in surroundings, t sema.Type, bare bool) (all []handler) {
	elem, err := sema.Type(sema.Void), "err"
	switch t := t.(type) {
	case *sema.Option:
		elem, err = t.Elem, ""
	case *sema.Result:
		elem = t.Elem
	}
	fail := func(how string) handler {
		if err != "" {
			return handler{before: "or { " + how + "(err) }"}
		}
		return handler{"or { " + how + "('", "", "') }"}
	}
	leaves := in.fn != nil && !in.deferred && !in.lambda
	ret, _ := in.ret.(*syntax.PrefixType)
	if leaves && ret != nil && ret.Op == syntax.Not {
		if err != "" {
			all = append(all, handler{before: "or { return err }"})
		} else {
			all = append(all, fail("return error"))
		}
	} else if leaves && ret != nil && ret.Op == syntax.Question {
		all = append(all, handler{before: "or { return none }"})
	}
	if !bare {
		p := c.pen(c.off)
		value := p.typed(elem)
		if value != "" && value != null && len(p.imports) == 0 && !strings.HasPrefix(value, "struct{") { // which begins a declaration
			all = append(all, handler{"or { ", value, " }"})
		}
	}
	if d, _ := in.fn.(*syntax.FnDecl); leaves && in.ret == nil && (d == nil || d.Name.Name != "main" && !sema.NeverReturns(d, c.src)) {
		all = append(all, handler{before: "or { return }"})
	}
	return append(all, fail("panic"))
}

// returns gives the type of what the function around returns, nil if it is not known.
func (c *completer) returns(in surroundings) sema.Type {
	var f *sema.Fn
	switch d := in.fn.(type) {
	case *syntax.FnDecl:
		if u := c.in.UseAt(d.Name.Pos()); u != nil && u.Obj != nil {
			f = c.in.World.Signature(u.Obj)
		}
	case *syntax.FnLit:
		f, _ = c.in.TypeOf(d).(*sema.Fn)
	}
	if f == nil || f.Ret == sema.Void {
		return nil
	}
	return f.Ret
}

// changes reports whether x is a variable, or something in one, that can change.
func (c *completer) changes(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Ident:
		u := c.in.UseAt(x.Pos())
		return u != nil && u.Obj != nil && u.Obj.Mut
	case *syntax.Selector:
		u := c.in.UseAt(x.Sel.Pos())
		return u != nil && u.Obj != nil && u.Obj.Kind == sema.FieldObj && u.Obj.Mut && c.changes(x.X)
	}
	return false
}

// fresh returns a name for a new variable that neither others nor the function which path leads to
// have: base, or with a number after it.
func (c *completer) fresh(path []syntax.Node, base string, others ...string) string {
	text := c.src
	if d, ok := path[0].(*syntax.FnDecl); ok {
		text = c.src[d.Pos():d.End()]
	}
	for n, name := 2, base; ; n++ {
		if !c.reserves(name) && !slices.Contains(others, name) && !mentions(text, name) && c.in.Pkg.Lookup(name) == nil {
			return name
		}
		name = base + strconv.Itoa(n)
	}
}

// reserves reports whether V does not take name for a variable in the file, whatever it declares.
func (v *view) reserves(name string) bool {
	return syntax.Reserved(name) || sema.IsBasic(name) || name == v.in.Unit.Module ||
		slices.ContainsFunc(v.in.Unit.Imports, func(im sema.Import) bool { return im.Name == name })
}

// each returns a name for one of the elements of x, which have type t: item for items.
func each(x syntax.Expr, t sema.Type) string {
	name := ""
	switch x := x.(type) {
	case *syntax.Ident:
		name = sema.Plain(x.Name)
	case *syntax.Selector:
		name = sema.Plain(x.Sel.Name)
	}
	switch {
	case strings.HasSuffix(name, "ies") && len(name) > 4:
		return name[:len(name)-3] + "y"
	case strings.HasSuffix(name, "s") && !strings.HasSuffix(name, "ss") && len(name) > 2:
		return name[:len(name)-1]
	}
	return called(t)
}
