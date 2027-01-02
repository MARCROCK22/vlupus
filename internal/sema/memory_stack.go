package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// onStack returns the struct that t is, unless all its values live in the heap.
func (c *checker) onStack(t Type) *Object {
	n, ok := c.under(t).(*Named)
	if !ok {
		return nil
	}
	if o := c.w.decl(c.pkg, n); o != nil && o.Kind == StructObj && !o.HasAttr("heap") {
		return o
	}
	return nil
}

// stays reports x if it is a parameter that refers to a struct and is kept in a variable or in a field: the
// struct can be in the stack of the function that calls. V only looks at the parameters of the whole function.
func (c *checker) stays(x syntax.Expr) {
	id, ok := x.(*syntax.Ident)
	if !ok || c.decl == nil || !c.safely() {
		return
	}
	o, _ := c.local(Plain(id.Name))
	if o == nil || o.Kind != ParamObj {
		return
	}
	p, ok := o.Node.(*syntax.Param)
	if !ok || p.Mut || !slices.Contains(c.decl.Params, p) {
		return
	}
	if to, ok := p.Type.(*syntax.PrefixType); !ok || to.Op != syntax.Amp {
		return
	}
	t, ok := o.Type.(*Pointer)
	if !ok {
		return
	}
	if s := c.onStack(t.Elem); s != nil {
		c.rule(x, Error, "unsafe", "`"+id.Name+"` can refer to the stack of who calls, so only `unsafe` can keep it: make `"+s.Name+"` `@[heap]`, or use `unsafe { "+id.Name+" }`")
	}
}

// staysInside reports x, that is given for a field of type t of the struct s.
func (c *checker) staysInside(x syntax.Expr, t Type, s *Object) {
	if _, ok := x.(*syntax.Ident); ok && !s.HasAttr("heap") {
		if _, ok := t.(*Pointer); ok || t == Voidptr {
			c.stays(x)
		}
	}
}

// outlives reports x, the value that a function returns where want is wanted, if it refers to something that goes
// away with the function: the variable of a loop or the value behind a `mut` parameter.
func (c *checker) outlives(x syntax.Expr, want Type) {
	switch y := x.(type) {
	case *syntax.Unary:
		id, ok := y.X.(*syntax.Ident)
		if !ok || y.Op != syntax.Amp || !c.safely() {
			return
		}
		if o, _ := c.local(Plain(id.Name)); o != nil && o.turns && !o.Mut {
			c.rule(x, Error, "unsafe", "`"+id.Name+"` goes away with the loop: declare it with `mut` to return a reference to the element")
		}
	case *syntax.Ident:
		if !isAddress(c.under(want)) || !c.safely() {
			return
		}
		o, _ := c.local(Plain(y.Name))
		if o == nil || o.Kind != ParamObj || !o.Mut || o.Shared() {
			return
		}
		if p, ok := o.Node.(*syntax.Param); !ok || !p.Mut || isPrefixed(p.Type) {
			return
		}
		if s := c.onStack(o.Type); s != nil {
			c.rule(x, Error, "unsafe", "`"+y.Name+"` can be in the stack of who calls: make `"+s.Name+"` `@[heap]` to return a reference to it")
		}
	}
}

// isPrefixed reports whether x is written as a reference.
func isPrefixed(x syntax.Expr) bool {
	p, ok := x.(*syntax.PrefixType)
	return ok && p.Op == syntax.Amp
}

// borrows reports whether x, a method m of a value of type t that is used as a value, changes a variable
// that holds no reference: what is called later would change what may not be there.
func (c *checker) borrows(x *syntax.Selector, m *Member, t Type) bool {
	if m == nil || m.Obj == nil || m.Obj.Kind != MethodObj || t == nil || !known(t) || isAddress(c.under(t)) {
		return false
	}
	return m.Obj.Mut && c.ofVariable(x.X)
}

// ofVariable reports whether x is a variable, or a part of one, and not only a value.
func (c *checker) ofVariable(x syntax.Expr) bool {
	for {
		switch y := bare(x).(type) {
		case *syntax.Ident:
			o, _ := c.local(Plain(y.Name))
			return o != nil && (o.Kind == VarObj || o.Kind == ParamObj) && !o.ref
		case *syntax.Index:
			if c.info == nil || isA[*Map](c.base(c.info.typeOf(y.X))) || len(y.Args) == 1 && isA[*syntax.Range](y.Args[0]) {
				return false
			}
			x = y.X
		case *syntax.Selector:
			x = y.X
		default:
			return false
		}
	}
}

// outlasts reports x, which is returned or kept somewhere, if it is a method that changes a variable of
// this function.
func (c *checker) outlasts(x syntax.Expr) {
	for {
		y := bare(x)
		if call, ok := y.(*syntax.Call); ok && len(call.Args) == 1 && c.info != nil && isA[*typeValue](c.info.typeOf(call.Fn)) {
			x = call.Args[0].X
			continue
		}
		if c.isTied(y) {
			c.rule(y, Error, "reference", "`"+c.text(y)+"` changes a variable, which may not be there when it is called: make that a reference, as in `mut x := &T{}`")
		}
		return
	}
}

// keepsMethod is outlasts for the field of a struct, of type to, that gets x, which is of type t. It can be
// of a function that takes a voidptr before the rest: V gives it the variable then.
func (c *checker) keepsMethod(x syntax.Expr, to, t Type) {
	want, _ := c.under(c.option(to)).(*Fn)
	if got, ok := c.under(t).(*Fn); ok && want != nil && len(want.Params) == len(got.Params)+1 && c.under(want.Params[0].Type) == Voidptr {
		return
	}
	c.outlasts(x)
}

// isTied reports whether x is a method that changes a variable of this function, or a variable with one.
func (c *checker) isTied(x syntax.Expr) bool {
	if id, ok := x.(*syntax.Ident); ok {
		o, _ := c.local(Plain(id.Name))
		return o != nil && slices.Contains(c.ties, o)
	}
	return c.tied != nil && c.tied == x
}

// boundMethod reports x, a method m of a value of type t that is used as a value, if it takes a reference to one
// that can be in the stack.
func (c *checker) boundMethod(x *syntax.Selector, m *Member, t Type) {
	if c.borrows(x, m, t) {
		c.tied = x
	}
	if m != nil && m.Obj != nil && m.Obj.Owner != nil && m.Obj.Owner.Kind == InterfaceObj && m.Obj.HasAttr("unsafe") && c.safely() {
		c.rule(x, Error, "unsafe", "`"+m.Name+"` is `@[unsafe]`: take it in an `unsafe` block")
		return
	}
	if m == nil || m.Obj == nil || m.Obj.Kind != MethodObj || !m.Obj.byPointer() || !c.safely() {
		return
	}
	d := m.Obj.Node.(*syntax.FnDecl)
	if d.Receiver.Mut || len(m.Obj.TypeParams()) > 0 {
		return
	}
	n, ok := c.under(deref(t)).(*Named)
	if !ok || len(n.Args) > 0 {
		return
	}
	s := c.onStack(n)
	if s == nil || m.Obj.Pkg == nil {
		return
	}
	if of := m.Obj.Pkg.Lookup(receiverOf(m.Obj)); of == nil || of.Kind != StructObj { // those of another name are others
		return
	}
	switch y := addressOf(x.X).(type) {
	case *syntax.StructLit:
		return
	case *syntax.Ident: // V knows when it can only be one that is written
		if o, _ := c.local(Plain(y.Name)); o != nil && o.Kind == VarObj && isAddress(c.under(o.Type)) && (o.Mut || o.made) {
			return
		}
	}
	c.rule(x, Error, "unsafe", "`"+m.Name+"` keeps a reference to a `"+s.Name+"` that can be in the stack: make it `@[heap]`, or use `unsafe { "+c.text(x)+" }`")
}

// takesAddressOf reports whether x is `&` and something.
func takesAddressOf(x syntax.Expr) bool { return addressOf(x) != bare(x) }

// addressOf returns what x is the address of, or x itself, without parentheses.
func addressOf(x syntax.Expr) syntax.Expr {
	x = bare(x)
	if u, ok := x.(*syntax.Unary); ok && u.Op == syntax.Amp {
		return bare(u.X)
	}
	return x
}

// isMade reports whether x is a reference to a struct that is written there, or a variable that can have one.
func (c *checker) isMade(x syntax.Expr) bool {
	switch y := bare(x).(type) {
	case *syntax.Unary:
		_, ok := bare(y.X).(*syntax.StructLit)
		return ok && y.Op == syntax.Amp
	case *syntax.Ident:
		o, _ := c.local(Plain(y.Name))
		return o != nil && o.Kind == VarObj && (o.made || o.Mut) && isAddress(c.under(o.Type))
	}
	return false
}

// behind reports x, a reference of type t, that is given for a field or an argument of type to, if that is an
// option of what it refers to.
func (c *checker) behind(x syntax.Expr, to, t Type, field bool) bool {
	opt, ok := c.under(to).(*Option)
	if !ok || !c.plainlyOrUnsafe() {
		return false
	}
	if o := c.variable(x); o != nil && o.Refers() {
		return false
	}
	if from, ok := c.under(t).(*Option); ok && field { // ?T for ?&T
		if _, ok := opt.Elem.(*Pointer); !ok || isAddress(c.under(from.Elem)) || !known(from.Elem) {
			return false
		}
		if _, ok := x.(*syntax.Ident); !ok {
			return false
		}
		c.rule(x, Error, "mismatch", "expected `"+c.fmt(to)+"`, not `"+c.fmt(t)+"`: that has no reference to what it holds")
		return true
	}
	p, ok := c.under(t).(*Pointer)
	if !ok || !known(p) || c.sumElsewhere(opt.Elem) {
		return false
	}
	switch in := c.under(opt.Elem).(type) {
	case nil, *Pointer, *TypeParam:
		if _, alias := opt.Elem.(*Named); !alias || !field || in == nil {
			return false
		}
	case *Basic:
		if _, alias := opt.Elem.(*Named); isRawPointer(in) && !alias {
			return false
		}
	case *Named:
		if o := c.w.decl(c.pkg, in); o == nil || o.Kind == InterfaceObj && (!field || len(blocksOf(bare(x))) > 0) {
			return false
		}
	}
	if isAddress(c.under(opt.Elem)) && !field {
		return false
	}
	c.rule(x, Error, "mismatch", "expected `"+c.fmt(to)+"`, not `"+c.fmt(t)+"`: give the value, with `*`")
	return true
}

// fixedBehind reports x, a reference of type t, that is given for a field of type to, if both are arrays of a fixed size. V takes one
// for a field of any other type.
func (c *checker) fixedBehind(x syntax.Expr, to, t Type, name string) bool {
	p, ok := t.(*Pointer)
	if !ok || !isA[*Fixed](c.under(to)) || !isA[*Fixed](c.under(p.Elem)) || !known(p) || !known(to) {
		return false
	}
	c.rule(x, Error, "mismatch", "field `"+name+"`: expected `"+c.fmt(to)+"`, not `"+c.fmt(t)+"`: give the value, without `&`")
	return true
}

// sumElsewhere reports whether t is a sum type of a module other than `main`, for which V takes a reference too, and the other way
// around: it compares their names without what is written before them.
func (c *checker) sumElsewhere(t Type) bool {
	n, ok := c.under(t).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	return o == nil || o.Kind == SumObj && (o.Pkg == nil || o.Pkg.Name != "main")
}

// returnsReference reports x, a reference of type t, that is returned where want is what it refers to.
func (c *checker) returnsReference(x syntax.Expr, want, t Type) bool {
	p, ok := t.(*Pointer)
	if !ok || !known(p) || !c.plainlyOrUnsafe() {
		return false
	}
	to := want
	if opt, ok := c.under(want).(*Option); ok {
		to = opt.Elem
	} else if _, ok := c.under(want).(*Result); ok {
		return false
	}
	if !known(to) || c.under(to) == Voidptr || c.isCast(bare(x)) || c.interfaceOf(to) != nil {
		return false
	}
	if n, ok := to.(*Named); ok {
		if o := c.w.decl(c.pkg, n); o != nil && o.Kind == AliasObj {
			if d, ok := o.Node.(*syntax.TypeDecl); ok && len(d.Variants) == 1 && isShared(d.Variants[0]) { // it is a reference itself
				return false
			}
		}
	}
	if v := c.variable(x); v != nil && (v.Mut || v.Refers()) { // V takes what those refer to
		return false
	}
	if _, ok := bare(x).(*syntax.If); ok {
		return false
	}
	if c.sumElsewhere(to) {
		return false
	}
	if !identical(c.under(to), c.under(p.Elem)) {
		n, ok := c.under(to).(*Named)
		if !ok {
			return false
		}
		o := c.w.decl(c.pkg, n)
		if o == nil || o.Kind != SumObj || len(n.Args) > 0 {
			return false
		}
		if of := c.w.info(o).variants; !slices.ContainsFunc(of, func(v Type) bool { return identical(v, p.Elem) }) ||
			slices.ContainsFunc(of, func(v Type) bool { return isAddress(c.under(v)) }) {
			return false
		}
	}
	c.rule(x, Error, "mismatch", "return value: expected `"+c.fmt(want)+"`, not `"+c.fmt(t)+"`: return the value, with `*`")
	return true
}
