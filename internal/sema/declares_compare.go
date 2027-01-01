package sema

import "github.com/MARCROCK22/vlupus/internal/syntax"

// This file has what cannot be compared because one side is a struct, a sum type, an interface or a
// function, and the methods that are named where their result is wanted.

// neverEqual reports whether V refuses to compare the two sides of x, of types a and b, of which at
// least one is one of those.
func (c *checker) neverEqual(x *syntax.Binary, a, b Type) bool {
	if !known(a) || !known(b) || len(c.tparams) > 0 || !c.ruled() {
		return false
	}
	a, b = c.under(a), c.under(b)
	refers := isPointer(a) || isPointer(b)
	a, b = c.under(deref(a)), c.under(deref(b))
	if identical(a, b) || !c.onlyWith(a, b) && !c.onlyWith(b, a) {
		return false
	}
	if isNumber(a) || isNumber(b) { // a pointer can be compared with 0
		if refers || c.unsafe > 0 || c.isReference(x.X) || c.isReference(x.Y) {
			return false
		}
	}
	return c.choices(x.X) == nil && c.choices(x.Y) == nil && !c.alsoValue(x.X) && !c.alsoValue(x.Y)
}

// alsoValue reports whether x is the name of a function of this module and of a constant of V, which
// counts where no call is written.
func (c *checker) alsoValue(x syntax.Expr) bool {
	id, ok := bare(x).(*syntax.Ident)
	if !ok {
		return false
	}
	o := c.w.Builtin.Lookup(Plain(id.Name))
	return o != nil && o.Kind.isValue()
}

// onlyWith reports whether a is of a type that can only be compared with others like it, and b is not.
func (c *checker) onlyWith(a, b Type) bool {
	switch b := b.(type) {
	case *Basic:
		if b == Nil || b == None || b == Void || b == Voidptr || isRawPointer(b) {
			return false
		}
	case *Named, *Array, *Fixed, *Map, *Fn:
	default:
		return false
	}
	switch a := a.(type) {
	case *Fn:
		_, same := b.(*Fn)
		return !same
	case *Named:
		o := c.w.decl(c.pkg, a)
		if o == nil || o.Unsure || o.Lang != "" {
			return false
		}
		other, _ := b.(*Named)
		var bo *Object
		if other != nil {
			if bo = c.w.decl(c.pkg, other); bo == nil || bo.Unsure || bo.Lang != "" {
				return false
			}
		}
		switch {
		case o.Kind == StructObj:
			return bo == nil || bo != o && bo.Kind != InterfaceObj
		case o.Kind == SumObj:
			return bo == nil || bo != o
		case o.Kind == InterfaceObj:
			return bo == nil && !c.assignable(a, b)
		}
	}
	return false
}

// uncalled reports x, of type t, if it is a function where the value that it returns is wanted.
func (c *checker) uncalled(x syntax.Expr, t Type) bool {
	f, ok := c.under(t).(*Fn)
	if !ok || len(c.tparams) > 0 || !c.ruled() || c.alsoValue(x) {
		return false
	}
	how := "call it, as in `f()`"
	switch x.(type) {
	case *syntax.Ident, *syntax.Selector:
		how = "call it with `" + c.text(x) + "()`"
		if len(f.Params) > 0 {
			how = "call it with `" + c.text(x) + "(...)`"
		}
	}
	c.errorf(x, "uncalled", "this is a function, not what it returns: "+how)
	return true
}
