package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has the conversions that V refuses because of what a type is declared as: a struct, a
// sum type, an interface or a function takes only what it is made of.

// badCast reports x, a value of type from, if it cannot be converted to the type to.
func (c *checker) badCast(x syntax.Expr, to, from Type) bool {
	if from == None {
		return false
	}
	u := c.under(to)
	switch u := u.(type) {
	case *Basic:
		return isNumber(u) && c.badNumber(x, u, to, from)
	case *Fn, *Named:
	case *Option:
		if _, both := c.under(from).(*Option); both {
			return false
		}
		if _, isFn := c.under(u.Elem).(*Fn); !isFn && !c.isKind(u.Elem, SumObj) && !(isNumber(c.under(from)) && c.isKind(u.Elem, StructObj)) {
			return false
		}
		return c.badCast(x, u.Elem, from)
	default:
		return false
	}
	if !c.ruled() || len(c.tparams) > 0 || from == nil || from == Void || !known(from) || !known(to) {
		return false
	}
	if t, ok := u.(*Fn); ok {
		return c.badFn(x, t, to, from)
	}
	n := u.(*Named)
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Unsure || o.Lang != "" || n.foreign() || o.Kind == StructObj && o.Pkg == c.w.Builtin {
		return false
	}
	why := ""
	switch o.Kind {
	case StructObj:
		why = c.notStruct(x, n, o, to, from)
	case SumObj:
		if _, wrapped := from.(*Option); from != Nil && !(wrapped && to != Type(n)) && !c.listsType(n, settle(from), map[*Object]bool{}) && !c.listsNumber(n, from) {
			if _, cast := c.castOf(path(bare(x))); cast && c.isStruct(from) && c.wraps(from, n) {
				return false // V converts what it holds
			}
			why = "`" + c.fmt(settle(from)) + "` is not a variant of `" + c.fmt(to) + "`"
			if c.under(from) == Voidptr {
				why += ": cast it to `&" + c.fmt(to) + "`, and follow that with `*`"
			}
		}
	case InterfaceObj:
		why = c.notIface(n, o, to, from)
	}
	if why == "" {
		return false
	}
	c.errorf(x, "cast", why)
	return true
}

// badNumber reports a function or a sum type that is converted to the number u.
func (c *checker) badNumber(x syntax.Expr, u *Basic, to, from Type) bool {
	switch from.(type) {
	case *Named, *Fn:
	default:
		return false
	}
	if u == Rune || u == Isize || u == Usize || !c.ruled() || len(c.tparams) > 0 {
		return false
	}
	if _, ok := c.under(from).(*Fn); ok {
		c.errorf(x, "cast", "a function cannot be cast to `"+c.fmt(to)+"`")
		return true
	}
	if !c.isKind(from, SumObj) {
		return false
	}
	c.errorf(x, "cast", "the sum type `"+c.fmt(from)+"` cannot be cast to `"+c.fmt(to)+"`: use `as "+c.fmt(to)+"`")
	return true
}

// badFn reports a value that is converted to a function of another type.
func (c *checker) badFn(x syntax.Expr, t *Fn, to, from Type) bool {
	if from != None && c.unsafe > 0 {
		return false
	}
	if f, ok := c.under(from).(*Fn); ok {
		if _, isLambda := bare(x).(*syntax.Lambda); !isLambda && c.serves(t, f) {
			return false
		}
		c.errorf(x, "cast", "`"+c.fmt(from)+"` cannot be cast to `"+c.fmt(t)+"` outside `unsafe`")
		return true
	}
	if from != None && c.under(from) != String {
		return false
	}
	c.errorf(x, "cast", "`"+c.fmt(from)+"` cannot be cast to the function `"+c.fmt(to)+"`")
	return true
}

// listsNumber reports whether from is another name for a type of numbers that fits in the sum type n.
func (c *checker) listsNumber(n *Named, from Type) bool {
	_, named := from.(*Named)
	u := c.under(from)
	return named && isNumber(u) && (c.sumHoldsNumber(n, u, false, map[*Object]bool{}) || c.sumHoldsNumber(n, Int, false, map[*Object]bool{}))
}

// notStruct says why x, of type from, cannot be converted to the struct n.
func (c *checker) notStruct(x syntax.Expr, n *Named, o *Object, to, from Type) string {
	f := c.under(from)
	if _, wrapped := unwrap(f); wrapped && to == Type(n) {
		return "an option or a result cannot be cast: unwrap it first, for example with `or {}`"
	} else if wrapped || c.fromInterface(x) {
		return ""
	}
	if p, ok := f.(*Pointer); ok {
		if identical(c.under(p.Elem), n) {
			if a, ok := to.(*Named); ok && a != n && c.namesShared(a) {
				return ""
			}
			return "a pointer cannot be cast to the struct `" + c.fmt(to) + "`: use `*` to get what it points to"
		}
	} else if g, ok := f.(*Named); ok {
		if g.foreign() || c.w.decl(c.pkg, g) == o && !c.otherArgs(n, g) {
			return ""
		}
	}
	why := "`" + c.fmt(settle(from)) + "` cannot be cast to the struct `" + c.fmt(to) + "`"
	if f == Voidptr {
		why += ": cast it to `&" + c.fmt(to) + "`, and follow that with `*`"
	}
	return why
}

// namesShared reports whether n is another name of a `shared` type.
func (c *checker) namesShared(n *Named) bool {
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != AliasObj {
		return false
	}
	d, ok := o.Node.(*syntax.TypeDecl)
	if !ok || len(d.Variants) != 1 {
		return false
	}
	p, ok := d.Variants[0].(*syntax.PrefixType)
	return ok && p.Op == syntax.KwShared
}

// notIface says why a value of type from cannot be converted to the interface n.
func (c *checker) notIface(n *Named, o *Object, to, from Type) string {
	f := c.under(from)
	if _, wrapped := unwrap(f); wrapped && to == Type(n) {
		return "an option or a result cannot be cast: unwrap it first, for example with `or {}`"
	} else if wrapped || f == Nil || f == None && n.Name == "IError" {
		return ""
	}
	name := "`" + c.fmt(settle(from)) + "`"
	if _, ok := f.(*Fn); ok {
		return "a function cannot be cast to the interface `" + c.fmt(to) + "`"
	}
	if g, ok := deref(f).(*Named); ok {
		if g.foreign() {
			return ""
		}
		if other := c.w.decl(c.pkg, g); other == nil || other.Unsure {
			return ""
		} else if other.Kind == InterfaceObj {
			if other != o && !c.embedsIface(other, o, map[*Object]bool{}) {
				return name + " is another interface, which does not embed `" + c.fmt(to) + "`"
			}
			return ""
		}
	}
	if f != Voidptr && c.assignable(n, from) { // which also tells what goes together
		return ""
	}
	if f == Voidptr && c.takesAll(n) {
		return ""
	}
	return name + " does not implement `" + c.fmt(to) + "`" + c.whyNot(to, from)
}

func (c *checker) embedsIface(o, in *Object, done map[*Object]bool) bool {
	if done[o] {
		return false
	}
	done[o] = true
	return slices.ContainsFunc(c.w.info(o).embeds, func(t Type) bool {
		n, ok := t.(*Named)
		if !ok {
			return true
		}
		e := c.w.decl(o.Pkg, n)
		return e == nil || e == in || c.embedsIface(e, in, done)
	})
}

// listsType reports whether the sum type n, or one that it holds, has the variant t and no other that is
// like it. It answers yes when it cannot tell.
func (c *checker) listsType(n *Named, t Type, done map[*Object]bool) bool {
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != SumObj || done[o] {
		return o == nil
	}
	done[o] = true
	if same, ok := deref(c.under(t)).(*Named); ok && c.w.decl(c.pkg, same) == o {
		return !c.otherArgs(n, same)
	}
	of := c.under(t)
	elem := elemOf(of)
	args := typeArgs(o.TypeParams(), n.Args)
	for _, v := range c.w.info(o).variants {
		if v = subst(v, args); v == nil || !known(v) || identical(v, t) || identical(v, of) || identical(v, deref(t)) {
			return true
		}
		vu := c.under(v)
		if f, ok := of.(*Fn); ok {
			if want, both := vu.(*Fn); both && c.serves(want, f) {
				return true
			}
		}
		if e := elemOf(vu); e != nil && elem != nil { // []Any for []int
			if in, ok := c.under(e).(*Named); ok && c.isKind(in, SumObj) && c.listsType(in, elem, map[*Object]bool{}) {
				return true
			}
		}
		if inner, ok := vu.(*Named); ok && c.isKind(inner, SumObj) && c.listsType(inner, t, done) {
			return true
		}
	}
	return false
}
