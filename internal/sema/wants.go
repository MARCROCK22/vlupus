package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of a value for the place where it is: a `bool` in a condition, an
// integer in an index or in a range, something with elements in a loop.

// certainly returns what t is without its aliases, nor the reference that it may be. It is nil if
// that is not certain, or where V does not look at it: in generic code and in what c2v writes.
func (c *checker) certainly(t Type) Type {
	if t == nil || len(c.tparams) > 0 || c.given != nil || c.silent() || c.unit.File.Translated {
		return nil
	}
	u := c.under(t)
	if p, ok := u.(*Pointer); ok {
		u = c.under(p.Elem)
	}
	switch v := u.(type) {
	case *Basic:
		if v == Void || v == None {
			return nil
		}
	case *Named:
		if v.foreign() || c.w.decl(c.pkg, v) == nil {
			return nil
		}
	case *Array, *Fixed, *Map, *Chan, *Fn, *Thread:
	default:
		return nil
	}
	return u
}

// notBool reports whether x, of type t, is certainly something else than a `bool`, as a
// reference to one: what `for mut x in list` gives is one too.
func (c *checker) notBool(x syntax.Expr, t Type) bool {
	if id, ok := bare(x).(*syntax.Ident); ok && c.under(t) == Bool && c.certainly(t) != nil {
		o, _ := c.local(Plain(id.Name))
		return o != nil && o.inner
	}
	if b, ok := c.under(t).(*Basic); ok {
		return b != Bool && b != Void
	}
	return c.certainly(t) != nil
}

// isMany reports whether a value of type t is surely made of several, whatever its type parameters are. Any other can be the
// condition of an `if` in generic code, where V does not look at it and C takes whatever is not 0.
func (c *checker) isMany(t Type) bool {
	switch u := c.under(t).(type) {
	case *Array, *Map:
		return true
	case *Named:
		o := c.w.decl(c.pkg, u)
		return o != nil && !o.Unsure && o.Lang == "" && (o.Kind == StructObj || o.Kind == SumObj || o.Kind == InterfaceObj)
	}
	return false
}

// isReferenceType reports whether t is a pointer, of any kind.
func (c *checker) isReferenceType(t Type) bool {
	switch u := c.under(t).(type) {
	case *Pointer:
		return true
	case *Basic:
		return u == Voidptr || u == Byteptr || u == Charptr || u == Nil
	}
	return false
}

// notInteger reports whether t is certainly something else than an integer, or a rune.
func (c *checker) notInteger(t Type) bool {
	u := c.certainly(t)
	return u != nil && (!isNumber(u) || isFloat(u))
}

// notIndex is notInteger for what is between brackets, where a value of an enum can be too.
func (c *checker) notIndex(t Type) bool {
	if !c.notInteger(t) {
		return false
	}
	n, ok := c.certainly(t).(*Named)
	return !ok || c.w.decl(c.pkg, n).Kind != EnumObj
}

// takesRange tells that x, which is about to be read, is where V takes a range.
func (c *checker) takesRange(x syntax.Expr) {
	if r, ok := bare(x).(*syntax.Range); ok {
		c.ranging = r
	}
}

// integers reports the ends of a range, of types lo and hi, that are not integers.
func (c *checker) integers(x *syntax.Range, lo, hi Type) {
	for _, e := range [...]struct {
		x syntax.Expr
		t Type
	}{{x.Lo, lo}, {x.Hi, hi}} {
		if e.x != nil && (c.notInteger(e.t) || e.t != nil && isAddress(c.under(e.t)) && c.plain() && !c.isReference(e.x)) {
			c.errorf(e.x, "range", "a range goes from an integer to another, and this is `"+c.fmt(settle(e.t))+"`")
			return
		}
	}
}

// notIterable reports x, of type t, which has no elements to go through.
func (c *checker) notIterable(x syntax.Expr, t Type) {
	n, ok := c.certainly(t).(*Named)
	if ok && c.w.decl(c.pkg, n).Kind == SumObj && slices.ContainsFunc(c.w.info(c.w.decl(c.pkg, n)).variants, func(v Type) bool {
		switch u := c.under(v).(type) {
		case *Array, *Fixed, *Map:
			return true
		default:
			return u == String
		}
	}) {
		if c.choices(x) == nil {
			c.errorf(x, "for", "`"+c.fmt(t)+"` has no elements to iterate over: ask first which of its types it is")
		}
		return // it can be one of its lists, in the branch of a `match` for several of them
	}
	if ok || c.certainly(t) != nil {
		c.errorf(x, "for", "`"+c.fmt(t)+"` has no elements, and no method `next`, to iterate over")
	}
}
