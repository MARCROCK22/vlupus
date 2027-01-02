package sema

import "github.com/MARCROCK22/vlupus/internal/syntax"

// This file has what V asks of what is before an `or {}`, a `?` or a `!`, and of what is compared
// with `none`: that it can fail, or be missing.

// unwrapped marks the casts of the variables that cond, the condition of an `if`, tests against `none`,
// where it is what truth says. V knows more of them, but lets those have an `or {}`.
func unwrapped(casts []cast, cond syntax.Expr, truth bool) []cast {
	for i := range casts {
		if k := &casts[i]; k.opened && testsNone(cond, k.path, truth) {
			k.plain = true
		}
	}
	return casts
}

func testsNone(cond syntax.Expr, name string, truth bool) bool {
	if !truth {
		cond = bare(cond)
	}
	b, ok := cond.(*syntax.Binary)
	if !ok {
		return false
	}
	if truth && b.Op == syntax.AndAnd {
		return testsNone(b.X, name, true) || testsNone(b.Y, name, true)
	}
	id, ok := b.X.(*syntax.Ident)
	return ok && id.Name == name && isNone(b.Y) && b.Op == map[bool]syntax.Kind{true: syntax.Ne, false: syntax.Eq}[truth]
}

// neverFails reports the `or {}` or the `?` at a place, after x, which has type t and cannot fail.
// It is not for calls.
func (c *checker) neverFails(x syntax.Expr, t Type, at syntax.Node, op string) {
	if c.info != nil && len(c.tparams) == 0 && (isNone(bare(x)) || onlyShort(x)) {
		c.rule(at, Error, "or", "this `"+op+"` is never used: `"+c.text(x)+"` cannot fail")
		return
	}
	if c.info == nil || !known(t) || t == Void || t == None || len(c.tparams) > 0 || c.mayFail(x, t) {
		return
	}
	why := "`" + c.fmt(settle(t)) + "` is neither an option nor a result"
	switch y := x.(type) {
	case *syntax.Ident:
		if k, ok := c.findCast(path(y)); ok && k.opened {
			if p, ok := c.sure.(*syntax.Postfix); !k.plain || ok && p.X == x { // V takes `o? += 1`
				return
			}
			why = "an `if` tells before that `" + y.Name + "` is not `none`, so it is a `" + c.fmt(settle(t)) + "`"
		}
	case *syntax.Selector:
	default:
		if op == "?" {
			return // V goes on without it
		}
		switch y := bare(x).(type) {
		case *syntax.OrExpr:
			why = "what is before it has one already"
		case *syntax.Index:
			if _, apart := x.(*syntax.Paren); apart && c.ofMap(y) {
				why = "V does not look for a key through the parentheses, so leave them out"
			}
		}
	}
	c.rule(at, Error, "or", "this `"+op+"` is never used: "+why)
}

// mayFail reports whether V takes x, of type t, for something that can fail.
func (c *checker) mayFail(x syntax.Expr, t Type) bool {
	if _, wrapped := unwrap(c.option(t)); wrapped {
		return true
	}
	switch x := x.(type) {
	case *syntax.Paren: // V does not look through it
		switch y := bare(x).(type) {
		case *syntax.Call, *syntax.OrExpr:
			return false
		case *syntax.Index:
			if c.ofMap(y) {
				return false
			}
		}
		return c.mayFail(x.X, c.info.typeOf(x.X))
	case *syntax.OrExpr: // V takes `<-ch or { 1 } or { 2 }`
		u, ok := x.X.(*syntax.Unary)
		return ok && u.Op == syntax.Arrow
	case *syntax.Binary:
		return c.mayFail(x.X, c.info.typeOf(x.X)) || c.mayFail(x.Y, c.info.typeOf(x.Y))
	case *syntax.Unary:
		return x.Op == syntax.Arrow || x.Op == syntax.Amp && c.mayFail(x.X, c.info.typeOf(x.X))
	case *syntax.Ident:
		if k, ok := c.findCast(path(x)); ok && !k.opened {
			_, wrapped := unwrap(c.option(c.whole(x)))
			return wrapped
		}
		return false
	case *syntax.Selector:
		_, wrapped := unwrap(c.option(c.whole(x)))
		return wrapped
	case *syntax.Index:
		of := c.under(c.info.typeOf(x.X))
		if p, ok := of.(*Pointer); ok {
			if b, ok := c.under(p.Elem).(*Basic); ok && b != String {
				return false // what a pointer is moved to is not looked up
			}
		}
		if isRawPointer(of) {
			return false
		}
		switch c.base(of).(type) {
		case *Array, *Fixed, *Map, *Basic, nil:
			return true
		}
		return false
	case *syntax.Call:
		return !c.isTypeExpr(x.Fn)
	case *syntax.Lit, *syntax.StringLit, *syntax.ArrayLit, *syntax.MapLit, *syntax.StructLit, *syntax.AsExpr, *syntax.If, *syntax.Unsafe:
		return false
	}
	return true
}

// ofMap reports whether x looks a key up in a map.
func (c *checker) ofMap(x *syntax.Index) bool {
	_, ok := c.base(c.under(c.info.typeOf(x.X))).(*Map)
	return ok
}

// neverNone reports whether a value of type t can be compared with `none` by no means.
func (c *checker) neverNone(t Type) bool {
	if !known(t) || !c.ruled() || len(c.tparams) > 0 {
		return false
	}
	switch u := c.under(t).(type) {
	case *Basic:
		return isNumber(u) || u == String || u == Bool
	case *Array, *Fixed, *Map:
		return true
	case *Pointer:
		return c.isStruct(u.Elem)
	}
	return c.isStruct(t)
}
