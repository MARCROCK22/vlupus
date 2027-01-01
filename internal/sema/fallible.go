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
	if c.info == nil || !known(t) || t == Void || t == None || len(c.tparams) > 0 || c.mayFail(x, t) {
		return
	}
	why := "`" + c.fmt(settle(t)) + "` is neither an option nor a result"
	switch y := x.(type) {
	case *syntax.Ident:
		if k, ok := c.findCast(path(y)); ok && k.opened {
			if !k.plain {
				return
			}
			why = "an `if` tells before that `" + y.Name + "` is not `none`, so it is a `" + c.fmt(settle(t)) + "`"
		}
	case *syntax.Selector:
	default:
		if op == "?" {
			return // V goes on without it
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
	case *syntax.Paren:
		return c.mayFail(x.X, c.info.typeOf(x.X))
	case *syntax.Binary:
		return c.mayFail(x.X, c.info.typeOf(x.X)) || c.mayFail(x.Y, c.info.typeOf(x.Y))
	case *syntax.Unary:
		return x.Op == syntax.Arrow || x.Op == syntax.Amp && c.mayFail(x.X, c.info.typeOf(x.X))
	case *syntax.Ident:
		k, ok := c.findCast(path(x))
		return ok && !k.opened
	case *syntax.Selector:
		_, wrapped := unwrap(c.option(c.whole(x)))
		return wrapped
	case *syntax.Index:
		switch c.base(c.info.typeOf(x.X)).(type) {
		case *Array, *Fixed, *Map, *Basic, nil:
			return true
		}
		return false
	case *syntax.Lit, *syntax.StringLit, *syntax.ArrayLit, *syntax.MapLit, *syntax.StructLit, *syntax.AsExpr, *syntax.If:
		return false
	}
	return true
}

// neverNone reports the comparison x of an lt and an rt, one of which is `none`, if the other one
// cannot be.
func (c *checker) neverNone(x *syntax.Binary, lt, rt Type) {
	if x.Op != syntax.Eq && x.Op != syntax.Ne || len(c.tparams) > 0 {
		return
	}
	of, t := x.X, lt
	if lt == None {
		of, t = x.Y, rt
	}
	if t == None {
		c.rule(x, Error, "operand", "`none` cannot be compared with itself")
		return
	}
	if _, wrapped := unwrap(c.option(t)); wrapped || !known(t) || t == Void {
		return
	}
	if p, ok := c.under(t).(*Pointer); ok && isOption(c.under(p.Elem)) {
		return
	}
	switch y := bare(of).(type) {
	case *syntax.Selector, *syntax.Index:
		return
	case *syntax.Ident:
		if c.wasOption(y) {
			return
		}
	}
	c.rule(x, Error, "mismatch", "`"+c.fmt(settle(t))+"` is not an option: it is never `none`")
}
