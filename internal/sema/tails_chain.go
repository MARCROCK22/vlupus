package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V makes of the branches of an `if` that come after the first one: it reads them as another `if`, in the `else`
// of that one. It gives an option as soon as one of them is `none`, and then V only takes a value before it in some places.

// chained is what the last branches of an `if` give together.
type chained byte

const (
	allValues chained = iota // a value in each of them
	noneOnly                 // `none`, which is all that the last one gives
	nonesIf                  // `none` in each of them, and they are more than one
	anOption                 // `none` in some of them
)

// oddChain reports the branch of f, whose values are y, that gives a value where the rest of them give an option together, as `b`
// and `none` in `if x { a } else if y { b } else { none }`, if V does not take that for something of type want.
func (c *checker) oddChain(f *syntax.If, y *tails, want Type) bool {
	if f.Comptime || !c.plainlyOrUnsafe() || len(y.list) != len(f.Branches) || y.several {
		return false
	}
	alone := want == nil || c.readAlone(f)
	if _, wrapped := unwrap(c.option(want)); !alone && (!wrapped || !c.readWhole(f)) {
		return false
	}
	rest := allValues
	for i, e := range slices.Backward(y.list) {
		is := allValues
		switch _, nested := bare(e.x).(*syntax.If); {
		case e.x == nil || e.t == nil || e.t == Nil || e.t != None && !known(e.t) || isVoid(e.t) || c.isError(e.t):
			return false
		case e.t == None && nested:
			is = nonesIf
		case e.t == None:
			is = noneOnly
		case isOption(c.option(e.t)) && nested && c.mayBeNone(e.x):
			is = anOption
		case isOption(c.option(e.t)):
			return false
		}
		if i == len(y.list)-1 {
			rest = is
			continue
		}
		switch {
		case is == allValues && rest == nonesIf:
			c.mistake(e.n, "mismatch", "V reads the branches after this one as an `if` of their own, which gives only `none`: begin with those, or write a `match`")
			return true
		case is == allValues && rest == anOption && alone:
			c.mistake(e.n, "mismatch", "V reads the branches after this one as an `if` of their own, which gives a `?"+c.fmt(settle(e.t))+"`, and not a `"+c.fmt(settle(e.t))+"` as this one: begin with the one that gives `none`, or write a `match`")
			return true
		case is == allValues && rest == noneOnly, is != allValues && rest == allValues, is == anOption || rest == anOption:
			rest = anOption
		case is != allValues:
			rest = nonesIf
		}
	}
	return false
}

// readAlone reports whether V reads x before it looks at what is wanted there.
func (c *checker) readAlone(x syntax.Expr) bool {
	return slices.ContainsFunc([]syntax.Expr{c.element, c.fellow, c.castFrom, c.sent}, func(in syntax.Expr) bool { return in != nil && inUnsafe(in) == x })
}

// readWhole reports whether V asks that all of x is of the type that is wanted there, and not each branch of it.
func (c *checker) readWhole(x syntax.Expr) bool {
	return c.handed != nil && c.handed != x && inUnsafe(c.handed) == x ||
		slices.ContainsFunc([]syntax.Expr{c.givenTo, c.filled, c.pushed, c.valueOfMap, c.inList}, func(in syntax.Expr) bool { return in != nil && inUnsafe(in) == x })
}

// onlyNones reports x, whose branches all give `none`, where V does not take that for something of type want.
func (c *checker) onlyNones(x syntax.Expr, y *tails, want Type, isMatch bool) bool {
	if want == nil || !c.plainlyOrUnsafe() || len(y.list) < 2 || slices.ContainsFunc(y.list, func(e tail) bool { return e.t != None }) {
		return false
	}
	inner, wrapped := unwrap(c.option(want))
	is := func(in syntax.Expr) bool { return in != nil && inUnsafe(in) == x }
	switch {
	case !wrapped:
		return false
	case c.readAlone(x), is(c.pushed), is(c.valueOfMap), c.handed != x && is(c.handed):
	case !isMatch || c.oneOf != nil && is(c.oneOf) || c.interfaceOf(inner) != nil:
		return false
	case is(c.givenTo), is(c.filled), is(c.equated):
	default:
		return false
	}
	c.mistake(y.list[0].n, "mismatch", "every branch gives `none`: write `none` alone")
	return true
}

// oddCast reports the branch of x, which is cast to the option want, that gives a value that has to become something else first: with
// `none` in another one all of it is an option already, and V converts none to another.
func (c *checker) oddCast(x syntax.Expr, y *tails, want Type) bool {
	inner, wrapped := unwrap(c.option(want))
	if !wrapped || c.castFrom == nil || inUnsafe(c.castFrom) != x || !c.plainlyOrUnsafe() || !slices.ContainsFunc(y.list, func(e tail) bool { return e.t == None }) {
		return false
	}
	for _, e := range y.list {
		if e.x == nil || e.t == None || !known(e.t) || isOption(c.option(e.t)) {
			continue
		}
		switch {
		case c.isSum(inner) && c.isStruct(e.t):
			c.mistake(e.n, "mismatch", "V does not convert what an `if` or a `match` with `none` gives: convert this, as in `"+c.fmt(inner)+"("+c.text(e.x)+")`")
			return true
		case isA[*Pointer](c.under(e.t)) && identical(deref(e.t), inner):
			c.mistake(e.n, "mismatch", "V does not convert what an `if` or a `match` with `none` gives: give the value, as in `*"+c.text(e.x)+"`")
			return true
		}
	}
	return false
}
