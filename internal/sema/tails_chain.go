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
	nonesIf                  // nothing but `none`, and they are more than one
	anOption                 // `none` in some of them, or an option
	noValues                 // they all leave
)

// givesIn is what the branch b of an `if` gives, of which y has the values that are known. ok is false if that is not clear.
func (c *checker) givesIn(b *syntax.Block, y *tails) (e *tail, is chained, ok bool) {
	i := slices.IndexFunc(y.list, func(e tail) bool { return b.Pos() <= e.n.Pos() && e.n.End() <= b.End() })
	if i < 0 {
		return nil, noValues, !slices.Contains(y.blank, b) && !slices.Contains(y.lacking, b) && !isA[*syntax.Branch](last(b))
	}
	e = &y.list[i]
	_, nested := bare(e.x).(*syntax.If)
	switch {
	case e.x == nil || e.t == nil || e.t == Nil || e.t != None && !known(e.t) || isVoid(e.t) || c.isError(e.t):
		return nil, noValues, false
	case e.t == None && nested:
		return e, nonesIf, true
	case e.t == None:
		return e, noneOnly, true
	case isOption(c.option(e.t)):
		return e, anOption, true
	}
	return e, allValues, true
}

// oddChain reports the branch of f, whose values are y, that gives a value where the rest of them give an option together, as `b`
// and `none` in `if x { a } else if y { b } else { none }`, if V does not take that for something of type want.
func (c *checker) oddChain(f *syntax.If, y *tails, want Type) bool {
	if f.Comptime || !c.plainlyOrUnsafe() || y.several {
		return false
	}
	alone := want == nil && c.givenTo != syntax.Expr(f) || want == None || c.readAlone(f)
	if _, wrapped := unwrap(c.option(want)); !alone && (want != nil && !wrapped || !c.readWhole(f)) {
		return false
	}
	rest := noValues
	for i, b := range slices.Backward(f.Branches) {
		e, is, ok := c.givesIn(b.Body, y)
		if !ok {
			return false
		}
		if i == len(f.Branches)-1 {
			rest = is
			continue
		}
		switch {
		case (is == allValues || is == anOption) && rest == nonesIf:
			c.mistake(e.n, "mismatch", "V reads the branches after this one as an `if` of their own, which gives only `none`: begin with those, or write a `match`")
			return true
		case is == allValues && rest == anOption && alone && (want != nil || i < len(f.Branches)-2):
			c.mistake(e.n, "mismatch", "V reads the branches after this one as an `if` of their own, which gives a `?"+c.fmt(settle(e.t))+"`, and not a `"+c.fmt(settle(e.t))+"` as this one: begin with the one that gives `none`, or write a `match`")
			return true
		case is == allValues && rest == noneOnly, is == noneOnly && rest == allValues, is == anOption || rest == anOption:
			rest = anOption
		case is == noValues && rest == noneOnly, is == noneOnly || is == nonesIf:
			rest = nonesIf
		case is == allValues:
			rest = allValues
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
		slices.ContainsFunc([]syntax.Expr{c.givenTo, c.filled, c.pushed, c.valueOfMap, c.inPlace}, func(in syntax.Expr) bool { return in != nil && inUnsafe(in) == x })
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
	case c.readAlone(x), is(c.pushed), is(c.valueOfMap), isA[*syntax.Unsafe](c.handed) && is(c.handed), isA[*syntax.Unsafe](c.givenTo) && is(c.givenTo):
	case !isMatch || c.oneOf != nil && is(c.oneOf):
		return false
	case is(c.givenTo) && c.interfaceOf(inner) == nil, is(c.equated), is(c.inPlace), is(c.filled) && (isAddress(c.under(inner)) || c.under(inner) == String || c.interfaceOf(inner) != nil):
	default:
		return false
	}
	c.mistake(y.list[0].n, "mismatch", "every branch gives `none`: write `none` alone")
	return true
}

// oddCast reports the branch of x, which is cast to an option, that gives a value that has to become something else first: with
// `none` in another one all of it is an option already, and V converts none to another.
func (c *checker) oddCast(x syntax.Expr, y *tails) bool {
	if c.castFrom == nil || inUnsafe(c.castFrom) != x || !c.plainlyOrUnsafe() || !slices.ContainsFunc(y.list, func(e tail) bool { return e.t == None }) {
		return false
	}
	inner, wrapped := unwrap(c.option(c.castTo))
	if !wrapped {
		return false
	}
	for _, e := range y.list {
		if e.x == nil || e.t == None || !known(e.t) || isOption(c.option(e.t)) {
			continue
		}
		into := "V converts no option to another, and this is one already, because of the `none`: "
		switch {
		case c.isSum(inner) && identical(inner, e.t):
			c.mistake(e.n, "mismatch", into+"leave out the `"+c.fmt(c.castTo)+"(...)` around it")
			return true
		case c.isSum(inner):
			c.mistake(e.n, "mismatch", into+"write `"+c.fmt(inner)+"("+c.text(e.x)+")` here, and leave out the `"+c.fmt(c.castTo)+"(...)` around it")
			return true
		case isA[*Pointer](c.under(e.t)) && identical(deref(e.t), inner):
			how := "give the value, as in `*" + c.text(e.x) + "`"
			if u, ok := bare(e.x).(*syntax.Unary); ok && u.Op == syntax.Amp {
				how = "give the value, without the `&`"
			}
			c.mistake(e.n, "mismatch", into+how)
			return true
		}
	}
	return false
}

// firstOnly reports x, a `match` that is a value of a map whose first one is an option, if its first branch gives a value and another
// one `none`: V goes by the first branch there.
func (c *checker) firstOnly(x syntax.Expr, y *tails, want Type) bool {
	inner, wrapped := unwrap(c.option(want))
	if !wrapped || c.valueOfMap == nil || inUnsafe(c.valueOfMap) != x || !c.plainlyOrUnsafe() || len(y.list) < 2 || y.list[0].t == None || !known(y.list[0].t) ||
		isOption(c.option(y.list[0].t)) || !slices.ContainsFunc(y.list, func(e tail) bool { return e.t == None }) {
		return false
	}
	if b, ok := inner.(*Basic); ok && (b == Bool || isNumber(b) && b != Rune && b != Usize && b != Isize) {
		return false
	}
	c.mistake(y.list[0].n, "mismatch", "V takes only this, the first branch, for what the `match` gives, and wants a `"+c.fmt(want)+"`: begin with the one that gives `none`, or write an `if`")
	return true
}

// refersLater reports the branch of an `if` that gives a reference where a `none` is before it, for an option of a sum type: V takes
// the value that it points to for that only if the `none` comes later.
func (c *checker) refersLater(x syntax.Expr, y *tails, want Type) bool {
	inner, wrapped := unwrap(c.option(want))
	if !wrapped || !c.isSum(inner) || c.handed != x && c.equated != x || !c.plainlyOrUnsafe() || len(y.list) < 2 || y.list[0].t != None {
		return false
	}
	for _, e := range y.list[1:] {
		if p, ok := c.under(e.t).(*Pointer); ok && e.x != nil && c.isStruct(p.Elem) {
			c.mistake(e.n, "mismatch", "this branch must give `"+c.fmt(inner)+"`, not `"+c.fmt(e.t)+"`: give the value, with `*`")
			return true
		}
	}
	return false
}

// noConstant reports x, the value of a constant, if it is a `match` without parentheses, or an `if` that gives `none` in a branch: V
// makes no C of it.
func (c *checker) noConstant(x syntax.Expr) {
	if !c.ruled() {
		return
	}
	if u, ok := x.(*syntax.Unsafe); ok && len(u.Body.Stmts) == 1 {
		if s, ok := u.Body.Stmts[0].(*syntax.ExprStmt); ok {
			x = s.X
		}
	}
	switch y := x.(type) {
	case *syntax.Match:
		if !y.Comptime {
			c.rule(syntax.Span{P: y.P, E: y.P + int32(len("match"))}, Error, "constant", "V makes no constant of a `match` alone: put parentheses around it, as in `(match "+c.text(y.Subject)+" { ... })`")
		}
	case *syntax.If:
		if y.Comptime {
			return
		}
		for _, b := range y.Branches {
			if s, ok := last(b.Body).(*syntax.ExprStmt); ok && c.info.typeOf(s.X) == None {
				c.rule(s.X, Error, "constant", "V makes no constant of an `if` with `none` in a branch: write a function that returns it, and call that here")
				return
			}
		}
	}
}
