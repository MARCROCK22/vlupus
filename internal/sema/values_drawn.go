package sema

import "github.com/MARCROCK22/vlupus/internal/syntax"

// This file has what V reads wrong of a variable that is made from a field whose type is known there, as in `if x.f is T { y := x.f }`
// or `if x.f != none { y := x.f }`. The variable has a T, and in some places V goes on with the type that the field has.

// drawn is the field that a variable was made from, and the type that it is declared with.
type drawn struct {
	from  syntax.Expr
	whole Type
}

// draws keeps that o has what x gives, if it is a field that is known to be something.
func (c *checker) draws(o *Object, x syntax.Expr) {
	if !isA[*syntax.Selector](x) || !c.isCast(x) || o.several || !c.plainlyOrUnsafe() {
		return
	}
	t := c.whole(x)
	if !known(t) || !isOption(t) && !c.isSum(deref(t)) && c.interfaceOf(t) == nil {
		return
	}
	if c.drawn == nil {
		c.drawn = map[*Object]drawn{}
	}
	c.drawn[o] = drawn{x, t}
}

// drawnFrom returns the field that x, a variable, was made from, if V can go on with the type of that.
func (c *checker) drawnFrom(x syntax.Expr) (drawn, bool) {
	if len(c.drawn) == 0 || !isA[*syntax.Ident](x) {
		return drawn{}, false
	}
	d, ok := c.drawn[c.variable(x)]
	return d, ok
}

// misreadsDrawn reports x, a variable that was made from the field d.
func (c *checker) misreadsDrawn(x syntax.Expr, d drawn) {
	c.rule(x, Error, "mismatch", "V takes `"+c.text(x)+"` for the `"+c.fmt(d.whole)+"` of `"+c.text(d.from)+"` here, and the C of that does not compile: put parentheses where it is defined, as in `"+c.text(x)+" := ("+c.text(d.from)+")`")
}

// printsDrawn reports x, which is given to the function called name to print it, if it is one of those.
func (c *checker) printsDrawn(x syntax.Expr) {
	if d, ok := c.drawnFrom(x); ok {
		c.misreadsDrawn(x, d)
	}
}
