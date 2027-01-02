package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V reads wrong of a variable that is made from a field whose type is known there, as in `if x.f is T { y := x.f }`
// or `if x.f != none { y := x.f }`. The variable is a T, and in some places V goes on with the type that the field has.

// drawn is the field that a variable was made from, and the type that it is declared with.
type drawn struct {
	from  syntax.Expr
	whole Type
}

// ofReference reports whether the field is a reference to a sum type.
func (d drawn) ofReference() bool { return isA[*Pointer](d.whole) }

// draws keeps that o was made from x, if that is a field that is known to be something.
func (c *checker) draws(o *Object, x syntax.Expr) {
	if !isA[*syntax.Selector](x) || !c.plainlyOrUnsafe() || !c.isCast(x) || o.several {
		return
	}
	t := c.whole(x)
	switch u := t.(type) {
	case *Option:
		if n, ok := u.Elem.(*Named); ok && c.isAlias(n) {
			return
		}
	case *Pointer:
		if !c.isSum(u.Elem) {
			return
		}
	default:
		if !known(t) || !c.isSum(t) && !c.isInterface(t) {
			return
		}
	}
	if c.drawn == nil {
		c.drawn = map[*Object]drawn{}
	}
	c.drawn[o] = drawn{x, t}
}

// drawnFrom returns the field that x was made from, if it is a variable of those.
func (c *checker) drawnFrom(x syntax.Expr) (d drawn, ok bool) {
	if len(c.drawn) > 0 && isA[*syntax.Ident](x) {
		d, ok = c.drawn[c.variable(x)]
	}
	return d, ok
}

// readsWhole reports x, a variable made from the field d, where V goes on with the type of that.
func (c *checker) readsWhole(at syntax.Node, x string, d drawn) {
	c.rule(at, Error, "mismatch", "V takes `"+x+"` for the `"+c.fmt(d.whole)+"` that `"+c.text(d.from)+"` is, which does not compile: define it with parentheses, as in `"+x+" := ("+c.text(d.from)+")`")
}

// printsDrawn reports what the call x of o, of V, prints if it is such a variable, or a text that is only one that is a text already.
func (c *checker) printsDrawn(x *syntax.Call, o *Object) bool {
	if len(c.drawn) == 0 || o == nil || o.Pkg != c.w.Builtin || len(x.Args) != 1 || !slices.Contains([]string{"print", "println", "eprint", "eprintln", "panic"}, o.Name) {
		return false
	}
	a := x.Args[0].X
	if s, ok := a.(*syntax.StringLit); ok && len(s.Parts) == 1 && c.under(c.info.typeOf(s.Parts[0])) == String && c.text(s)[1:len(c.text(s))-1] == "${"+c.text(s.Parts[0])+"}" {
		a = s.Parts[0]
	}
	d, ok := c.drawnFrom(a)
	if !ok || o.Name == "panic" && c.isIError(c.info.typeOf(a)) || isA[*Option](d.whole) && a != x.Args[0].X {
		return false
	}
	c.readsWhole(a, c.text(a), d)
	return true
}

// textOfDrawn reports p, which is in a text, if it is such a variable of an option.
func (c *checker) textOfDrawn(p syntax.Expr) {
	if d, ok := c.drawnFrom(p); ok && isA[*Option](d.whole) {
		c.readsWhole(p, c.text(p), d)
	}
}

// strOfDrawn reports `x.str()`, if x is such a variable and nobody wrote that method.
func (c *checker) strOfDrawn(x syntax.Expr, t Type) {
	d, ok := c.drawnFrom(x)
	if !ok || c.isInterface(d.whole) || c.hasOwnStr(t) {
		return
	}
	if u := c.under(t); isA[*Map](u) || c.isStruct(u) || c.isSum(u) {
		c.readsWhole(x, c.text(x), d)
	}
}

// asOfDrawn reports `x as T`, if x is such a variable.
func (c *checker) asOfDrawn(x syntax.Expr) bool {
	d, ok := c.drawnFrom(x)
	if ok = ok && c.isSum(deref(d.whole)); ok {
		c.readsWhole(x, c.text(x), d)
	}
	return ok
}

// followsDrawn reports x, which is given for something of type to, if it is such a variable and the field is a reference to one
// of those: V follows x then, as if it were a reference.
func (c *checker) followsDrawn(x syntax.Expr, to Type) bool {
	d, ok := c.drawnFrom(x)
	if !ok || !d.ofReference() {
		return false
	}
	to, _ = unwrap(c.option(to))
	if ok = identical(to, deref(d.whole)); ok {
		c.readsWhole(x, c.text(x), d)
	}
	return ok
}

// capturesDrawn reports v, which the function x captures as o, if it is such a variable: in there it has the type of the field.
func (c *checker) capturesDrawn(x *syntax.FnLit, v *syntax.Binding, o *Object) {
	d, ok := c.drawn[o]
	if !ok {
		return
	}
	is := func(e syntax.Expr) bool {
		id, ok := e.(*syntax.Ident)
		return ok && id.Name == v.Name.Name
	}
	bad := d.ofReference()
	opened := isA[*Option](d.whole)
	syntax.Walk(x.Body, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.DefineStmt:
			bad = bad || slices.ContainsFunc(n.Rhs, is)
		case *syntax.Return:
			bad = bad || !c.isInterface(d.whole) && slices.ContainsFunc(n.Results, is)
		case *syntax.StringLit: // it has a text whatever it is
			return !slices.ContainsFunc(n.Parts, is)
		case *syntax.Call:
			if !slices.ContainsFunc(n.Args, func(a *syntax.Arg) bool { return is(a.X) }) {
				break
			}
			if id, ok := n.Fn.(*syntax.Ident); ok && anyArgument[id.Name] {
				return false
			}
			bad = bad || c.isInterface(d.whole)
		case *syntax.Ident:
			bad = bad || opened && is(n)
		}
		return !bad
	})
	if bad {
		c.readsWhole(v, v.Name.Name, d)
	}
}
