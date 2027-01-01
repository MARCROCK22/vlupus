package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of a list that gives the arguments of a call, as in `f(...list)`.

// spreadArg reports what is wrong with the argument i of the call x of f, `...list`, of type t. pos is
// the parameter that it begins with.
func (c *checker) spreadArg(x *syntax.Call, f *Fn, name string, i, pos int, t Type) {
	if !c.ruled() {
		return
	}
	a := x.Args[i]
	last := len(f.Params) - 1
	switch {
	case i+1 < len(x.Args):
		c.errorf(a, "misplaced", "`...` has to be in the last argument")
		return
	case f.Variadic && pos > last && len(c.tparams) > 0:
		return
	case f.Variadic && pos > last:
		c.errorf(c.sameLine(x, a), "count", "`...` cannot add to the values that are already given for the last parameter of `"+name+"`: put them all in one list")
		return
	case pos > last:
		c.errorf(a, "count", "`"+name+"` expects "+count(len(f.Params), "argument")+", and there is no place left for `...`")
		return
	}
	lit, written := a.X.(*syntax.ArrayLit)
	if written && !f.Variadic && !lit.Fixed && len(lit.Elems) <= last-pos {
		c.errorf(a, "count", "`"+name+"` expects "+count(len(f.Params), "argument")+", got "+count(pos+len(lit.Elems), "value"))
		return
	}
	if p, ok := f.Params[pos].Type.(*TypeParam); ok && pos < last && !f.Variadic && !slices.Contains(c.tparams, p.Name) && known(t) {
		c.errorf(a, "mismatch", "V takes the type of the whole list for `"+p.Name+"`: say what it is, as in `"+name+"["+c.fmt(settle(elemOf(c.under(t))))+"]("+c.text(a)+")`")
		return
	}
	if !known(t) {
		return
	}
	list := c.under(deref(c.under(t)))
	elem := elemOf(list)
	if elem == nil {
		if known(list) {
			c.errorf(a, "mismatch", "`...` needs a list, not `"+c.fmt(t)+"`")
		}
		return
	}
	if _, fixed := list.(*Fixed); fixed && f.Variadic && pos == last {
		c.errorf(a, "mismatch", "`...` needs a list that can grow, not one of fixed size: take a slice of it, as in `...list[..]`")
		return
	}
	for i, p := range f.Params[pos:] {
		if !known(p.Type) || f.Variadic && i > 0 && pos+i == last && c.fitsSpread(&Array{p.Type}, elem, false) {
			continue
		}
		if !c.fitsSpread(p.Type, elem, f.Variadic && pos == last) {
			c.errorf(a, "mismatch", "`"+name+"` expects `"+c.fmt(p.Type)+"` here, and the list holds `"+c.fmt(elem)+"`")
			return
		}
	}
}

// fitsSpread reports whether a list of values of type elem can give those of type want. Nothing is
// converted in the list that goes whole to the last parameter.
func (c *checker) fitsSpread(want, elem Type, whole bool) bool {
	if !known(elem) {
		return true
	}
	if isNumber(c.under(want)) && isNumber(c.under(elem)) {
		return isFloat(c.under(want)) || !isFloat(c.under(elem))
	}
	if n, ok := c.under(want).(*Named); ok && whole {
		if o := c.w.decl(c.pkg, n); o == nil || o.Kind == InterfaceObj || o.Kind == SumObj {
			return o == nil || identical(c.under(want), c.under(elem))
		}
	}
	return c.assignable(want, elem) || c.assignable(want, deref(elem)) || c.assignable(deref(want), elem)
}

// isVariadic reports whether p takes any number of values.
func isVariadic(p *syntax.Param) bool {
	t, ok := p.Type.(*syntax.PrefixType)
	return ok && t.Op == syntax.Ellipsis
}

// sameLine returns a, an argument of the call x, or what x calls if a is in another line: V reports
// the call.
func (c *checker) sameLine(x *syntax.Call, a syntax.Node) syntax.Node {
	if strings.Contains(c.unit.File.Src[x.Pos():a.Pos()], "\n") {
		return x.Fn
	}
	return a
}

// packed reports the list x, of type t, given without `...` for the last parameter of a function, of
// type of. What is itself such a parameter can go without it.
func (c *checker) packed(x *syntax.Call, a *syntax.Arg, of, t Type) {
	if o := c.variable(a.X); o != nil {
		if p, ok := o.Node.(*syntax.Param); ok && isVariadic(p) {
			return
		}
	}
	if _, list := c.under(of).(*Array); list || !known(of) || !c.ruled() || c.isInterface(of) || c.assignable(of, t) {
		return
	}
	c.errorf(c.sameLine(x, a), "mismatch", "a list goes in the place of several values with `...`, as in `..."+c.unit.File.Src[a.X.Pos():a.X.End()]+"`")
}
