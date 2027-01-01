package sema

import "github.com/MARCROCK22/vlupus/internal/syntax"

// This file has what cannot be in a sum type or in an interface, for those who ask whether it is with
// `as`, `is` or `match`.

// cannotBe reports that what a value of type n holds can never be a v, which is written in at. as
// tells that it is taken out with `as`.
func (c *checker) cannotBe(at syntax.Node, n *Named, v Type, as bool) {
	if !known(v) || len(c.tparams) > 0 || !c.ruled() { // V leaves generic code for its calls
		return
	}
	o := c.w.decl(c.pkg, n)
	if o == nil {
		return
	}
	switch o.Kind {
	case SumObj:
		if !as || c.isVariant(n, v, map[*Object]bool{}) { // another one reports it
			c.notExactly(at, n, v)
		}
	case InterfaceObj:
		switch u := c.under(v).(type) {
		case *Thread: // V takes the name for a variable in a match
			return
		case *Chan:
			if as {
				return
			}
		case *Option, *Result:
			if !as {
				c.errorf(at, "variant", "`"+c.fmt(n)+"` never holds an option: ask for `"+c.fmt(elemOfWrapped(u))+"`")
			}
			return
		}
		if _, other := c.iface(deref(v)); other != nil || as && o.Name == "IError" && o.Pkg == c.w.Builtin {
			return
		}
		if why := c.failing(v, n, o); why != "" {
			c.errorf(at, "variant", "`"+c.fmt(v)+"` does not implement `"+c.fmt(n)+"`: "+why)
		}
	}
}

// notExactly reports a type v that is like a variant of the sum type n, but is not one.
func (c *checker) notExactly(at syntax.Node, n *Named, v Type) {
	if c.hasVariant(n, v) && !c.listsType(n, v, map[*Object]bool{}) {
		c.errorf(at, "variant", "`"+c.fmt(v)+"` is not a variant of `"+c.fmt(n)+"`")
	}
}

func elemOfWrapped(t Type) Type {
	in, _ := unwrap(t)
	return in
}
