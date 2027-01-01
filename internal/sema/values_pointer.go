package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V does not take for a pointer without a type, such as `voidptr`, and for the
// other names and the options of one, which do not have the same rules.

// nullBranch reports the value of a branch of y that is nothing, if that is no value of type want. V takes it for
// more types when it is not in a branch.
func (c *checker) nullBranch(x syntax.Expr, y *tails, want Type, isMatch bool) bool {
	if !c.plainlyOrUnsafe() || len(c.tparams) > 0 || len(y.list) < 2 {
		return false
	}
	inner, wrapped := unwrap(c.option(want))
	if _, fails := c.option(want).(*Result); fails {
		wrapped = false
		if deeper, also := unwrap(c.option(inner)); also {
			inner, wrapped = deeper, true
		}
	}
	u := c.under(inner)
	if !known(inner) || isVoid(inner) || u == Nil || u == None || isParam(inner) {
		return false
	}
	if !slices.ContainsFunc(y.list, func(e tail) bool { return !c.isNull(e) }) { // nothing says another thing
		return false
	}
	field := c.filled == x
	for i, e := range y.list {
		if e.x == nil || !c.isNull(e) {
			continue
		}
		isZero := null(inUnsafe(e.x)) == "0"
		switch u := u.(type) {
		case *Pointer, *Basic:
			if isAddress(u) {
				if (!isZero || c.inC()) && !(field && wrapped && u == Voidptr && isA[*Named](inner)) {
					continue
				}
			} else if isZero {
				continue
			}
		case *Fn:
			if strict := wrapped || field && !isNil(e.x); isZero || !strict && i == 0 || !isMatch && i > 0 {
				continue
			}
		case *Named:
			if isZero || u.foreign() {
				continue
			}
			if c.isSum(u) && c.hasReference(u) {
				continue
			}
		case *Array, *Fixed, *Map, *Chan:
			if isZero {
				continue
			}
		default:
			continue
		}
		how := ""
		if wrapped {
			how = ": use `none`"
		} else if isZero {
			how = ": the reference to nothing is `unsafe { nil }`"
		}
		c.mistake(e.n, "mismatch", "this branch must give `"+c.fmt(inner)+"`, and `"+c.text(e.x)+"` is none"+how)
		return true
	}
	return false
}

// isNull reports whether what a branch ends with is nothing: `nil`, `voidptr(0)` or 0.
func (c *checker) isNull(e tail) bool { return e.x != nil && null(inUnsafe(e.x)) != "" }

// hasReference reports whether a variant of the sum type n is a reference.
func (c *checker) hasReference(n *Named) bool {
	o := c.w.decl(c.pkg, n)
	if o == nil {
		return true
	}
	for _, v := range c.w.info(o).variants {
		if u := c.under(v); !known(v) || isAddress(u) || c.isSum(v) {
			return true
		}
	}
	return false
}

// lambdaFor reports x if it is a lambda that is given for something of type to, which can hold functions and
// other things: V does not find out what it takes, unless a function wants it or returns it for a sum type.
func (c *checker) lambdaFor(x syntax.Expr, to Type, what string) bool {
	l, ok := bare(unwrapUnsafe(x)).(*syntax.Lambda)
	if !ok || !c.plainlyOrUnsafe() || len(c.tparams) > 0 {
		return false
	}
	inner, _ := unwrap(c.option(to))
	if !known(inner) {
		return false
	}
	stored := what == "assignment" || strings.HasPrefix(what, "field")
	switch {
	case c.under(inner) == Voidptr:
		if !stored && what != "argument" {
			return false
		}
	case c.isSum(inner):
		if !stored && (len(l.Params) > 0 || what != "argument" && what != "return value") {
			return false
		}
	default:
		return false
	}
	c.rule(l, Error, "misplaced", "V does not know what a function written like this takes where a `"+c.fmt(to)+"` is expected: write it as in `fn (a int) int { ... }`")
	return true
}

// fnAddress reports whether x is the address of a function that has a name.
func (c *checker) fnAddress(x syntax.Expr) bool {
	u, ok := bare(unwrapUnsafe(x)).(*syntax.Unary)
	return ok && u.Op == syntax.Amp && isA[*Fn](c.under(c.typeQuietly(u.X)))
}

// noPointer reports x, of type from, that is given where a pointer without a type is expected, or another
// name or an option of one, if V does not take it for that.
func (c *checker) noPointer(x syntax.Expr, to, from Type, what string) bool {
	opt, wrapped := c.under(to).(*Option)
	inner := to
	if wrapped {
		inner = opt.Elem
	}
	u := c.under(inner)
	p, isPtr := u.(*Pointer)
	deep := isPtr && c.under(p.Elem) == Voidptr && !isVoid(p.Elem)
	if !isRawPointer(u) && !deep || !c.plain() || len(c.tparams) > 0 || from == nil || from == None || !known(from) || isOption(from) || isParam(from) {
		return false
	}
	field, given := strings.HasPrefix(what, "field `"), what == "argument"
	byDefault := what == "field default"
	if !field && !given && !byDefault && what != "return value" && what != "assignment" {
		return false
	}
	if c.isReference(x) || isC(x) {
		return false
	}
	f := c.under(from)
	isZero := null(inUnsafe(x)) == "0"
	named := isA[*Named](inner)
	bad := false
	switch {
	case deep:
		if wrapped {
			return false
		}
		bad = f == Nil && !isA[*syntax.Unsafe](bare(x)) && !c.inC() || f != Nil && (isNumber(f) || c.isThing(f)) || isA[*Fn](f) && (given || what == "return value")
	case u != Voidptr: // `byteptr` and `charptr`
		bad = isNumber(f) && !isZero && (!given || isLiteral(x) || c.isConversion(x))
	case !named && !wrapped: // what noAddress does not look at
		bad = byDefault && isA[*Fn](f) && c.isNamedFn(x)
	case c.isThing(f):
		bad = !given || wrapped || !isPlace(x)
	case isNumber(f) && isZero:
		bad = named && (wrapped || field)
	case isNumber(f):
		bad = !given || wrapped || !isPlace(x)
	case isA[*Fn](f):
		bad = byDefault && !wrapped && c.isNamedFn(x)
	case named && wrapped && field && !isA[*Named](from):
		bad = f == Nil || f == Voidptr
	case named && wrapped && given:
		a, ok := bare(x).(*syntax.Unary)
		bad = ok && a.Op == syntax.Amp
	}
	if !bad {
		return false
	}
	how := ""
	if named && wrapped && (f == Nil || isZero) {
		how = ": use `none`"
	} else if isA[*Fn](f) {
		how = ": convert it, as in `voidptr(" + c.text(x) + ")`"
	} else if named && wrapped {
		how = ": convert it, as in `" + c.fmt(inner) + "(...)`"
	}
	c.errorf(x, "mismatch", what+": expected `"+c.fmt(to)+"`, not `"+c.fmt(settle(from))+"`"+how)
	return true
}

// isConversion reports whether x is a value that is converted, as in u64(1).
func (c *checker) isConversion(x syntax.Expr) bool {
	call, ok := bare(x).(*syntax.Call)
	return ok && c.mayConvert(call)
}

// isNamedFn reports whether x is the name of a function.
func (c *checker) isNamedFn(x syntax.Expr) bool {
	switch x := bare(x).(type) {
	case *syntax.Ident:
		o, _ := c.local(Plain(x.Name))
		return o == nil
	case *syntax.Selector:
		return c.isType(x.X)
	}
	return false
}

// isThing reports whether t, which has no other name, is of values that are no number and no pointer.
func (c *checker) isThing(t Type) bool {
	switch t := t.(type) {
	case *Basic:
		return t == String || t == Bool
	case *Array, *Fixed, *Map:
		return true
	case *Named:
		return !t.foreign() && c.w.decl(c.pkg, t) != nil
	}
	return false
}

// fnFromAddress reports x, of type from, that is given for an option of a function or returned for one, if it is
// an address: V only takes `unsafe { nil }`, and a function that is converted to `voidptr`.
func (c *checker) fnFromAddress(x syntax.Expr, to, from Type, what string) bool {
	opt, ok := c.under(to).(*Option)
	if !ok || !isA[*Fn](c.under(opt.Elem)) || what != "argument" && what != "return value" || !c.plainlyOrUnsafe() || len(c.tparams) > 0 {
		return false
	}
	switch v := bare(x).(type) {
	case *syntax.If, *syntax.Match:
		return false
	case *syntax.Call:
		if len(v.Args) == 1 && c.isConversion(v) && null(v) == "" && isA[*Fn](c.under(c.typeQuietly(v.Args[0].X))) {
			return false
		}
	}
	switch {
	case from == Nil:
		if isNil(x) && isA[*syntax.Unsafe](bare(x)) {
			return false
		}
	case c.under(from) != Voidptr:
		return false
	}
	how := ""
	if from == Nil || null(inUnsafe(x)) != "" {
		how = ": use `none`"
	}
	c.errorf(x, "mismatch", what+": expected `"+c.fmt(to)+"`, not `"+c.fmt(from)+"`"+how)
	return true
}

// namedTwice reports whether from is another name of another name of a number with decimals, which V does not
// take for an argument of type to, that is one.
func (c *checker) namedTwice(to, from Type) bool {
	if !isFloat(to) || !isFloat(c.under(from)) || !c.plain() {
		return false
	}
	o := c.aliasOf(from)
	if o == nil {
		return false
	}
	in := c.w.info(o).variants
	return len(in) == 1 && c.aliasOf(in[0]) != nil
}
