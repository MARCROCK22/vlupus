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
	_, fails := c.option(want).(*Result)
	if fails {
		wrapped = false
		if deeper, also := unwrap(c.option(inner)); also {
			inner, wrapped = deeper, true
		}
	}
	u := c.under(inner)
	if !known(inner) || isVoid(inner) || u == Nil || u == None || isParam(inner) {
		return false
	}
	field, isFn := c.filled == x, isA[*Fn](u)
	first := y.list[0]
	all := func(is func(x syntax.Expr) bool) bool {
		return !slices.ContainsFunc(y.list, func(e tail) bool { return e.x == nil || !is(e.x) })
	}
	switch {
	case isFn && wrapped && !fails && isMatch && c.handed != x && all(isNone):
		c.errorf(first.n, "mismatch", "V does not know here what this `none` is for: convert what each branch gives, as in `"+c.fmt(want)+"(none)`")
		return true
	case isFn && wrapped && !fails && c.pushed != x && all(isNil):
		c.mistake(first.n, "mismatch", "this branch must give `"+c.fmt(inner)+"`, and `"+c.text(first.x)+"` is none: use `none`")
		return true
	case isFn && !wrapped && isMatch && isA[*Named](inner) && c.putIn == x && all(isNil) && isA[*syntax.Lit](bare(first.x)):
		c.errorf(first.n, "mismatch", "V does not know here what this `nil` is for: write `unsafe { nil }` in each branch, and not around the `match`")
		return true
	case all(refersNowhere): // nothing says another thing
		return false
	}
	refers := slices.ContainsFunc(y.list, func(e tail) bool { return isAddress(c.under(e.t)) })
	for i, e := range y.list {
		if !refersNowhere(e.x) {
			continue
		}
		isZero := null(inUnsafe(e.x)) == "0"
		switch u := u.(type) {
		case *Pointer, *Basic:
			if isAddress(u) {
				if (!isZero || c.inC() || !refers) && !(field && wrapped && u == Voidptr && isA[*Named](inner)) {
					continue
				}
			} else if isZero {
				continue
			}
		case *Fn:
			if strict := wrapped || field && !isNil(e.x); isZero || !fails && (!strict && i == 0 || !isMatch && i > 0 && !(wrapped && isNone(first.x))) {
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
	stored := what == "assignment" || what == "element" || strings.HasPrefix(what, "field")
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
	return ok && u.Op == syntax.Amp && !isA[*syntax.FnLit](bare(u.X)) && isA[*Fn](c.under(c.typeQuietly(u.X)))
}

// noPointer reports x, of type from, that is given where a pointer without a type is expected, or another
// name or an option of one, if V does not take it for that.
func (c *checker) noPointer(x syntax.Expr, to, from Type, what string) bool {
	fails := false // V takes a pointer for the error, if its type is not that of the result
	if r, ok := c.under(to).(*Result); ok && what == "return value" {
		if c.isError(from) {
			return false
		}
		to, fails = r.Elem, true
	}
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
	if c.isReference(x) && !isA[*syntax.Unsafe](bare(x)) || isC(x) {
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
		switch bad = isNumber(f) || c.isThing(f) || f == Byteptr || f == Charptr; {
		case f == Nil, null(x) != "":
			bad = c.unsafe == 0 && !isA[*syntax.Unsafe](bare(x)) && !c.inC()
		case isA[*Fn](f):
			bad = given || what == "return value"
		case c.fnAddress(x):
			bad = fails
		}
	case u != Voidptr: // `byteptr` and `charptr`
		bad = isNumber(f) && !isZero && (!given || isLiteral(x) || c.isConversion(x) || f == Usize || f == U64 || f == U32) || fails && u == Charptr && f != Charptr && f != Voidptr && isAddress(f)
	case fails && isA[*Fn](f):
		bad = true
	case fails && !wrapped && !named:
		bad = c.isThing(f) || isNumber(f) && !isZero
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
		bad = f == Nil && !isA[*syntax.Paren](x) || isRawPointer(f)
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

// toPointer reports whether t is `&voidptr`.
func (c *checker) toPointer(t Type) bool {
	p, ok := c.under(t).(*Pointer)
	return ok && c.under(p.Elem) == Voidptr && !isVoid(p.Elem)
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
	if !ok || !isA[*Fn](c.under(opt.Elem)) || what != "argument" && what != "return value" && what != "element" || !c.plainlyOrUnsafe() || len(c.tparams) > 0 {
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

// comparesFn reports the comparison x of an lt and an rt, if it is of a function with the address of one.
func (c *checker) comparesFn(x *syntax.Binary, lt, rt Type) bool {
	if x.Op != syntax.Eq && x.Op != syntax.Ne || !c.safely() {
		return false
	}
	address, t := x.X, rt
	if !c.fnAddress(address) {
		address, t = x.Y, lt
		if !c.fnAddress(address) {
			return false
		}
	}
	if !isA[*Fn](c.under(t)) || isA[*syntax.FnLit](bare(x.X)) || isA[*syntax.FnLit](bare(x.Y)) {
		return false
	}
	c.errorf(x, "mismatch", "cannot compare `"+c.fmt(lt)+"` with `"+c.fmt(rt)+"`: give the function without the `&`")
	return true
}

// fnsIn looks at x, of type t, that is in a list where a value of type of is looked for, if one of them is a function:
// that can be nothing, but nothing cannot be a function.
func (c *checker) fnsIn(x syntax.Expr, of, t Type) bool {
	if t == Nil {
		return isA[*Fn](c.under(deref(of)))
	}
	if of != Nil && of != Voidptr || !isA[*Fn](c.under(t)) || !c.plainlyOrUnsafe() {
		return false
	}
	c.errorf(x, "mismatch", "V does not look for a `voidptr` among functions: convert this one, as in `voidptr("+c.text(x)+")`")
	return true
}

// mayBeNone reports whether x is an `if` or a `match` with a branch that gives `none`.
func (c *checker) mayBeNone(x syntax.Expr) bool {
	x = bare(x)
	if !isA[*syntax.If](x) && !isA[*syntax.Match](x) {
		return false
	}
	return slices.ContainsFunc(blocksOf(x), func(b *syntax.Block) bool {
		e := endOf(b, nil)
		return e.x != nil && isNone(e.x)
	})
}

// noneInMatch reports x, a `match` for a field of type want, if it gives `none` where V writes it for an option of
// something else, so that it does not compile. set tells that the field has a value already.
func (c *checker) noneInMatch(x syntax.Expr, want Type, set bool) bool {
	opt, ok := c.under(want).(*Option)
	if !ok || !isA[*syntax.Match](bare(x)) || !c.plainlyOrUnsafe() || len(c.tparams) > 0 || !c.mayBeNone(x) {
		return false
	}
	switch {
	case c.isSum(opt.Elem):
		if set {
			break
		}
		if !slices.ContainsFunc(blocksOf(bare(x)), func(b *syntax.Block) bool {
			e := endOf(b, nil)
			return e.x != nil && isA[*Fn](c.under(c.typeQuietly(e.x)))
		}) {
			return false
		}
	case !c.isInterface(opt.Elem) || set:
		return false
	}
	if !slices.ContainsFunc(blocksOf(bare(x)), func(b *syntax.Block) bool { // each is written as what it is for
		e := endOf(b, nil)
		return e.x != nil && !isNone(e.x) && !identical(c.typeQuietly(e.x), opt.Elem)
	}) {
		return false
	}
	for _, b := range blocksOf(bare(x)) {
		if e := endOf(b, nil); e.x != nil && isNone(e.x) {
			c.errorf(e.x, "mismatch", "V does not know here what this `none` is for: convert what each branch gives, as in `"+c.fmt(want)+"(none)`")
			return true
		}
	}
	return false
}

// choosesFor reports x, that is assigned to the field at of type want, if it is an `if` or a `match` that V does not
// take for that.
func (c *checker) choosesFor(at, x syntax.Expr, want Type) bool {
	if y := bare(x); !isA[*syntax.Selector](at) || !isA[*syntax.If](y) && !isA[*syntax.Match](y) {
		return false
	}
	if c.noneInMatch(x, want, true) {
		return true
	}
	opt, ok := c.under(want).(*Option)
	if !ok || !isA[*Named](opt.Elem) || c.under(opt.Elem) != Voidptr || !c.plainlyOrUnsafe() || len(c.tparams) > 0 {
		return false
	}
	c.errorf(x, "mismatch", "V does not take the value of `if` or `match` for a field that is `"+c.fmt(want)+"`: keep it in a variable first")
	return true
}

// noElement reports x, of type from, that goes into a list of elem, which are pointers or options of them, if V does
// not take it for one. pushed tells that `<<` puts it there, and not that it is written after another one.
func (c *checker) noElement(x syntax.Expr, elem, from Type, pushed bool) bool {
	if !known(elem) || !known(from) || from == None || isOption(from) || isParam(from) || !c.plain() || len(c.tparams) > 0 || c.isReference(x) && !isA[*syntax.Unsafe](bare(x)) || isC(x) && !refersNowhere(x) {
		return false
	}
	inner, wrapped := elem, false
	if opt, ok := c.under(elem).(*Option); ok {
		inner, wrapped = opt.Elem, true
	}
	f, bad := c.under(from), false
	number := isNumber(f) && null(inUnsafe(x)) != "0"
	switch u := c.under(inner).(type) {
	case *Fn:
		bad = pushed && wrapped && (f == Voidptr || from == Nil && !isA[*syntax.Unsafe](bare(x)))
	case *Pointer:
		switch {
		case c.under(u.Elem) == Voidptr && !isVoid(u.Elem):
			p, _ := f.(*Pointer)
			bad = pushed && !wrapped && (number || isA[*Fn](f) || f == Byteptr || f == Charptr || p != nil && c.under(p.Elem) == U8)
		case wrapped && pushed:
			bad = number && isLiteral(x)
		}
	case *Basic:
		switch {
		case u == Voidptr:
			bad = (pushed && wrapped || !pushed && isA[*Named](inner)) && (number || c.isThing(f))
		case isRawPointer(u) && !pushed && !wrapped:
			bad = number || c.fnAddress(x)
		}
	}
	if !bad {
		return false
	}
	c.errorf(x, "mismatch", "this list holds `"+c.fmt(elem)+"`, not `"+c.fmt(settle(from))+"`")
	return true
}

// refersNowhere reports whether x is a reference to nothing, in an `unsafe` block or not.
func refersNowhere(x syntax.Expr) bool { return x != nil && null(inUnsafe(x)) != "" }
