package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V refuses of a pointer, an interface or a lambda next to an operator.

// lambdaBeside reports a lambda that is the operand of x: only what takes it tells what its parameters are.
func (c *checker) lambdaBeside(x *syntax.Binary) bool {
	for _, y := range []syntax.Expr{x.X, x.Y} {
		if isA[*syntax.Lambda](bare(y)) {
			c.rule(y, Error, "operand", "`"+x.Op.String()+"` cannot be applied to a lambda, which can only be an argument: write `fn (...) ... {}` for a function that is a value")
			return true
		}
	}
	return false
}

// lambdaAfter reports a lambda that is the operand of x.
func (c *checker) lambdaAfter(x *syntax.Unary) bool {
	if !isA[*syntax.Lambda](bare(x.X)) {
		return false
	}
	c.rule(x.X, Error, "operand", "`"+x.Op.String()+"` cannot be applied to a lambda, which can only be an argument: write `fn (...) ... {}` for a function that is a value")
	return true
}

// signs reports a sign or a `~` before the address x, of type t, or before none.
func (c *checker) signs(x *syntax.Unary, t Type) bool {
	if !known(t) || !c.plain() || c.isReference(x.X) && !isA[*syntax.Unsafe](bare(x.X)) {
		return false
	}
	switch {
	case t == None:
		c.rule(x, Error, "operand", "`"+x.Op.String()+"` needs a number, not `none`")
	case isAddress(c.under(t)) || t == Nil:
		msg := "`" + x.Op.String() + "` needs a number, not `" + c.fmt(t) + "`"
		if p, ok := c.under(t).(*Pointer); ok && isNumber(c.under(p.Elem)) {
			msg += ": follow it first, as in `" + x.Op.String() + "*" + c.text(x.X) + "`"
		}
		c.rule(x, Error, "operand", msg)
	default:
		return false
	}
	return true
}

// unpointed reports `*x`, where x is of type t and is no pointer.
func (c *checker) unpointed(x *syntax.Unary, t Type) {
	if !c.plain() || c.isReference(x.X) || !known(t) && !onlyShort(x.X) {
		return
	}
	if id, ok := bare(x.X).(*syntax.Ident); ok { // the variable of a loop over references
		if o, _ := c.local(Plain(id.Name)); o != nil && o.boxed {
			return
		}
	}
	if p := path(x.X); p != "" && c.casts > 0 {
		if _, cast := c.findCast(p); cast && !c.isSum(deref(c.whole(x.X))) {
			return
		}
	}
	if onlyShort(x.X) || c.natureOf(x.X, t) != unclear || isA[*Fn](c.under(t)) {
		c.rule(x, Error, "operand", "`*` needs a pointer, not `"+c.fmt(settle(t))+"`")
	}
}

// indexesFn reports x, the index of a function value, which o holds if it is not nil.
func (c *checker) indexesFn(x *syntax.Index, o *Object) {
	switch {
	case !c.plain():
		return
	case o == nil:
		if isA[*syntax.Ident](x.X) || isA[*syntax.Selector](x.X) {
			return
		}
	case o.Lang != "" || o.Unsure || o.Kind == FnObj || o.Kind == MethodObj:
		return
	}
	c.rule(syntax.Span{P: int32(x.X.End()), E: int32(x.End())}, Error, "index", "a function value cannot be indexed, and it takes no types")
}

// passesToC reports whether a function of C whose parameter is of type to takes x, of type from. V lets whole numbers, and
// the addresses of them, be any other.
func (c *checker) passesToC(x syntax.Expr, to, from Type) bool {
	a, b := c.under(to), c.under(from)
	if !known(to) || !known(from) || c.isForeign(a) || c.isForeign(b) || isA[*Fn](a) && isA[*Fn](b) {
		return true
	}
	whole := func(t Type) bool { return isCount(t) && !isFloat(t) || t == IntLit }
	switch p := a.(type) {
	case *Basic:
		switch {
		case a == Bool:
			return b == Bool || b == Int || b == IntLit
		case isFloat(a) && isNumber(b):
			return b != Rune && b != Usize && !c.mayLose(x, to, from)
		case whole(a) && (whole(b) || b == Bool):
			return true
		}
	case *Pointer:
		switch e, f := c.under(p.Elem), pointed(b); {
		case b == Nil || b == Voidptr || null(x) == "0":
			return true
		case e == Char && whole(b) && b != U8 && b != I8 || isA[*syntax.MapLit](bare(x)):
			return false
		case b == IntLit && isCount(e):
			return !isA[*syntax.Binary](bare(x)) && !isA[*syntax.Unary](bare(x))
		case isCount(e) && (whole(b) || f != nil && isCount(c.under(f)) && e != Char && c.under(f) != Char):
			return true
		}
		return c.assignableArg(to, settle(from))
	case *Fixed:
		if b == Nil || b == Voidptr {
			return true
		}
		if at, ok := b.(*Pointer); ok { // where it begins: in C, an `int` has 32 bits
			return identical(inC(c.under(p.Elem)), c.under(at.Elem)) || identical(inC(p.Elem), at.Elem)
		}
	case *Named:
		if c.nature(to) == aFlag && isNumber(b) {
			return whole(b) && b != Rune && b != Usize && b != Isize
		}
	}
	if f, ok := b.(*Pointer); ok && isA[*syntax.Unary](bare(x)) && !isA[*Option](a) && c.assignable(to, f.Elem) {
		return true
	}
	return c.assignableArg(to, from)
}

// inC returns what t is in C, where an `int` has 32 bits.
func inC(t Type) Type {
	switch t := t.(type) {
	case *Basic:
		if t == Int {
			return I32
		}
	case *Pointer:
		return &Pointer{inC(t.Elem)}
	case *Fn:
		f := *t
		f.Ret, f.Params = inC(t.Ret), slices.Clone(t.Params)
		for i := range f.Params {
			f.Params[i].Type = inC(f.Params[i].Type)
		}
		return &f
	}
	return t
}

// isForeign reports whether t, or what it points to, is of C or nobody knows what it is.
func (c *checker) isForeign(t Type) bool {
	for range 3 {
		p, ok := t.(*Pointer)
		if !ok {
			break
		}
		t = c.under(p.Elem)
	}
	if !known(t) {
		return true
	}
	n, ok := t.(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	return o == nil || o.Lang != "" || o.Unsure
}

// pointed is what the address t refers to: U8 or Char for the ones that have a name.
func pointed(t Type) Type {
	switch t {
	case Byteptr:
		return U8
	case Charptr:
		return Char
	}
	if p, ok := t.(*Pointer); ok {
		return p.Elem
	}
	return nil
}

// zeroCast reports whether x is a 0, or one that is cast to some number type.
func (c *checker) zeroCast(x syntax.Expr) bool {
	if isZeroValue(x) {
		return true
	}
	call, ok := x.(*syntax.Call)
	return ok && len(call.Args) == 1 && null(call.Args[0].X) == "0" && isA[*typeValue](c.info.typeOf(call.Fn))
}

// addresses reports the comparison x if one side is a pointer, of which V only compares some with the other side.
func (c *checker) addresses(x *syntax.Binary, lt, rt Type) {
	if l, ok := lt.(*Option); ok && known(l) && c.plain() {
		if r, ok := rt.(*Option); ok && known(r) && !c.mayHold(l.Elem, r.Elem) && !c.mayHold(r.Elem, l.Elem) {
			c.reject(x, "mismatch", "cannot compare `"+c.fmt(lt)+"` with `"+c.fmt(rt)+"`")
		}
		return
	}
	if !known(lt) || !known(rt) || lt == Nil || rt == Nil || lt == None || rt == None || c.unsafe > 0 || !c.plain() || isOption(lt) || isOption(rt) {
		return
	}
	l, r := c.under(lt), c.under(rt)
	left, right := isAddress(l), isAddress(r)
	if _, m := deref(l).(*Map); m && left != right {
		if _, m := deref(r).(*Map); m {
			c.reject(x, "mismatch", "cannot compare `"+c.fmt(settle(lt))+"` with `"+c.fmt(settle(rt))+"`")
			return
		}
	}
	if !left && !right && (c.nature(lt) != anInterface || c.nature(rt) != anInterface) {
		return
	}
	for _, y := range []syntax.Expr{x.X, x.Y} {
		if o := c.variable(y); o != nil && o.Refers() {
			return
		}
	}
	if c.overloads(lt, x.Op) || c.overloads(rt, x.Op) {
		return
	}
	equal := x.Op == syntax.Eq || x.Op == syntax.Ne
	good := false
	switch {
	case left && right:
		p, q := c.under(pointed(l)), c.under(pointed(r))
		good = l == Voidptr || r == Voidptr || (p == U8 || p == Char) && (q == U8 || q == Char) || identical(p, q) || c.isInterface(p) || c.isInterface(q)
	case !left && !right:
		good = identical(l, r) || c.assignable(lt, rt) || c.assignable(rt, lt)
	default:
		address, value, t := l, r, rt
		if right {
			address, value, t = r, l, lt
		}
		to := pointed(address)
		switch {
		case isWhole(value):
			good = !equal || isC(x.X) || isC(x.Y) || c.zeroCast(x.X) || c.zeroCast(x.Y)
		case equal && address == Voidptr:
			good = isA[*Fn](value)
		case equal:
			good = identical(c.under(to), value) || c.isInterface(t) && c.assignable(t, address) || c.isInterface(to)
		case address == Voidptr:
			n := c.nature(t)
			good = n == aBool && left || n == anEnum || n == aFlag || n == aChan
		}
	}
	if !good {
		c.reject(x, "mismatch", "cannot compare `"+c.fmt(settle(lt))+"` with `"+c.fmt(settle(rt))+"`")
	}
}

// optionShifted reports an option that x moves the bits of, or by.
func (c *checker) optionShifted(x *syntax.Binary, lt, rt Type) bool {
	if isOption(lt) && known(lt) && c.plain() {
		c.mustUnwrap(x.X, lt)
		return true
	}
	if isOption(rt) && known(rt) && c.plain() {
		c.mustUnwrap(x.Y, rt)
		return true
	}
	return false
}

// mayHold is assignable, but for an address, which only takes others.
func (c *checker) mayHold(to, from Type) bool {
	u, v := c.under(to), c.under(from)
	switch {
	case u == Voidptr:
		return isAddress(v) || isA[*Fn](v) || from == Nil
	case isAddress(u):
		return from == Nil || isAddress(v) && c.assignable(to, from)
	}
	return c.assignable(to, from)
}

// changesAddress reports `l op= r` if l, of type lt, or r, of type rt, is a pointer, an option or nothing: only a
// pointer that moves can be there.
func (c *checker) changesAddress(s *syntax.AssignStmt, l, r syntax.Expr, lt, rt Type) {
	if !known(lt) || !known(rt) || !c.plain() {
		return
	}
	for _, y := range []syntax.Expr{l, r} {
		if o := c.variable(y); o != nil && o.Refers() || isC(y) {
			return
		}
	}
	odd := func(t Type) bool { return t == Nil || t == None || isAddress(c.under(t)) || isOption(t) }
	op := s.Op - syntax.PlusAssign + syntax.Plus
	if !odd(lt) && !odd(rt) || c.overloads(lt, op) || isAddress(c.under(lt)) && isWhole(c.under(rt)) {
		return
	}
	if isOption(lt) {
		c.mustUnwrap(l, lt)
		return
	}
	if isOption(rt) {
		c.mustUnwrap(r, rt)
		return
	}
	c.cannotApply(s, s.Op, lt, rt)
}

// startsFar reports x, of type from, which each element of a list begins with, if it is a pointer to what
// the elements are: V does not follow it here.
func (c *checker) startsFar(x syntax.Expr, elem, from Type) bool {
	if !known(elem) || !known(from) || !c.plain() || isPointer(c.under(elem)) || c.isInterface(elem) {
		return false
	}
	if o := c.variable(x); o != nil && (o.lent || o.ref) {
		from = &Pointer{deref(from)}
	}
	p, ok := from.(*Pointer)
	if !ok || !known(p.Elem) || !c.assignable(elem, p.Elem) {
		return false
	}
	c.errorf(x, "mismatch", "initial value: expected `"+c.fmt(elem)+"`, not `"+c.fmt(from)+"`: follow it with `*`")
	return true
}

// holdsOne reports `a is T`, where a is of type t and T is asked, if a is of only one type. V goes back to the type
// that a was declared with where it knows already which one of them it is.
func (c *checker) holdsOne(x *syntax.Binary, t, asked Type) {
	if onlyShort(x.X) && c.plain() {
		c.rule(x, Error, "variant", "`is` asks what a sum type or an interface holds, and `"+c.text(x.X)+"` is a value of an enum")
		return
	}
	if !c.plain() || !known(t) || isOption(c.option(t)) || isForeign(c.under(deref(t))) {
		return
	}
	if !c.holdsOthers(t) && c.isCast(x.X) {
		if t = c.whole(x.X); !known(t) {
			return
		}
		if n, ok := c.base(t).(*Named); ok && asked != nil && c.holdsOthers(t) {
			c.checkVariant(x.Y, n, asked)
			c.cannotBe(x.Y, n, asked, false)
			return
		}
	}
	if !c.holdsOthers(t) {
		c.rule(x, Error, "variant", "`is` asks what a sum type or an interface holds, and `"+c.fmt(settle(t))+"` is neither")
	}
}
