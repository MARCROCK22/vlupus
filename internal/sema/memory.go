package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of references: what only an `unsafe` block can do with them, and where
// there can be none.

// plain reports whether V looks at the values here by itself, which it does not in generic code,
// nor in what comes from C.
func (c *checker) plain() bool {
	return len(c.tparams) == 0 && c.given == nil && c.raw == nil && !c.silent() && !c.unit.File.Translated && !c.unseen()
}

// unseen reports whether the code is in a function that V leaves out without a flag.
func (c *checker) unseen() bool { return c.fn != nil && c.fn.optional }

// safely reports whether V looks here for what only an `unsafe` block can do. A function that is
// `@[unsafe]` needs one too.
func (c *checker) safely() bool { return c.unsafe == 0 && c.plain() }

// null returns how x writes a reference to nothing, "" if it is something else.
func null(x syntax.Expr) string {
	switch x := bare(x).(type) {
	case *syntax.Lit:
		if x.Kind == syntax.KwNil {
			return "nil"
		}
		if x.Kind == syntax.Number && isZero(x.Text) {
			return "0"
		}
	case *syntax.Selector:
		if id, ok := x.X.(*syntax.Ident); ok && id.Name == "C" && x.Sel.Name == "NULL" {
			return "C.NULL"
		}
	case *syntax.Call:
		if id, ok := x.Fn.(*syntax.Ident); ok && id.Name == "voidptr" && len(x.Args) == 1 {
			if of := null(x.Args[0].X); of != "" && of != "nil" {
				return "voidptr(0)"
			}
		}
	}
	return ""
}

// noFunction reports x, an address of type from that is given for a function to keep, of type to: V does
// not know that there is a function there. at is what is assigned, if it is not a field that is filled.
func (c *checker) noFunction(at, x syntax.Expr, to, from Type, what string) bool {
	if from == Nil || from == nil || to == nil || c.under(from) != Voidptr || !c.plain() {
		return false
	}
	inner, wrapped := unwrap(c.option(to))
	if wrapped && at != nil && !isA[*syntax.Selector](at) || !wrapped && (c.unsafe > 0 || c.fn != nil && c.fn.unsafe) {
		return false
	}
	want, ok := c.under(inner).(*Fn)
	if !ok {
		return false
	}
	if call, ok := bare(x).(*syntax.Call); ok && len(call.Args) == 1 && isCast(call) { // V sees the function in voidptr(f)
		if f, ok := c.under(c.typeQuietly(call.Args[0].X)).(*Fn); ok && c.serves(want, f) {
			return false
		}
	}
	c.errorf(x, "mismatch", what+": expected `"+c.fmt(to)+"`, not `"+c.fmt(from)+"`: convert it to the type of the function")
	return true
}

// isZero reports whether a number that is written is 0, as 0x0 and 0_0 are.
func isZero(text string) bool {
	if len(text) > 2 && text[0] == '0' && strings.IndexByte("xXbBoO", text[1]) >= 0 {
		text = text[2:]
	}
	return text != "" && strings.Trim(text, "0_") == ""
}

// opaque reports whether t is a pointer of C rather than a reference to a value of V: V lets it be
// nothing.
func (c *checker) opaque(t Type) bool {
	p, ok := t.(*Pointer)
	if !ok {
		return true
	}
	return isVoid(p.Elem) || c.under(p.Elem) == Voidptr
}

// nullFor reports x, that is given where a reference of type to is expected, if it is none.
func (c *checker) nullFor(x syntax.Expr, to Type) bool {
	how := null(x)
	if how == "" && c.zeroAddress(x) {
		how = "voidptr(0)"
	}
	if how == "" || !c.safely() || c.inC() {
		return false
	}
	if u := c.under(to); isRawPointer(u) && u != Voidptr || !c.opaque(u) {
		c.noNull(x, how)
		return true
	}
	return false
}

func (c *checker) noNull(x syntax.Expr, how string) {
	if how == "nil" {
		c.rule(x, Error, "unsafe", "`nil` needs an `unsafe` block: `unsafe { nil }`")
		return
	}
	c.rule(x, Error, "unsafe", "`"+how+"` is not a reference: the one to nothing is `unsafe { nil }`")
}

// inC reports whether the file is for C, where V lets a reference be 0.
func (c *checker) inC() bool { return strings.HasSuffix(c.unit.Path, ".c.v") }

// nullResult reports x, that a function which is not `@[unsafe]` returns for a reference of type
// want, if it is none.
func (c *checker) nullResult(x syntax.Expr, want Type) bool {
	if !returnsNull(x) {
		return false
	}
	if r, ok := want.(*Result); ok {
		want = r.Elem
	}
	if c.nullFor(x, want) {
		return true
	}
	if p, ok := c.under(want).(*Pointer); ok && c.under(p.Elem) == Voidptr && !isVoid(p.Elem) && null(x) != "" && !isA[*syntax.Unsafe](bare(x)) && c.safely() && !c.inC() {
		c.noNull(x, null(x))
		return true
	}
	base := c.w.asksForNone(c.pkg, want)
	if base == nil || !c.plain() || c.fn.unsafe || c.inC() {
		return false
	}
	if cast, ok := inUnsafe(x).(*syntax.Call); ok && null(cast) == "" { // V makes a new value for &Sum(0)
		switch n := base.(type) {
		case *Named:
			if o := c.w.decl(c.pkg, n); o == nil || o.Kind == SumObj || o.Kind == InterfaceObj {
				return false
			}
		case *Map, *Fixed:
			return false
		}
	}
	c.rule(x, Error, "unsafe", "a function that is not `@[unsafe]` cannot return a reference to nothing: return `?"+c.fmt(want)+"` and `none`")
	return true
}

// asksForNone returns what want refers to in the end if only a function that is `@[unsafe]` can return a reference to
// nothing for it, nil if any function can.
func (w *World) asksForNone(pkg *Package, want Type) Type {
	p, ok := w.Under(pkg, want).(*Pointer)
	if !ok || isVoid(p.Elem) {
		return nil
	}
	base := w.Under(pkg, p.Elem)
	if byteLike(base) {
		return nil
	}
	for range maxLevels {
		p, ok := base.(*Pointer)
		if !ok {
			break
		}
		base = w.Under(pkg, p.Elem)
	}
	if n, ok := base.(*Named); ok && n.foreign() {
		return nil
	}
	return base
}

// ReturnsNull reports whether V lets a function of the unit that is not `@[unsafe]` return `unsafe { nil }` for t.
func (u *Unit) ReturnsNull(w *World, pkg *Package, t Type) bool {
	return strings.HasSuffix(u.Path, ".c.v") || w.asksForNone(pkg, t) == nil
}

// Valueless reports whether a list of a fixed length needs a value for each of its elements, of type t.
func (w *World) Valueless(pkg *Package, t Type) bool {
	return (&checker{env: &env{w: w, pkg: pkg}}).valueless(t, 0) != ""
}

// inUnsafe returns the value of x without the parentheses and the `unsafe` blocks around it.
func inUnsafe(x syntax.Expr) syntax.Expr {
	for {
		x = bare(x)
		u, ok := x.(*syntax.Unsafe)
		if !ok || len(u.Body.Stmts) != 1 {
			return x
		}
		s, ok := u.Body.Stmts[0].(*syntax.ExprStmt)
		if !ok {
			return x
		}
		x = s.X
	}
}

// returnsNull reports whether x is a reference to nothing, in an `unsafe` block or not, or a
// conversion of one.
func returnsNull(x syntax.Expr) bool {
	x = inUnsafe(x)
	if null(x) != "" {
		return true
	}
	call, ok := x.(*syntax.Call)
	return ok && len(call.Args) == 1 && syntax.Casts(call.Fn) && null(call.Args[0].X) != ""
}

// nilAlone reports `x := nil`.
func (c *checker) nilAlone(x syntax.Expr) {
	if _, ok := x.(*syntax.Lit); ok && c.safely() {
		c.noNull(x, "nil")
	}
}

// madeReference reports the conversion x of value, which is an at, to a reference of type to, if
// only an `unsafe` block can do it.
func (c *checker) madeReference(x *syntax.Call, to, at Type) {
	value := x.Args[0].X
	if known(at) && c.refersToGeneric(x, to, at) {
		return
	}
	if known(at) && c.plainlyOrUnsafe() && !c.inC() && !c.isReference(value) && c.takenForAddress(x, value, to, at) {
		return
	}
	if at != Nil && at != nil && at != Voidptr && !isNumber(c.under(at)) || !c.safely() {
		return
	}
	u := c.under(to)
	if at == Nil {
		_, isFn := u.(*Fn)
		if o, ok := u.(*Option); ok {
			_, isFn = c.under(o.Elem).(*Fn)
		}
		if null(value) == "nil" && (isFn || isAddress(u) && u != Voidptr) && !c.inC() {
			c.noNull(value, "nil")
		}
		return
	}
	p, ok := u.(*Pointer)
	if !ok || isVoid(p.Elem) || c.inC() {
		return
	}
	_, o := c.declOf(c.under(p.Elem))
	if o != nil && o.Kind == SumObj && isNumber(c.under(at)) { // V makes a new one for the numbers that it can be
		n, ok := c.under(p.Elem).(*Named)
		if !ok || c.listsType(n, settle(at), map[*Object]bool{}) || c.listsNumber(n, at) {
			return
		}
	}
	if null(value) != "" || isNull(value) || c.isZeroed(value) {
		if o == nil || o.Kind != SumObj || isNumber(c.under(at)) {
			c.rule(x, Error, "unsafe", "a reference cannot be made of `"+c.text(value)+"`: the one to nothing is `unsafe { nil }`")
		}
		return
	}
	if at == nil || at == Voidptr {
		return
	}
	if _, named := c.under(p.Elem).(*Named); named && (o == nil || o.Kind != EnumObj && o.Kind != InterfaceObj && o.Kind != SumObj) {
		switch bare(value).(type) { // V takes the result of an operation for the address of a struct
		case *syntax.Lit, *syntax.Ident:
			if _, name := bare(value).(*syntax.Ident); !isNumber(c.under(at)) || !name && (!isWhole(c.under(at)) || at == Rune) {
				return
			}
		default:
			return
		}
		if o != nil && o.Kind != StructObj {
			return
		}
	}
	c.rule(x, Error, "unsafe", "only an `unsafe` block can make a reference of a number")
}

// refersToGeneric reports the conversion x of an at to a reference of type to, as `&Tree[int](a)`, if V does
// not take the `&` for a part of the type, which has type arguments.
func (c *checker) refersToGeneric(x *syntax.Call, to, at Type) bool {
	pre, ok := x.Fn.(*syntax.PrefixType)
	if !ok || !isA[*syntax.Index](pre.X) || len(c.tparams) > 0 || !c.plainlyOrUnsafe() {
		return false
	}
	p, ok := to.(*Pointer)
	if !ok {
		return false
	}
	n, o := c.declOf(p.Elem)
	if n == nil || o == nil {
		return false
	}
	switch {
	case o.Kind == SumObj:
		c.rule(x, Error, "cast", "V casts nothing to a reference of a generic sum type: cast it to `"+c.fmt(p.Elem)+"`, keep that in a variable, and write `&` before its name")
	case o.Kind == StructObj && c.unsafe == 0 && (at == Voidptr || isA[*Pointer](c.under(at))):
		c.rule(x, Error, "cast", "only an `unsafe` block casts an address to a reference of a generic struct")
	default:
		return false
	}
	return true
}

// takenForAddress reports the conversion x of value, which is an at, to a reference of type to, or to an option of one, if V takes
// the value itself for the address.
func (c *checker) takenForAddress(x *syntax.Call, value syntax.Expr, to, at Type) bool {
	u := c.under(to)
	opt, may := u.(*Option)
	if may {
		u = c.under(opt.Elem)
	}
	p, ok := u.(*Pointer)
	if !ok {
		return false
	}
	in, of := c.under(settle(at)), c.under(p.Elem)
	if may && isA[*Map](in) && isA[*Map](of) && !isPlace(bare(value)) {
		c.rule(x, Error, "unsafe", "V makes no reference to a map that is in no variable: give it to one first")
		return true
	}
	isEnum := func(t Type) bool { return isA[*Named](t) && c.enumOf(t) != nil }
	if !isNumber(of) && of != Bool && !isEnum(of) {
		return false
	}
	single := in == Bool || isEnum(in)
	switch {
	case !may && (single || c.unsafe > 0 && (in == Rune || isNumber(in) && !isWhole(in) || at != IntLit && slices.Contains([]Type{U8, I8, U16, I16, U32, I32}, in))):
		c.rule(x, Error, "unsafe", "V takes this value for an address, and not the address of it: keep it in a variable, and write `&` before its name")
	case may && !identical(in, of) && (single || c.safely() && isNumber(in) && in != Usize && in != Isize && in != U64 && (at != IntLit && at != FloatLit || !isNumber(of))):
		c.rule(x, Error, "unsafe", "V takes this value for an address, and not the address of it: give it to a variable of type `"+c.fmt(p.Elem)+"` first")
	default:
		return false
	}
	return true
}

// zeroAddress reports whether x is the address that a constant or an operation with the value 0 makes.
func (c *checker) zeroAddress(x syntax.Expr) bool {
	call, ok := bare(x).(*syntax.Call)
	if !ok || len(call.Args) != 1 {
		return false
	}
	id, ok := call.Fn.(*syntax.Ident)
	return ok && id.Name == "voidptr" && c.isZeroed(call.Args[0].X)
}

// isZeroed reports whether x has the value 0 without being written as 0.
func (c *checker) isZeroed(x syntax.Expr) bool {
	switch y := bare(x).(type) {
	case *syntax.Ident, *syntax.Binary:
	case *syntax.Unary:
		if y.Op != syntax.Minus {
			return false
		}
	case *syntax.Call:
		if len(y.Args) != 1 {
			return false
		}
		id, ok := y.Fn.(*syntax.Ident)
		if !ok || c.info == nil {
			return false
		}
		if id.Name == "voidptr" {
			return c.zeroAddress(y)
		}
		if b := basicType(id.Name); b == nil || !isWhole(b) {
			return false
		}
		return isZeroValue(y.Args[0].X) || c.isZeroed(y.Args[0].X)
	default:
		return false
	}
	wraps := false // what fits depends on the types
	syntax.Walk(x, func(n syntax.Node) bool {
		switch y := n.(type) {
		case *syntax.Call:
			wraps = true
		case *syntax.Unary:
			wraps = wraps || y.Op == syntax.Tilde
		}
		return !wraps
	})
	if wraps {
		return false
	}
	n, ok := c.constInt(x)
	return ok && n == 0
}

// isNull reports whether x is 0 as another type of number, such as u64(0).
func isNull(x syntax.Expr) bool {
	call, ok := bare(x).(*syntax.Call)
	if !ok || len(call.Args) != 1 {
		return false
	}
	id, ok := call.Fn.(*syntax.Ident)
	if !ok {
		return false
	}
	b := basicType(id.Name)
	return b != nil && isNumber(b) && null(call.Args[0].X) == "0"
}

// asReference reports x, an argument of type t for a parameter of type to, if it is a value that is written
// there, the result of an operation or nothing. `unsafe` does not help with the former.
func (c *checker) asReference(x syntax.Expr, to, t Type) bool {
	if opt, ok := to.(*Option); ok && t != None {
		if null(x) != "" || c.zeroAddress(x) {
			return false
		}
		to = opt.Elem
		if p, ok := to.(*Pointer); ok && isA[*syntax.StructLit](x) && c.plain() && !c.opaque(p) {
			c.rule(x, Error, "mismatch", "a struct that is written in the call has no reference: write `&` before it")
			return true
		}
		if p, ok := to.(*Pointer); ok && c.foreignSum(p.Elem) && !identical(p.Elem, t) { // V makes the sum type first, and then the reference
			return false
		}
	}
	u := c.under(to)
	if !isAddress(u) || u == Voidptr || !c.plain() {
		return false
	}
	if p, ok := to.(*Pointer); ok && !c.opaque(p) && isLiteral(x) {
		c.rule(x, Error, "mismatch", "a value that is written in the call has no reference: keep it in a variable, and pass that")
		return true
	}
	if p, ok := to.(*Pointer); ok && !c.opaque(p) && c.results(bare(x), t) {
		c.rule(x, Error, "mismatch", "the result of an operation has no reference: keep it in a variable, and pass that")
		return true
	}
	return c.nullFor(x, to)
}

// results reports whether x, of type t, is a value that an operation makes, or that of an enum.
func (c *checker) results(x syntax.Expr, t Type) bool {
	switch y := x.(type) {
	case *syntax.EnumVal:
		return true
	case *syntax.Unary:
		if y.Op != syntax.Minus && y.Op != syntax.Not && y.Op != syntax.Tilde {
			return false
		}
	case *syntax.Binary:
	default:
		return false
	}
	switch u := c.under(t).(type) {
	case *Basic:
		return isNumber(u) || u == String || u == Bool
	case *Named:
		return c.isStruct(u)
	}
	return false
}

// isLiteral reports whether x is a number, a text or the like, and not one of C.
func isLiteral(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Lit:
		return x.Kind != syntax.KwNone && x.Kind != syntax.KwNil
	case *syntax.StringLit:
		return x.Prefix != 'c' && x.Prefix != 'r'
	}
	return false
}

// indexed reports x, an element of what is a t, if t is a pointer that V only lets be used so in an
// `unsafe` block.
func (c *checker) indexed(x *syntax.Index, t Type) {
	if !isAddress(t) || !c.plain() {
		return
	}
	at := syntax.Span{P: int32(x.X.End()), E: int32(x.End())}
	if t == Voidptr {
		c.rule(at, Error, "index", "`voidptr` cannot be indexed: convert it first, for example to `&u8`")
		return
	}
	if c.unsafe > 0 || cuts(x) {
		return
	}
	if id, ok := x.X.(*syntax.Ident); ok {
		if o, _ := c.local(Plain(id.Name)); o != nil {
			if o.Refers() {
				return
			}
			if p, ok := t.(*Pointer); ok && (o.Kind == ParamObj || o.Shared()) {
				switch u := c.under(p.Elem); u.(type) {
				case *Array, *Fixed, *Map:
					return
				default:
					if u == String {
						return
					}
				}
			}
		}
	}
	c.rule(at, Error, "unsafe", "a pointer can only be indexed in an `unsafe` block")
}

// moves reports the operation x of an lt and an rt, if one of them is a pointer that it cannot be
// for, or only in an `unsafe` block.
func (c *checker) moves(x *syntax.Binary, lt, rt Type) {
	l, r := c.under(lt), c.under(rt)
	left, right := isAddress(l), isAddress(r)
	if !left && !right || lt == nil || rt == nil || !c.plain() {
		return
	}
	if left && right && (c.overloads(lt, x.Op) || c.overloads(rt, x.Op)) {
		return
	}
	if o := c.variable(x.X); o != nil && o.ref {
		return
	}
	if o := c.variable(x.Y); o != nil && o.ref {
		return
	}
	switch x.Op {
	case syntax.Plus, syntax.Minus:
		switch {
		case l == Voidptr:
			c.rule(x.X, Error, "operand", "`"+x.Op.String()+"` cannot be used with a `voidptr`: convert it first, for example to `&u8`")
		case left && isWhole(r), x.Op == syntax.Plus && isWhole(l) && r != Voidptr, x.Op == syntax.Minus && left && right && r != Voidptr:
			if c.unsafe == 0 {
				c.rule(x, Error, "unsafe", "a pointer can only be moved in an `unsafe` block")
			}
		case left && right, left && c.isValue(r), right && c.isValue(l) && r != Voidptr:
			c.cannotApply(x, x.Op, lt, rt)
		case known(lt) && known(rt) && !(x.Op == syntax.Plus && isWhole(l)) && lt != Nil && rt != Nil && !isOption(lt) && !isOption(rt) && !c.overloads(lt, x.Op) && !c.overloads(rt, x.Op):
			c.cannotApply(x, x.Op, lt, rt)
		}
	case syntax.Star, syntax.Slash, syntax.Percent, syntax.Amp, syntax.Pipe, syntax.Caret, syntax.Shl, syntax.Shr, syntax.UShr:
		c.cannotApply(x, x.Op, lt, rt)
	}
}

// unfollowed reports x, of type t, that an operation takes for an element of a list, where V has a reference to it: the
// variable of a loop that changes what another reference has, or that of any such loop in parentheses, if it is changed.
func (c *checker) unfollowed(x syntax.Expr, t Type, changed bool) bool {
	_, wrapped := x.(*syntax.Paren)
	wrapped = wrapped && changed
	if !c.farther && !wrapped || !c.safely() {
		return false
	}
	o := c.variable(x)
	if o == nil || !o.far && (!wrapped || !o.ref || o.captured) {
		return false
	}
	if b, ok := deref(c.under(t)).(*Basic); !ok || !isNumber(b) && b != String && b != Bool {
		return false
	}
	c.rule(x, Error, "unsafe", "`"+o.Name+"` is a reference to the element here: write `*"+o.Name+"`")
	return true
}

// comparesReference reports the match x if what it looks at, of type t, is a reference, which is never one of its values.
func (c *checker) comparesReference(x *syntax.Match, t Type) {
	if t == Voidptr && !x.Comptime {
		of := c.text(x.Subject)
		c.rule(x.Subject, Error, "operand", "nobody knows what `"+of+"` points to: cast it first, as in `*(&int("+of+"))`")
		return
	}
	id, ok := x.Subject.(*syntax.Ident)
	if !ok || x.Comptime || !c.plainlyOrUnsafe() {
		return
	}
	o, _ := c.local(Plain(id.Name))
	if o == nil || o.Magic {
		return
	}
	if o.Shared() {
		c.rule(id, Error, "operand", "`"+o.Name+"` is `shared`, which cannot be matched: keep a copy of it in the lock, and match that")
		return
	}
	p, ok := c.under(t).(*Pointer)
	if !ok || !known(p.Elem) || o.Refers() || o.Node == c.self || c.holdsOthers(p.Elem) {
		return
	}
	if _, same := c.under(o.Type).(*Pointer); !same {
		return
	}
	c.rule(id, Error, "operand", "`"+o.Name+"` is a reference here: use `match *"+o.Name+"`")
}

// isValue reports whether t is a value that is no reference, and that has no operators of its own.
func (c *checker) isValue(t Type) bool {
	if b, ok := t.(*Basic); ok {
		return isNumber(b) || b == String || b == Bool
	}
	_, o := c.declOf(t)
	return o != nil && o.Kind == EnumObj
}

// overloads reports whether t, or what it is a reference to, has a method for op.
func (c *checker) overloads(t Type, op syntax.Kind) bool {
	n, ok := deref(t).(*Named)
	if ok {
		_, ok = c.ownMethod(n, op.String())
	}
	return ok
}

// isWhole reports whether t is a type of integers.
func isWhole(t Type) bool { return isNumber(t) && !isFloat(t) }

// movesBy is moves for x, of type t, that op changes, with a value of type by.
func (c *checker) movesBy(at syntax.Node, x syntax.Expr, op syntax.Kind, t, by Type) bool {
	u := c.under(t)
	if !isAddress(u) || !c.plain() {
		return false
	}
	if p, ok := u.(*Pointer); ok {
		steps := op == syntax.Inc || op == syntax.Dec
		if _, o := c.declOf(p.Elem); o != nil && !steps && by != IntLit && !isNumber(c.under(by)) { // it can have an operator
			return false
		}
	}
	name := op.String()
	switch {
	case u == Voidptr:
		c.rule(at, Error, "operand", "`"+name+"` cannot be used with a `voidptr`: convert it first, for example to `&u8`")
	case op != syntax.Inc && op != syntax.Dec && (op != syntax.PlusAssign && op != syntax.MinusAssign || !isWhole(c.under(by))):
		if by == nil {
			return false
		}
		c.rule(at, Error, "operand", "`"+name+"` cannot be used with a pointer")
	default:
		if id, ok := x.(*syntax.Ident); ok {
			if o, _ := c.local(Plain(id.Name)); o != nil && o.Refers() {
				return true
			}
		}
		if c.unsafe == 0 {
			c.rule(at, Error, "unsafe", "a pointer can only be moved in an `unsafe` block")
		}
	}
	return true
}

// dangerous reports the call x of o if it is only for `unsafe` blocks. V looks for them in generic
// functions too.
func (c *checker) dangerous(x *syntax.Call, o *Object, name string) {
	if c.unsafe > 0 || c.silent() || c.fn != nil && c.fn.unsafe || c.unit.File.Translated || o.Kind != FnObj && o.Kind != MethodObj {
		return
	}
	if o.Lang == "C" {
		if o.Pkg != c.w.Builtin || o.Name[0] != 'm' && o.Name[0] != 's' || o.twin || o.HasAttr("trusted") || isA[*syntax.Ident](x.Fn) { // without the `C.` V does not look
			return
		}
	} else if o.Lang != "" || !o.HasAttr("unsafe") || o.Pkg == c.w.Builtin && o.Kind == MethodObj && safeMethod(o.Name) {
		return
	}
	c.rule(x, Error, "unsafe", "`"+name+"` can only be called in an `unsafe` block")
}

// safeMethod reports whether a method of builtin that is `@[unsafe]` is one that V lets anybody call.
func safeMethod(name string) bool {
	return name == "delete" || name == "clone" || name == "repeat_to_depth"
}

// isNil reports whether V takes x for the reference to nothing, which `(nil)` is not.
func isNil(x syntax.Expr) bool {
	if _, ok := x.(*syntax.Lit); !ok {
		if _, ok := bare(x).(*syntax.Unsafe); !ok {
			return false
		}
		x = inUnsafe(x)
	}
	l, ok := x.(*syntax.Lit)
	return ok && l.Kind == syntax.KwNil
}

// besideNil reports the operation x of an lt and an rt if one of them is nothing, and x is not a
// comparison of that with a reference. `unsafe` does not help.
func (c *checker) besideNil(x *syntax.Binary, lt, rt Type) bool {
	other, t := x.X, lt
	switch {
	case lt == Nil && isNil(x.X):
		other, t = x.Y, rt
	case rt != Nil || !isNil(x.Y):
		return false
	}
	if !c.plain() {
		return false
	}
	if x.Op != syntax.Eq && x.Op != syntax.Ne {
		c.rule(x, Error, "operand", "`"+x.Op.String()+"` cannot be used with `nil`: it can only be compared with `==` and `!=`")
		return true
	}
	u := c.under(t)
	if opt, ok := u.(*Option); ok {
		if !known(opt) || isAddress(c.under(opt.Elem)) {
			return false
		}
	}
	switch u := u.(type) {
	case nil, *Pointer, *Fn, *TypeParam:
		return false
	case *Basic:
		if isAddress(u) || u == Nil || u == Void || u == None {
			return false
		}
	case *Named:
		if u.foreign() || c.w.decl(c.pkg, u) == nil {
			return false
		}
	}
	if o := c.variable(other); o != nil && o.Kind == ParamObj && o.Mut && (o.Node == c.self || c.isStruct(u)) {
		return false
	}
	c.rule(x, Error, "mismatch", "`"+c.fmt(settle(t))+"` is not a reference: it is never `nil`")
	return true
}

// numbered reports the comparison x of an lt and an rt if only one of them is a pointer: V compares
// what it refers to only in `unsafe` blocks.
func (c *checker) numbered(x *syntax.Binary, lt, rt Type) {
	l, r := c.under(lt), c.under(rt)
	if isAddress(l) == isAddress(r) || x.Op != syntax.Eq && x.Op != syntax.Ne || c.unsafe > 0 || c.given != nil || c.raw != nil || c.silent() || c.unit.File.Translated {
		return
	}
	pointer, value, of := x.X, x.Y, l
	if isAddress(r) {
		pointer, value, of = x.Y, x.X, r
		l, r = r, l
	}
	b := r
	switch u := r.(type) {
	case *Basic:
		if !isNumber(u) && u != String && u != Bool || isNumber(u) && c.zeroCast(unwrapUnsafe(value)) {
			return
		}
	case *Array:
	case *Fn:
		if isA[*syntax.FnLit](bare(value)) || !isA[*Pointer](l) || c.fnAddress(pointer) {
			return
		}
	default:
		if p, far := l.(*Pointer); !far || !c.isSum(r) || c.foreignSum(r) && c.overloads(r, syntax.Eq) || !identical(c.under(p.Elem), r) {
			return
		}
	}
	if o := c.variable(pointer); o != nil && o.ref || isC(value) || isC(pointer) || c.refersToSum(of, b) != nil && !identical(deref(of), b) {
		return
	}
	if call, ok := pointer.(*syntax.Call); ok {
		if _, ok := call.Fn.(*syntax.Index); ok { // with the types that are given it can be something else
			return
		}
	}
	how := ": compare `*" + c.text(pointer) + "`"
	if _, ok := of.(*Pointer); !ok {
		how = ""
	}
	c.rule(x, Error, "mismatch", "a pointer cannot be compared with a value of type `"+c.fmt(settle(b))+"`"+how)
}

// isC reports whether x is a text of C, whose type is not the same everywhere.
func isC(x syntax.Expr) bool {
	s, ok := x.(*syntax.StringLit)
	return ok && s.Prefix == 'c'
}

// isZeroValue reports whether x is written as 0, or as 0 of a type.
func isZeroValue(x syntax.Expr) bool { return null(x) == "0" || isNull(x) }

// notReference reports x, a number of type from, that is given where a reference of type to is
// expected.
func (c *checker) notReference(x syntax.Expr, to, from Type, what string) bool {
	given := what == "assignment" || what == "return value"
	if from != IntLit && (!given || !isNumber(c.under(from))) || what == "argument" || null(inUnsafe(x)) == "0" || !c.plain() {
		return false
	}
	elem, wrapped := unwrap(to)
	if o := c.variable(x); o != nil && o.ref { // V has the reference
		return false
	}
	if y := inUnsafe(x); what == "return value" && identical(deref(elem), from) && (isPlace(y) || follows(y)) && c.constantNamed(y) == nil { // V keeps the value
		return false
	}
	switch u := c.under(elem); u {
	case Voidptr, Byteptr, Charptr:
		if !given {
			return false
		}
	default:
		if p, ok := u.(*Pointer); !ok || c.opaque(p) || c.refersToSum(p, from) != nil && (wrapped || what != "return value") && !(what == "`or` value" && c.orOfMap) {
			return false
		}
		if p := u.(*Pointer); wrapped && (what == "assignment" && (!isLiteral(x) || isNumber(c.under(p.Elem))) || given && !isLiteral(x)) { // V makes a reference to the value
			return false
		}
	}
	c.rule(x, Error, "mismatch", what+": expected `"+c.fmt(to)+"`, not `"+c.fmt(settle(from))+"`")
	return true
}

// nilOption reports x, that is given for an option of type to, if it is a reference to nothing. V takes that one for
// an option of a function too, but not where stored says that it is for a field or an element.
func (c *checker) nilOption(x syntax.Expr, to Type, stored bool) bool {
	if c.unsafe > 0 || !c.plain() || !isNil(x) && null(x) != "nil" {
		return false
	}
	if opt, ok := c.under(to).(*Option); !ok || !isAddress(c.under(opt.Elem)) && !(isA[*Fn](c.under(opt.Elem)) && (stored || isA[*syntax.Lit](bare(x)))) {
		return false
	}
	c.rule(x, Error, "mismatch", "`nil` is not a value for `"+c.fmt(to)+"`: use `none`")
	return true
}

// nilFn reports x if it is a `nil` that is given to a function value, or to an option of one: V takes `unsafe { nil }`,
// and that nothing is the value of a field unless another one is given.
func (c *checker) nilFn(x syntax.Expr, to Type, what string) bool {
	if !isA[*syntax.Lit](bare(x)) || null(x) != "nil" || !c.plain() || what != "assignment" && (!strings.HasPrefix(what, "field") || what == "field default") {
		return false
	}
	if opt, ok := c.under(to).(*Option); ok && isA[*Fn](c.under(opt.Elem)) {
		c.rule(x, Error, "mismatch", "`nil` is not a value for `"+c.fmt(to)+"`: use `none`")
		return true
	}
	if c.unsafe > 0 || !isA[*Fn](c.under(to)) {
		return false
	}
	c.rule(x, Error, "unsafe", "`nil` needs an `unsafe` block: `unsafe { nil }`")
	return true
}

// constantReference reports whether x is a constant of type got, that V returns a reference to
// where want is one.
func (c *checker) constantReference(x syntax.Expr, want, got Type) bool {
	p, ok := want.(*Pointer)
	if !ok || !identical(p.Elem, settle(got)) || c.isSum(p.Elem) {
		return false
	}
	o := c.constantNamed(x)
	return o != nil && c.pkg.SameModule(o.Pkg)
}

// withoutPlace reports a, an argument of type t for a voidptr, if it is a value that is in no variable. V makes a reference of
// the others, and warns if it is a struct. It makes none for a function of C, unless it is a struct.
func (c *checker) withoutPlace(a *syntax.Arg, t Type, inC bool) bool {
	if a.Mut || !known(t) || !c.plainlyOrUnsafe() {
		return false
	}
	switch u := c.under(t).(type) {
	case *Basic:
		if !isNumber(u) && u != String && u != Bool {
			return false
		}
	case *Named, *Array, *Fixed, *Map, *Chan:
	default:
		return false
	}
	switch x := bare(a.X).(type) {
	case *syntax.Lit, *syntax.StringLit:
		if !inC || !isWritten(x) {
			return false
		}
	default:
		if _, isDump := x.(*syntax.Builtin); isDump && c.isHeld(x) {
			return false
		}
		if c.lasts(x) {
			_, o := c.declOf(c.under(t))
			if _, named := c.under(t).(*Named); !inC || named && (o == nil || o.Kind == StructObj) {
				return c.refersAlone(a.X, t)
			}
			c.rule(a.X, Error, "mismatch", "a `voidptr` refers to something: pass `&"+c.text(x)+"`")
			return true
		}
	}
	c.rule(a.X, Error, "mismatch", "a `voidptr` refers to something, and this is in no variable: keep it in one, and pass `&` and its name")
	return true
}

// lasts reports whether V can make a reference of x by itself, or it is not known.
func (c *checker) lasts(x syntax.Expr) bool {
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
		case *syntax.Postfix:
			if y.Op != syntax.Question && y.Op != syntax.Not {
				return true
			}
			x = y.X
		case *syntax.Unsafe:
			in := unwrapUnsafe(y)
			if in == x {
				return true
			}
			x = in
		case *syntax.Selector:
			switch of := c.info.typeOf(y.X).(type) {
			case nil, *moduleRef:
				return true
			case *typeValue:
				return false
			default:
				if isAddress(c.under(of)) {
					return true
				}
			}
			x = y.X
		case *syntax.Index:
			of := c.info.typeOf(y.X)
			if cuts(y) {
				return false
			}
			if _, isMap := c.base(of).(*Map); isMap {
				return false
			}
			if of == nil || isAddress(c.under(of)) {
				return true
			}
			x = y.X
		case *syntax.ArrayLit:
			return !y.Fixed
		case *syntax.StructLit:
			switch c.under(c.info.typeOf(y)).(type) {
			case nil, *Array, *Fixed:
				return true
			}
			return false
		case *syntax.Unary:
			return y.Op == syntax.Star
		case *syntax.Call, *syntax.MapLit, *syntax.OrExpr, *syntax.If, *syntax.Match, *syntax.Binary, *syntax.AsExpr, *syntax.Builtin,
			*syntax.Lit, *syntax.StringLit:
			return false
		default:
			return true
		}
	}
}

// refersAlone warns of x, a struct of type t that V makes a reference of. It returns false.
func (c *checker) refersAlone(x syntax.Expr, t Type) bool {
	if !c.plain() || !c.isStruct(t) {
		return false
	}
	if v := c.variable(x); v != nil && v.Refers() {
		return false
	}
	to := "&" + c.text(x)
	if u, ok := bare(x).(*syntax.Unary); ok { // *p
		to = c.text(u.X)
	}
	c.rule(x, Warning, "unsafe", "V will no longer make the reference by itself: pass `"+to+"`")
	return false
}
