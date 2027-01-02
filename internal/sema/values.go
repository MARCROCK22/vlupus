package sema

import (
	"math/big"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// reject reports a value or an operator that V refuses. V leaves the body of a generic
// function without constraints to its calls.
func (c *checker) reject(n syntax.Node, code, msg string) {
	switch {
	case c.unlimitedBody():
	case c.given != nil && (code == "mismatch" || code == "operand" || code == "cast"): // the C that V writes is wrong then
		c.errorf(n, code, msg)
	default:
		c.rule(n, Error, code, msg)
	}
}

// mistake reports what is wrong anywhere but in the body of a generic function without constraints.
func (c *checker) mistake(n syntax.Node, code, msg string) {
	if !c.unlimitedBody() {
		c.errorf(n, code, msg)
	}
}

// nature is what an operator sees of a type.
type nature uint8

const (
	unclear nature = iota // not known, or a pointer, an option or something of C
	aNumber
	aChar
	aBool
	aString
	aList
	aMap
	anEnum
	aFlag
	aStruct
	aSum
	anInterface
	aFn
	aChan
	aThread
)

func (c *checker) nature(t Type) nature {
	switch u := c.under(t).(type) {
	case *Basic:
		switch {
		case u == Char:
			return aChar
		case u.num != notNumber:
			return aNumber
		case u == Bool:
			return aBool
		case u == String:
			return aString
		}
	case *Array, *Fixed:
		return aList
	case *Map:
		return aMap
	case *Fn:
		return aFn
	case *Chan:
		return aChan
	case *Thread:
		return aThread
	case *Named:
		o := c.w.decl(c.pkg, u)
		if o == nil || o.Lang != "" || o.Pkg == c.w.Builtin && o.Kind != InterfaceObj {
			return unclear
		}
		switch o.Kind {
		case EnumObj:
			if o.HasAttr("flag") {
				return aFlag
			}
			return anEnum
		case StructObj:
			if isA[*syntax.StructDecl](o.Node) {
				return aStruct
			}
		case SumObj:
			return aSum
		case InterfaceObj:
			return anInterface
		}
	}
	return unclear
}

// natureOf is the nature of x, of type t. V does not look at what a branch for several types has.
func (c *checker) natureOf(x syntax.Expr, t Type) nature {
	n := c.nature(t)
	switch y := bare(x).(type) {
	case *syntax.AsExpr:
		if _, ok := y.Type.(*syntax.Selector); ok { // V does not look at these
			return unclear
		}
	}
	if (n == aSum || n == anInterface) && c.casts > 0 {
		if p := path(x); p != "" {
			if _, ok := c.findCast(p); ok {
				return unclear
			}
		}
	}
	return n
}

// asFlags reports whether x is an operation that V takes for a flag where one is wanted: between
// a flag and an integer, or between two values of it that are written without its name.
func (c *checker) asFlags(x *syntax.Binary, lt, rt, want Type) bool {
	if c.nature(want) != aFlag {
		return false
	}
	if !identical(lt, want) {
		lt, rt = rt, lt
	}
	if !identical(lt, want) {
		return false
	}
	_, l := bare(x.X).(*syntax.EnumVal)
	_, r := bare(x.Y).(*syntax.EnumVal)
	return l && r || (x.Op == syntax.Pipe || x.Op == syntax.Amp || x.Op == syntax.Caret) && c.nature(rt) == aNumber && !isFloat(c.under(rt)) && c.under(rt) != Rune
}

// onlyShort reports whether x has only values of an enum without its name: they are integers for V.
func onlyShort(x syntax.Expr) bool {
	switch x := bare(x).(type) {
	case *syntax.EnumVal:
		return true
	case *syntax.Binary:
		return onlyShort(x.X) && onlyShort(x.Y)
	}
	return false
}

// operate reports an operation, other than a comparison, between types that do not have it, and
// tells whether it did.
func (c *checker) operate(x *syntax.Binary, lt, rt Type) bool {
	if lt == nil || rt == nil || c.unit.File.Translated {
		return false
	}
	a, b := c.natureOf(x.X, lt), c.natureOf(x.Y, rt)
	numbers := a == aNumber && b == aNumber
	decimal := numbers && (isFloat(c.under(lt)) || isFloat(c.under(rt)))
	switch x.Op {
	case syntax.Shl, syntax.Shr, syntax.UShr:
		if numbers && !decimal {
			c.shiftCount(x, lt)
			return false
		}
		return c.shifts(x.X, x.Op, a, lt) || c.shifts(x.Y, x.Op, b, rt)
	case syntax.Slash, syntax.Percent:
		if c.isZero(x.Y) {
			c.reject(x.Y, "zero", "it divides by zero")
			return true
		}
	}
	if a == unclear || b == unclear {
		return false
	}
	if numbers && !decimal || (a == aList || b == aList) && !(known(lt) && known(rt)) {
		return false
	}
	switch x.Op {
	case syntax.Percent:
		if decimal {
			c.reject(x, "operand", "`%` only takes integers: use `math.fmod()`")
			return true
		}
	case syntax.Amp, syntax.Pipe, syntax.Caret:
		if a == aFlag && b == aFlag {
			return false
		}
	case syntax.Plus:
		if b == aString && (a == aString || a == aChar || c.under(lt) == Rune) {
			return false
		}
		if decimal {
			return false
		}
	default:
		if decimal {
			return false
		}
	}
	c.reject(x, "mismatch", "`"+x.Op.String()+"` cannot be applied to `"+c.fmt(settle(lt))+"` and `"+c.fmt(settle(rt))+"`")
	return true
}

// shifts reports x, of type t, if it cannot be shifted nor be what something is shifted by.
func (c *checker) shifts(x syntax.Expr, op syntax.Kind, n nature, t Type) bool {
	if n == unclear || n == aNumber && !isFloat(c.under(t)) {
		return false
	}
	c.reject(x, "operand", "`"+op.String()+"` needs integers, not `"+c.fmt(settle(t))+"`")
	return true
}

// neverIn reports whether x, of type t, cannot be among values of type elem: one of them is a pointer, a sum type or an
// interface.
func (c *checker) neverIn(x syntax.Expr, t, elem Type) bool {
	if !known(t) || !known(elem) || !c.plain() || c.mayHold(elem, t) || c.natureOf(x, t) == unclear && c.nature(t) != unclear || isC(x) {
		return false
	}
	if o := c.variable(x); o != nil && o.Refers() {
		return false
	}
	to := pointed(c.under(t))
	return to == nil || !isNumber(c.under(to)) || !isNumber(c.under(elem)) || c.under(to) == Char
}

// shiftCount reports a shift by more bits than those of t.
func (c *checker) shiftCount(x *syntax.Binary, t Type) {
	lit, ok := x.Y.(*syntax.Lit)
	if !ok || x.Op == syntax.UShr {
		return
	}
	_, bits := numeric(c.under(t))
	if t == IntLit {
		bits = 64
	}
	if n, ok := writtenIn(lit); ok && (n.huge || n.n >= uint64(bits)) && !c.neverRuns(x) {
		c.reject(x.Y, "shift", "`"+c.fmt(settle(t))+"` has "+strconv.Itoa(bits)+" bits: it can be shifted by up to "+strconv.Itoa(bits-1))
	}
}

// isZero reports whether x is zero as it is written, in parentheses or converted.
func (c *checker) isZero(x syntax.Expr) bool {
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
			continue
		case *syntax.Call:
			if len(y.Args) == 1 && c.isTypeExpr(y.Fn) {
				x = y.Args[0].X
				continue
			}
		case *syntax.Lit:
			if y.Kind != syntax.Number || y.Text[0] != '0' {
				return false
			}
			digits := y.Text
			if len(digits) > 1 && digits[1] > '9' {
				digits = digits[2:]
			}
			return strings.Trim(digits, "0_.") == ""
		}
		return false
	}
}

// written is an integer as it is written in the code.
type written struct {
	n     uint64
	minus bool
	huge  bool // it needs more than 64 bits
	lit   *syntax.Lit
}

// writtenIn returns the integer that x is, with its sign, if it is one.
func writtenIn(x syntax.Expr) (w written, ok bool) {
	sign := false
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
			continue
		case *syntax.Unary:
			if !sign && (y.Op == syntax.Minus || y.Op == syntax.Plus) {
				w.minus, sign = y.Op == syntax.Minus, true
				x = y.X
				continue
			}
		case *syntax.Lit:
			if y.Kind != syntax.Number {
				return w, false
			}
			w.n, w.huge, ok = integerOf(y.Text)
			w.lit = y
			return w, ok
		}
		return w, false
	}
}

// integerOf reads a number. One that begins with 0 is in base ten.
func integerOf(text string) (n uint64, huge, ok bool) {
	base := 10
	if len(text) > 2 && text[0] == '0' {
		switch text[1] | 0x20 {
		case 'x':
			base = 16
		case 'o':
			base = 8
		case 'b':
			base = 2
		}
		if base != 10 {
			text = text[2:]
		}
	}
	if strings.IndexByte(text, '_') >= 0 {
		text = strings.ReplaceAll(text, "_", "")
	}
	n, err := strconv.ParseUint(text, base, 64)
	if err != nil {
		e, _ := err.(*strconv.NumError)
		return 0, true, e.Err == strconv.ErrRange
	}
	return n, false, true
}

// neverRuns reports whether x is in what V takes for the other branch of a condition that is
// always the same: it says nothing of the shifts of one statement after `else`.
func (c *checker) neverRuns(x syntax.Node) bool {
	if c.fn == nil {
		return false
	}
	holds := func(n syntax.Node) bool { return n.Pos() <= x.Pos() && x.End() <= n.End() }
	found := false
	for _, s := range c.fn.body {
		if !holds(s) {
			continue
		}
		syntax.Walk(s, func(n syntax.Node) bool {
			if i, ok := n.(*syntax.If); ok && len(i.Branches) == 2 && i.Branches[1].Cond == nil {
				b := i.Branches[1].Body
				found = found || len(b.Stmts) == 1 && holds(b) && c.isConstant(i.Branches[0].Cond)
			}
			return !found && holds(n)
		})
	}
	return found
}

// isConstant reports whether nothing in x changes while the program runs, as far as its names tell.
func (c *checker) isConstant(x syntax.Expr) bool {
	constant := true
	syntax.Walk(x, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Ident:
			if o, _ := c.local(Plain(n.Name)); o != nil {
				constant = false
			}
		case *syntax.Call:
			constant = false
		}
		return constant
	})
	return constant
}

func isWrittenZero(x syntax.Expr) bool {
	w, ok := writtenIn(x)
	return ok && w.n == 0 && !w.huge
}

// compare reports a comparison between types that do not have it.
func (c *checker) compare(x *syntax.Binary, lt, rt Type) {
	if lt == rt && isNumber(lt) || lt == nil || rt == nil || c.unit.File.Translated {
		return
	}
	a, b := c.natureOf(x.X, lt), c.natureOf(x.Y, rt)
	if a == unclear || b == unclear || a != aStruct && c.compares(lt, x.Op) || b != aStruct && c.compares(rt, x.Op) {
		return
	}
	equal := x.Op == syntax.Eq || x.Op == syntax.Ne
	if equal && c.unsafe > 0 && (a == aStruct && c.isReference(x.X) && isWrittenZero(x.Y) || b == aStruct && c.isReference(x.Y) && isWrittenZero(x.X)) {
		return // whether the pointer that a `mut` parameter is has nothing
	}
	switch {
	case a == aNumber && b == aNumber:
		c.compareNumbers(x, lt, rt, equal)
		return
	case equal:
		if !c.differ(x.X, x.Y, lt, rt) {
			return
		}
	case a == aStruct && b == aStruct:
		if identical(c.under(lt), c.under(rt)) || !c.compares(lt, x.Op) {
			return
		}
	case a <= aChar && b <= aChar, a == aString && b == aString, a == aChan && b == aChan,
		a == anInterface && b == aString, a == aString && b == anInterface:
		return
	case a == b:
		c.reject(x, "operand", "`"+x.Op.String()+"` cannot be applied to `"+c.fmt(settle(lt))+"`: only `==` and `!=` can")
		return
	}
	c.reject(x, "mismatch", "cannot compare `"+c.fmt(settle(lt))+"` with `"+c.fmt(settle(rt))+"`")
}

// compares reports whether t has a method for the operator op, or for the one V gets it from.
func (c *checker) compares(t Type, op syntax.Kind) bool {
	switch op {
	case syntax.Ne:
		op = syntax.Eq
	case syntax.Le, syntax.Gt, syntax.Ge:
		op = syntax.Lt
	}
	return c.defines(t, op.String())
}

// defines reports whether t, or what it is an alias of, has a method for an operator.
func (c *checker) defines(t Type, name string) bool {
	n, ok := t.(*Named)
	if !ok {
		return false
	}
	if _, ok := c.ownMethod(n, name); ok {
		return true
	}
	if u, ok := c.under(t).(*Named); ok && u != n {
		_, ok = c.ownMethod(u, name)
		return ok
	}
	return false
}

func (c *checker) compareNumbers(x *syntax.Binary, lt, rt Type, equal bool) {
	for _, s := range []struct {
		t, other Type
		x        syntax.Expr
	}{{lt, rt, x.Y}, {rt, lt, x.X}} {
		u := c.under(s.t)
		k, bits := numeric(u)
		if k != unsigned || u == Rune {
			continue
		}
		if s.other == IntLit {
			if w, ok := writtenIn(s.x); ok && w.minus {
				c.reject(x, "never", "a `"+c.fmt(s.t)+"` is never negative")
			}
			return
		}
		other := c.under(s.other)
		if k, narrow := numeric(other); equal && k == signed && narrow < bits && !c.isNatural(x.X, lt) && !c.isNatural(x.Y, rt) {
			c.reject(x, "mismatch", "cannot compare `"+c.fmt(s.t)+"` with `"+c.fmt(s.other)+"`, which is smaller and has a sign: convert one of them")
			return
		}
	}
	if equal && (isFloat(c.under(lt)) && c.isWord(rt) || isFloat(c.under(rt)) && c.isWord(lt)) {
		c.reject(x, "mismatch", "cannot compare `"+c.fmt(settle(lt))+"` with `"+c.fmt(settle(rt))+"`: convert one of them")
	}
}

// isWord reports whether t is one of the integers that V keeps apart from decimals and flags.
func (c *checker) isWord(t Type) bool {
	switch c.under(t) {
	case Rune, Usize, Isize, Uint:
		return true
	}
	return false
}

// isNatural reports whether V knows that x, of type t, is not negative.
func (c *checker) isNatural(x syntax.Expr, t Type) bool {
	if _, ok := bare(x).(*syntax.Builtin); ok {
		return true
	}
	if t != IntLit && t != Int { // it only looks into constants without a type of their own
		return false
	}
	n, ok := c.constInt(x)
	return ok && n >= 0
}

// differ reports whether x and y, of the types t and u, can never be equal for V.
func (c *checker) differ(x, y syntax.Expr, t, u Type) bool {
	return c.differDepth(x, y, t, u, 0)
}

func (c *checker) differDepth(x, y syntax.Expr, t, u Type, depth int) bool {
	a, b := c.nature(t), c.nature(u)
	if a == unclear || b == unclear || identical(t, u) || depth > maxLevels/2 { // a map has two to look at each time
		return false
	}
	if a > b {
		a, b, t, u, x, y = b, a, u, t, y, x
	}
	if a != b {
		switch {
		case a == aNumber && b == aChar:
			if t == IntLit {
				w, ok := writtenIn(x)
				_, name := bare(x).(*syntax.Ident)
				return ok && w.minus || name
			}
			return c.under(t) != U8
		case a == aNumber && b == aFlag:
			return isFloat(c.under(t)) || c.isWord(t)
		case b == anInterface:
			return !(a == aString && c.isIError(c.under(u))) && !c.assignable(u, t)
		case a == anInterface:
			return !c.assignable(t, u)
		}
		return true
	}
	switch a {
	case aFn:
		return known(t) && known(u) && !c.assignable(t, u) && !c.assignable(u, t)
	case anEnum, aFlag, aStruct:
		return !identical(c.under(t), c.under(u))
	case aList:
		f, fixed := c.under(t).(*Fixed)
		g, both := c.under(u).(*Fixed)
		return c.elemsDifferDepth(x, y, elemOf(c.under(t)), elemOf(c.under(u)), depth) || fixed && both && f.Len >= 0 && g.Len >= 0 && f.Len != g.Len
	case aMap:
		t, u := c.under(t).(*Map), c.under(u).(*Map)
		return c.elemsDifferDepth(x, y, t.Key, u.Key, depth) || c.elemsDifferDepth(x, y, t.Val, u.Val, depth)
	}
	return false
}

// elemsDiffer reports whether V does not compare a list, or a map, of elements of type t with one
// of u. The numbers of one that is written there are of any type.
func (c *checker) elemsDiffer(x, y syntax.Expr, t, u Type) bool {
	return c.elemsDifferDepth(x, y, t, u, 0)
}

func (c *checker) elemsDifferDepth(x, y syntax.Expr, t, u Type, depth int) bool {
	if t == nil || u == nil || identical(t, u) {
		return false
	}
	a, b := c.nature(t), c.nature(u)
	switch {
	case a == unclear || b == unclear || a >= aSum && a <= anInterface || b >= aSum && b <= anInterface:
		if !known(t) || !known(u) || !c.plain() {
			return false
		}
		if isAddress(c.under(t)) != isAddress(c.under(u)) && !c.isInterface(t) && !c.isInterface(u) {
			return true
		}
		return !c.mayHold(t, u) && !c.mayHold(u, t)
	case a <= aChar && b <= aChar:
		t, u := c.under(t), c.under(u)
		return !isWrittenList(x) && !isWrittenList(y) && t != u && t != IntLit && u != IntLit && t != FloatLit && u != FloatLit && !(t == Char && u == U8 || t == U8 && u == Char)
	case a == aNumber && b == aFlag, a == aFlag && b == aNumber:
		return !isWrittenList(x) && !isWrittenList(y)
	}
	return c.differDepth(x, y, t, u, depth+1)
}

func isWrittenList(x syntax.Expr) bool {
	switch bare(x).(type) {
	case *syntax.ArrayLit, *syntax.MapLit:
		return true
	}
	return false
}

// comparesAlone reports whether V reads the list on the right of x without a thought for the one
// on the left, of type t: both are written there, and that one has numbers or texts.
func (c *checker) comparesAlone(x *syntax.Binary, t Type) bool {
	list, ok := t.(*Array)
	if !ok || !isWrittenList(x.X) || !isWrittenList(x.Y) {
		return false
	}
	if y, ok := bare(x.Y).(*syntax.ArrayLit); ok && len(y.Elems) > 0 {
		if _, missing := y.Elems[0].(*syntax.BadExpr); missing {
			return false
		}
	}
	_, basic := c.under(list.Elem).(*Basic)
	return basic
}

// lookFor reports x, of type t, which cannot be in the list y or be a key of the map y, whose
// type is in.
func (c *checker) lookFor(x *syntax.Binary, t, in Type) {
	if t == nil || in == nil {
		return
	}
	var elem Type
	if _, ok := bare(x.Y).(*syntax.Range); ok {
		switch c.natureOf(x.X, t) {
		case aNumber, aChar, aFlag, anEnum:
		case unclear:
			if known(t) && t != Nil && isAddress(c.under(t)) {
				c.reject(x.X, "operand", "a range has numbers, and this is `"+c.fmt(t)+"`")
			}
		default:
			c.reject(x.X, "operand", "a range has numbers, and this is `"+c.fmt(settle(t))+"`")
		}
		return
	}
	switch c.natureOf(x.Y, in) {
	case unclear:
		switch u := c.base(in).(type) {
		case *Array, *Fixed:
			elem = elemOf(u)
		case *Map:
			elem = u.Key
		}
		if elem != nil {
			break
		}
		if known(in) && (isAddress(c.under(in)) || in == Nil || in == None) && c.plain() {
			c.reject(x.Y, "operand", "`"+x.Op.String()+"` needs a list, a map or a range, not `"+c.fmt(settle(in))+"`")
		}
		return
	case aList:
		elem = elemOf(c.base(in))
	case aMap:
		if m, ok := c.base(in).(*Map); ok {
			elem = m.Key
		}
	case aString:
		c.reject(x.Y, "operand", "`"+x.Op.String()+"` does not look in a string: use `.contains()`")
		return
	default:
		c.reject(x.Y, "operand", "`"+x.Op.String()+"` needs a list, a map or a range, not `"+c.fmt(settle(in))+"`")
		return
	}
	if c.furtherAway(x.X, elem, t, anywhere) {
		return
	}
	a, b := c.natureOf(x.X, t), c.nature(elem)
	bad := false
	switch {
	case a == unclear || b == unclear || a == aSum || a == anInterface || b == anInterface:
		bad = c.neverIn(x.X, t, elem)
	case b == aSum:
		bad = a <= aString && !c.assignable(elem, t) || a > aString && c.neverIn(x.X, t, elem)
	case a == aNumber && b == aNumber:
		decimal, decimals := isFloat(c.under(t)), isFloat(c.under(elem))
		bad = decimal && !decimals && !isWrittenList(x.Y) || decimals && c.isWord(t)
	case a == aNumber && b == aFlag:
		bad = isFloat(c.under(t)) || c.isWord(t)
	case a == aNumber && b == aChar:
		bad = t != IntLit && c.under(t) != U8
	case (a == aChar || a == aFlag) && b == aNumber:
		bad = !isWrittenList(x.Y)
	case a == aList && b == aList, a == aMap && b == aMap:
	default:
		bad = c.differ(x.X, x.Y, t, elem)
	}
	if bad {
		c.reject(x.X, "mismatch", "cannot look for `"+c.fmt(settle(t))+"` in `"+c.fmt(in)+"`")
	}
}

// otherStruct reports an operation of a struct that has a method for it with something else.
func (c *checker) otherStruct(x *syntax.Binary, lt, rt Type) bool {
	l, _ := lt.(*Named)
	r, _ := rt.(*Named)
	if l == nil && r == nil || lt == nil || rt == nil || c.unit.File.Translated {
		return false
	}
	a, b := c.natureOf(x.X, lt), c.natureOf(x.Y, rt)
	if a == unclear || b == unclear || a != aStruct && b != aStruct || identical(c.under(lt), c.under(rt)) {
		return false
	}
	has := func(t Type) bool {
		n, ok := c.under(t).(*Named)
		if ok = ok && known(n); ok {
			_, ok = c.ownMethod(n, x.Op.String())
		}
		return ok
	}
	of, other := lt, rt
	if a != aStruct || b == aStruct && !has(lt) {
		of, other = rt, lt
	}
	if !has(of) {
		return false
	}
	c.reject(x, "mismatch", "`"+x.Op.String()+"` of `"+c.fmt(of)+"` needs another `"+c.fmt(of)+"`, not `"+c.fmt(settle(other))+"`")
	return true
}

// withNone reports an operation with none, which only options can be compared with.
func (c *checker) withNone(x *syntax.Binary, lt, rt Type) {
	other, t := bare(x.X), lt
	if lt == None {
		other, t = bare(x.Y), rt
	}
	if x.Op != syntax.Eq && x.Op != syntax.Ne || t == None {
		c.reject(x, "operand", "`"+x.Op.String()+"` cannot be applied to `none`: an option is only compared with it by `==` and `!=`")
		return
	}
	if isA[*Fn](c.under(t)) && c.plainlyOrUnsafe() && !c.wasOption(other) {
		c.mistake(x, "mismatch", "a function is never `none`: that is only for options")
		return
	}
	switch other := other.(type) {
	case *syntax.Ident:
		if o, _ := c.local(Plain(other.Name)); o != nil && o.captured || c.wasOption(other) {
			return
		}
	case *syntax.Selector, *syntax.Index: // V does not look at a field or an element
		return
	}
	switch t := t.(type) {
	case *Result, *typeValue, *moduleRef, nil:
		return
	case *Pointer:
		if isOption(c.under(t.Elem)) {
			return
		}
	}
	if _, wrapped := unwrap(c.option(t)); !wrapped && known(t) && t != Void && !isOption(c.under(t)) {
		c.reject(x, "mismatch", "`"+c.fmt(settle(t))+"` is not an option, so it is never `none`")
	}
}

// negates reports a sign or a `~` before what does not have one.
func (c *checker) negates(x *syntax.Unary, t Type) bool {
	n := c.natureOf(x.X, t)
	switch {
	case x.Op != syntax.Minus && x.Op != syntax.Plus && x.Op != syntax.Tilde:
		return false
	case n == unclear:
		return c.signs(x, t)
	case n == aBool || n == aString:
		return false
	case n == aNumber:
		if x.Op == syntax.Tilde && isFloat(c.under(t)) {
			c.reject(x, "operand", "`~` needs an integer, not `"+c.fmt(settle(t))+"`")
			return true
		}
		return false
	case n == aFlag && x.Op == syntax.Tilde:
		return false
	}
	c.reject(x, "operand", "`"+x.Op.String()+"` needs a number, not `"+c.fmt(settle(t))+"`")
	return true
}

// steps reports `++` and `--` after what is not a number, and at the end of an argument or an
// index.
func (c *checker) steps(x *syntax.Postfix, t Type) {
	if x != c.enclosed && c.closes(x) { // V lets a `(x++)` be
		c.rule(x, Warning, "statement", "`"+x.Op.String()+"` is a statement: write it in a line of its own")
	}
	if n := c.natureOf(x.X, t); n > aString || n == aChar {
		c.reject(x, "operand", "`"+x.Op.String()+"` needs a number, not `"+c.fmt(settle(t))+"`")
	}
}

// mixesAnd reports `a && b || c`: V wants to know which goes first.
func (c *checker) mixesAnd(chain []*syntax.Binary) {
	if chain[0].Op != syntax.OrOr {
		return
	}
	b := chain[0]
	if and, ok := b.X.(*syntax.Binary); ok && and.Op == syntax.AndAnd {
		at := b.X.End() + strings.Index(c.unit.File.Src[b.X.End():b.Y.Pos()], "||")
		c.reject(syntax.Span{P: int32(at), E: int32(at + 2)}, "ambiguous", "put `&&` in parentheses: `(a && b) || c`")
	}
}

// neverIs reports whether x, of type t, cannot be e, of type u, one of the elements in
// `x in [e]`.
func (c *checker) neverIs(x, e syntax.Expr, t, u Type) bool {
	if t == nil || u == nil || t == u {
		return false
	}
	a, b := c.natureOf(x, t), c.natureOf(e, u)
	switch {
	case (a == aSum || a == anInterface) && c.mayHold(t, settle(u)): // V converts each element to the type on the left
		return false
	case a == unclear || b == unclear || a == aSum || b == aSum || a == anInterface || b == anInterface || a == aList || a == aMap:
		return c.neverIn(x, t, settle(u))
	case a == aNumber && b == aNumber:
		return u == FloatLit && !isFloat(c.under(t)) || u == Rune && isFloat(c.under(t))
	}
	return c.differ(x, e, t, u)
}

// digits is how many characters the shortest number that needs more than 63 bits has.
const digits = 18

// tooLong reports a number that needs more than 64 bits. One that is converted is left to its
// conversion.
func (c *checker) tooLong(x *syntax.Lit) {
	if x == c.converted {
		return
	}
	if _, huge, ok := integerOf(x.Text); ok && huge {
		c.reject(x, "overflow", "`"+x.Text+"` needs more than 64 bits")
	}
}

// tooLow reports the number x if it is lower than those of 64 bits.
func (c *checker) tooLow(x *syntax.Unary) {
	lit, ok := bare(x.X).(*syntax.Lit)
	if !ok || len(lit.Text) < digits || lit == c.converted {
		return
	}
	if w, ok := writtenIn(x); ok && !w.huge && w.n > 1<<63 {
		c.reject(x, "overflow", "`"+c.source(x)+"` does not fit in an `int`: the lowest is "+strconv.FormatInt(-1<<63, 10))
	}
}

// tooHigh reports x, which a variable or a constant takes its type from, if it does not fit in it.
func (c *checker) tooHigh(x syntax.Expr) {
	lit, ok := bare(x).(*syntax.Lit)
	if !ok || lit.Kind != syntax.Number || len(lit.Text) < digits {
		return
	}
	if n, huge, ok := integerOf(lit.Text); ok && !huge && n > 1<<63-1 {
		c.reject(x, "overflow", "`"+lit.Text+"` does not fit in an `int`: convert it, as in `u64("+lit.Text+")`")
	}
}

func (c *checker) source(n syntax.Node) string { return c.unit.File.Src[n.Pos():n.End()] }

// use tells what a number is written for: V is not equally strict everywhere.
type use uint8

const (
	toConvert use = iota
	toAssign
	toOperate // as in `a += 300`
	toList
	toPass // to a function, or to a field
	toShift
	toReturn
)

// inRange reports the number x, which is for something of type t, if it does not fit there.
func (c *checker) inRange(x syntax.Expr, t Type, as use) {
	if c.outside(x, t) {
		return
	}
	b, ok := c.under(t).(*Basic)
	if !ok || b.num != signed && b.num != unsigned || b.bits == 0 {
		return
	}
	w, ok := writtenIn(x)
	if !ok {
		return
	}
	if w.minus && w.n > 0 && b.num == unsigned && b != Rune && b != Char && as != toConvert && as != toList && as != toReturn {
		c.reject(x, "overflow", "a `"+c.fmt(t)+"` cannot be negative")
		return
	}
	strict := b.ofWidth() // V looks at these everywhere
	if as == toPass && !strict {
		c.passedOver(x, t, w)
		return
	}
	if b.bits > 64 && as == toConvert {
		c.wide(x, t, b, w)
		return
	}
	if strict {
		as = toConvert
	}
	if w.huge && as != toConvert || b.bits > 64 || (as == toAssign || as == toReturn) && b.num == signed || as == toShift || b == Rune || b == Char || b == Usize || b == Isize {
		return
	}
	low, high := uint64(0), uint64(1)<<(b.bits-1)<<1-1
	if as == toList {
		if b.bits == 64 {
			return
		}
		low = 1 << (b.bits - 1)
	} else if b.num == signed {
		low, high = 1<<(b.bits-1), high>>1
	} else if w.minus { // V only looks at how many bits it needs
		low = high
	}
	if !w.huge && (w.minus && w.n <= low || !w.minus && w.n <= high) {
		return
	}
	c.reject(x, "overflow", "`"+c.source(x)+"` does not fit in `"+c.fmt(t)+"`, which goes "+reach(b.bits, b.num == signed))
}

// wide reports the number x, whose digits are in w, if it does not fit in t, which is b and has more than 64 bits.
func (c *checker) wide(x syntax.Expr, t Type, b *Basic, w written) {
	n, ok := new(big.Int).SetString(strings.ReplaceAll(w.lit.Text, "_", ""), 0)
	if !ok {
		return
	}
	bits := uint(b.bits)
	if b.num == signed {
		bits--
	}
	high := new(big.Int).Lsh(big.NewInt(1), bits)
	if w.minus && n.Cmp(high) > 0 || !w.minus && n.Cmp(high) >= 0 {
		c.reject(x, "overflow", "`"+c.source(x)+"` does not fit in `"+c.fmt(t)+"`, which has "+strconv.Itoa(b.bits)+" bits")
	}
}

// passedOver warns of the number x, whose digits are in w, if it is given to a parameter or a field
// of type t and is not in its range. V does not look at those of an alias.
func (c *checker) passedOver(x syntax.Expr, t Type, w written) {
	b, ok := t.(*Basic)
	if !ok || b == Char || w.huge || b.bits > 64 {
		return
	}
	bits, sign := b.bits, b.num == signed || b == Rune
	if b == Usize || b == Isize {
		bits = 64
	}
	high := uint64(1)<<(bits-1)<<1 - 1
	if sign {
		high >>= 1
	}
	if w.minus && w.n > high+1 || !w.minus && w.n > high {
		if !c.unlimitedBody() {
			c.rule(x, Warning, "range", "`"+c.source(x)+"` is not in the range of `"+c.fmt(t)+"`, which goes "+reach(bits, sign))
		}
	}
}

// fitsIn reports the number x that is assigned, as assign says it, if it does not fit in t.
func (c *checker) fitsIn(x syntax.Expr, t Type, what string) {
	switch what {
	case "assignment", "field default":
		c.inRange(x, t, toAssign)
	case "element":
		c.inRange(x, t, toList)
	case "initial value", "value", "key":
		c.outside(x, t)
	}
}

// changes reports `l op= r` when what l is, of type lt, cannot be changed so with something of
// type rt.
func (c *checker) changes(s *syntax.AssignStmt, l, r syntax.Expr, lt, rt Type) {
	if lt == nil || rt == nil || c.unit.File.Translated {
		return
	}
	a, b := c.natureOf(l, lt), c.natureOf(r, rt)
	if a == unclear || b == unclear {
		c.changesAddress(s, l, r, lt, rt)
		return
	}
	if _, name := bare(l).(*syntax.Ident); name && a == aSum { // V may know what it holds
		return
	}
	op := s.Op - syntax.PlusAssign + syntax.Plus
	switch s.Op {
	case syntax.AndAssign:
		op = syntax.AndAnd
	case syntax.OrAssign:
		op = syntax.OrOr
	}
	if n, ok := lt.(*Named); ok {
		if (a != aStruct || c.isAlias(n)) && c.compares(n, op) || a >= aBool && a <= aString && identical(lt, rt) && op <= syntax.Percent {
			return // V lets the same alias be on both sides
		}
	}
	numbers := a == aNumber && b == aNumber
	decimal, decimals := numbers && isFloat(c.under(lt)), numbers && isFloat(c.under(rt))
	good := false
	switch op {
	case syntax.AndAnd, syntax.OrOr:
		good = a == aBool && b == aBool
	case syntax.Amp, syntax.Pipe, syntax.Caret, syntax.Shl, syntax.Shr, syntax.UShr:
		good = numbers && !decimal && !decimals ||
			a == aFlag && (b == aFlag && identical(c.under(lt), c.under(rt)) || b == aNumber && !isFloat(c.under(rt)) && !c.isWord(rt))
	case syntax.Percent:
		if decimal {
			c.reject(s, "operand", "`%=` only takes integers: use `math.fmod()`")
			return
		}
		good = numbers && !decimals
	case syntax.Plus:
		good = a == aString && (b == aString || b == aChar || c.under(rt) == Rune)
		fallthrough
	default:
		good = good || numbers && (decimal && !c.isWord(rt) || !decimal && !decimals)
	}
	if a == aStruct {
		n, ok := c.under(lt).(*Named)
		if !ok || !known(n) {
			return
		}
		_, ok = c.ownMethod(n, op.String())
		good = ok && identical(n, c.under(rt))
	}
	if !good {
		c.reject(r, "mismatch", "`"+s.Op.String()+"` cannot be applied to `"+c.fmt(settle(lt))+"` and `"+c.fmt(settle(rt))+"`")
		return
	}
	if rt == IntLit && a == aNumber {
		as := toOperate
		if op == syntax.Shl || op == syntax.Shr || op == syntax.UShr {
			as = toShift
		}
		c.inRange(r, lt, as)
	}
}

// cast reports x, of type from, if it cannot be converted to the type to.
func (c *checker) cast(x syntax.Expr, to, from Type) {
	if to == nil || from == nil || c.unit.File.Translated {
		return
	}
	if from == None {
		if n, ok := to.(*Named); known(to) && !isOption(c.under(to)) && !c.isIError(c.under(deref(to))) && !(ok && (n.foreign() || c.isAlias(n) && x != bare(x))) {
			c.reject(x, "cast", "only an option can be `none`: use `?"+c.fmt(to)+"(none)`")
		}
		return
	}
	cannot := func(why string) {
		c.reject(x, "cast", "`"+c.fmt(settle(from))+"` cannot be cast to `"+c.fmt(to)+"`"+why)
	}
	if f, ok := c.under(from).(*Fixed); ok {
		if t, both := c.under(to).(*Fixed); both && t.Packed != f.Packed || f.Packed && isA[*Array](c.under(to)) {
			cannot(": the elements of a packed array share their bytes")
			return
		}
	}
	alias := false
	if n, ok := to.(*Named); ok {
		alias = c.isAlias(n)
	}
	if f, t := c.under(from), c.under(to); isFloat(f) && packed(t) || isFloat(t) && packed(f) {
		_, of := numeric(f)
		_, into := numeric(t)
		if max(of, into) > 64 {
			cannot(": V only does it with integers of 64 bits or less, and `i128` and `u128`")
			return
		}
	}
	a, b := c.natureOf(x, from), c.nature(to)
	if c.plain() && known(from) && isAddress(c.under(to)) {
		if isOption(from) && !(alias && isOption(pointed(c.under(to)))) { // the address of an option
			cannot(": unwrap it first, for example with `or {}`")
			return
		}
		if a == aMap {
			if p, ok := to.(*Pointer); ok {
				if c.isSum(p.Elem) { // badPointee looks at its types
					return
				}
				if n, ok := p.Elem.(*Named); ok && c.isAlias(n) {
					c.rule(x, Error, "cast", "a map is a value, and `"+c.fmt(to)+"` a reference: use `"+c.fmt(n)+"(...)`, and `&` on the variable that keeps it")
					return
				}
			}
			cannot("")
			return
		}
	}
	if a == unclear {
		u := c.under(from)
		_, pointer := u.(*Pointer)
		pointer = pointer || u == Voidptr || u == Byteptr || u == Charptr
		switch {
		case b != unclear && b != aSum && (!alias || c.plainlyOrUnsafe()) && isOption(from) && known(from):
			cannot(": unwrap it first, for example with `or {}`")
		case u == Voidptr && c.under(to) == String && !c.isReference(x):
			cannot(": use `cstring_to_vstring` in an `unsafe` block")
		case pointer && isA[*Map](c.under(to)) && (!c.isReference(x) || isA[*syntax.Unsafe](x)) && c.plainlyOrUnsafe():
			cannot("")
		case pointer && c.under(to) == String && !c.isReference(x):
			cannot(": use `.vstring()`")
		case pointer && c.under(to) == Bool && (!c.isReference(x) || isA[*syntax.Unsafe](x)) && c.safely():
			cannot(": compare it, as in `p != unsafe { nil }`")
		}
		return
	}
	bad, why := false, ""
	switch b {
	case aNumber:
		if c.under(to) == Rune {
			bad = a == aThread
			break
		} else if c.isWord(to) {
			break
		}
		_, fixed := c.under(from).(*Fixed)
		bad = a == aList && !fixed || a == aFn || a == aSum || a == aThread
		if a == aSum {
			why = ": use `as`"
		}
	case aBool:
		if bad = a != aBool && c.unsafe == 0; bad && a == aNumber {
			why = ": compare it, as in `n != 0`"
		}
	case aString:
		switch a {
		case aNumber:
			bad = alias || !c.isWord(from) || c.under(from) == Rune
		case aBool, aMap, anEnum, aFlag, aFn, aSum, aThread:
			bad = true
		case aList, anInterface: // V takes them, and prints what is in the memory after them
			bad = true
		case aChar, aChan:
			bad = alias
		}
		if a == aList && elemOf(c.under(from)) == U8 {
			bad, why = true, ": use `.bytestr()`"
		} else if a <= anInterface {
			why = ": use `.str()`"
		}
	case aList, aMap:
		if a == aList && b == aList || a == aMap && b == aMap {
			bad = !isWrittenList(x) && (c.differ(x, x, to, from) && !c.fills(to, from) || c.narrowsElems(to, from) || c.turnsFixed(to, from))
			break
		}
		if isA[*syntax.Lit](bare(x)) || isA[*syntax.StringLit](bare(x)) || a == aNumber && c.plainlyOrUnsafe() {
			bad = true
		}
		bad = bad || (a == aMap && b == aList || a == aList && b == aMap) && !isWrittenList(x)
	case anEnum, aFlag:
		if a == aNumber && c.unsafe == 0 {
			c.reject(x, "cast", "a number can only be cast to `"+c.fmt(to)+"` inside `unsafe {}`")
			return
		}
		if bad = a == aString; a == aNumber {
			c.isNumberOf(x, to)
		}
	}
	if bad {
		cannot(why)
	}
}

// narrowsElems reports whether to and from are lists, and the elements of from can be of other types than the one of to, or nothing.
func (c *checker) narrowsElems(to, from Type) bool {
	a, b := elemOf(c.under(to)), elemOf(c.under(from))
	if a == nil || b == nil || !known(a) || !known(b) || identical(c.under(a), c.under(b)) {
		return false
	}
	if isOption(c.under(a)) != isOption(c.under(b)) {
		return true
	}
	n := c.nature(a)
	return (c.isSum(b) || c.isInterface(b)) && n != unclear && n != aSum && n != anInterface || (c.isSum(b) || c.isInterface(b)) && isAddress(c.under(a))
}

// turnsFixed reports whether the lists or the maps to and from have lists inside, and only one of them keeps those in its place,
// with a fixed length. V goes from one to the other for a list alone.
func (c *checker) turnsFixed(to, from Type) bool {
	inside := func(t Type) Type {
		if m, ok := c.under(t).(*Map); ok {
			return m.Val
		}
		return elemOf(c.under(t))
	}
	a, b := inside(to), inside(from)
	for range maxLevels { // type Tree = []Tree
		if a == nil || b == nil {
			break
		}
		_, fixed := c.under(a).(*Fixed)
		_, too := c.under(b).(*Fixed)
		if fixed != too && c.nature(a) == aList && c.nature(b) == aList {
			return true
		}
		a, b = inside(a), inside(b)
	}
	return false
}

// castOption reports x, of type from, if it cannot be converted to the option to. V is less strict
// here than with what the option has.
func (c *checker) castOption(x syntax.Expr, to *Option, from Type) {
	if from == nil || from == None || !known(to.Elem) || !known(from) || c.unit.File.Translated {
		return
	}
	if c.furtherAway(x, to.Elem, from, casted) {
		return
	}
	a, b, bad := c.natureOf(x, from), c.nature(to.Elem), false
	if o, ok := from.(*Option); ok && c.mayBeNone(x) { // each branch is converted
		from = o.Elem
		a = c.nature(from)
	}
	if o, ok := from.(*Option); ok {
		if n, ok := c.under(to.Elem).(*Named); ok && b == aSum && c.hasVariant(n, from) {
			return
		}
		a = c.nature(o.Elem)
		bad = b != unclear && a != unclear && !identical(c.under(to.Elem), c.under(o.Elem)) && !(a == aNumber && (b == aNumber || b == aBool || b == aFlag))
		if isA[*Pointer](c.under(to.Elem)) && !isAddress(c.under(o.Elem)) && c.plainlyOrUnsafe() {
			bad = true
		}
	} else {
		switch b {
		case aNumber:
			bad = a == aString
		case aString, aStruct:
			bad = a == aNumber
		case aSum:
			c.cast(x, to.Elem, from)
		case aList, aMap:
			if a == aList || a == aMap {
				c.cast(x, to.Elem, from)
			}
		}
	}
	if bad {
		c.reject(x, "cast", "`"+c.fmt(settle(from))+"` cannot be cast to `"+c.fmt(to)+"`")
	}
}

// closes reports whether the next thing in the code after x is the end of a pair of brackets.
func (c *checker) closes(x syntax.Expr) bool {
	src := c.unit.File.Src
	for i := x.End(); i < len(src); i++ {
		switch src[i] {
		case ' ', '\t', '\n', '\r':
		case ')', ']':
			return true
		default:
			return false
		}
	}
	return false
}

// fills reports whether V copies a list of type from into one of the fixed length of to.
func (c *checker) fills(to, from Type) bool {
	t, ok := c.under(to).(*Fixed)
	f, list := c.under(from).(*Array)
	return ok && list && identical(c.under(t.Elem), c.under(f.Elem))
}
