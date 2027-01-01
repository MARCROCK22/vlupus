package sema

import (
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// strays reports whether V does not take a value of type from where one of type to is expected,
// although assignable, which looks at less, says that it does: numbers, enums, and lists and
// maps of them.
func (c *checker) strays(to, from Type) bool { return c.strayDepth(to, from, 0) }

func (c *checker) strayDepth(to, from Type, depth int) bool {
	if to == nil || from == nil || to == from || depth > 8 { // as `type A = []A`
		return false
	}
	to, _ = unwrap(c.under(to))
	from, _ = unwrap(c.under(from))
	fu := c.under(from)
	switch t := c.under(to).(type) {
	case *Basic:
		if t.num == notNumber {
			return false
		}
		switch f := fu.(type) {
		case *Basic:
			switch {
			case f == t || f == IntLit || f == FloatLit:
				return false
			case t == Char:
				return f != U8 && isNumber(f)
			case f == Char:
				return true
			case isFloat(t):
				return c.isWord(f) && f != Uint
			}
		case *Named:
			n := c.nature(f)
			return n == anEnum || n == aFlag
		}
	case *Named:
		if f, ok := fu.(*Basic); ok && c.nature(t) == aFlag {
			return isFloat(f) || f == Char || c.isWord(f) && f != Uint
		}
	case *Array:
		e := elemOf(fu)
		return e != nil && c.laidOut(t.Elem, e, true, depth)
	case *Fixed:
		e := elemOf(fu)
		return e != nil && c.laidOut(t.Elem, e, false, depth)
	case *Chan:
		f, ok := fu.(*Chan)
		return ok && c.laidOut(t.Elem, f.Elem, false, depth)
	case *Map:
		f, ok := fu.(*Map)
		return ok && (c.laidOut(t.Key, f.Key, false, depth) || c.laidOut(t.Val, f.Val, false, depth))
	}
	return false
}

// laidOut reports whether a list, or a map, of from cannot be one of to, because what is in it is
// not stored the same way. boxes tells that V makes interfaces and sum types of its elements.
func (c *checker) laidOut(to, from Type, boxes bool, depth int) bool {
	t, f := c.under(to), c.under(from)
	if !known(t) || !known(f) || identical(t, f) {
		return false
	}
	if c.strayDepth(t, f, depth+1) {
		return true
	}
	if isNumber(t) && isNumber(f) {
		return t != IntLit && t != FloatLit && f != IntLit && f != FloatLit && !(t == Char && f == U8)
	}
	switch t := t.(type) {
	case *Option:
		return !isOption(f)
	case *Array:
		_, fixed := f.(*Fixed)
		return fixed
	case *Fixed:
		_, list := f.(*Array)
		return list
	case *Named:
		if n := c.nature(t); !boxes && (n == aSum || n == anInterface) {
			m := c.nature(f)
			return m != unclear && m != n
		}
	}
	return false
}

// appends reports whether V takes a value of type from, which assignable lets go into a list of
// elem, alone or as more elements of it: those are not converted from one integer to another.
func (c *checker) appends(elem, from Type) bool {
	if c.under(elem) == Voidptr && known(from) && c.plain() {
		list, ok := c.under(from).(*Array)
		return c.mayHold(elem, from) || ok && c.mayHold(elem, list.Elem)
	}
	if c.assignable(elem, from) {
		return !c.strays(elem, from)
	}
	switch l := c.under(from).(type) {
	case *Fixed:
		return false
	case *Array:
		t, f := c.under(elem), c.under(l.Elem)
		if isNumber(t) && isNumber(f) && !isFloat(t) && !isFloat(f) && t != Char && f != Char {
			return t == f
		}
		return !c.strays(elem, l.Elem)
	}
	return true
}

// isTypeless reports whether x is a list or a map that takes the type of what it goes into.
func isTypeless(x syntax.Expr) bool {
	switch x := bare(x).(type) {
	case *syntax.ArrayLit, *syntax.MapLit:
		return true
	case *syntax.Unary:
		return x.Op == syntax.Amp && isTypeless(x.X)
	}
	return false
}

// rank orders the integers as V does to tell which one holds both of two.
func rank(t Type) int {
	switch t {
	case I8:
		return 5
	case I16:
		return 6
	case I32:
		return 7
	case Int:
		return 8
	case I64:
		return 9
	case Isize:
		return 10
	case U8:
		return 11
	case U16:
		return 12
	case U32:
		return 13
	case U64:
		return 14
	case Uint, Usize:
		return 15
	case Rune:
		return 22
	}
	return 0
}

// widens reports whether V turns a number of type from into one of type to by itself in an
// argument.
func widens(to, from Type) bool {
	if from == F32 && to == F64 {
		return true
	}
	if isFloat(to) {
		return from != I64 && from != U64 && from != Uint && from != F64
	}
	a, b := rank(from), rank(to)
	if a == 0 || b == 0 {
		return holdsBits(to, from)
	}
	low, high := min(a, b), max(a, b)
	switch {
	case low >= 11:
		return b == high
	case high <= 10 || high == 22:
		if low == 9 {
			return b == low
		}
		return b == high
	case high == 11:
		return b == low && low > 5
	case high == 12:
		return b == low && low > 6
	case high == 13:
		return b == low && low > 8
	case high == 14:
		return b == low && low >= 9
	}
	return b == low && low >= 10
}

// holdsBits is widens for the integers that are named by their width, like u24, and those of 128 bits.
func holdsBits(to, from Type) bool {
	t, ok := to.(*Basic)
	f, ok2 := from.(*Basic)
	if !ok || !ok2 || t.num != signed && t.num != unsigned || f.num != signed && f.num != unsigned {
		return true
	}
	plus := func(b *Basic) bool { return b.num != signed && b != Rune } // V takes a rune for an i32
	switch wide := t == I128 || t == U128; {
	case t == Rune && (f == I128 || f == U128), t == U128 && f == I128:
		return true
	case wide && rank(f) != 0 && !plus(f), plus(t) && !plus(f):
		return false // V turns an i7 into an i128, and not an i8
	case plus(f) && !plus(t):
		return t.bits > f.bits
	}
	return t.bits >= f.bits
}

// converts reports whether V takes x, of type from, which assignable says can go where one of type
// to is expected.
func (c *checker) converts(x syntax.Expr, to, from Type, what string) bool {
	if c.unit.File.Translated || isTypeless(x) {
		return true
	}
	if what == "return value" {
		t, _ := unwrap(c.under(to))
		if f := c.under(from); isFloat(c.under(t)) && isNumber(f) {
			return f != I64 && f != U64 && f != Char
		}
	}
	return !c.strays(to, from) && c.keepsNumber(x, to, from, what)
}

// keepsNumber reports whether V takes the number x, of type from, where one of type to goes by what: it
// does not turn an integer into a decimal in an assignment, unless it is an `int` for an `f64`,
// nor one alias into another type of numbers in a field.
func (c *checker) keepsNumber(x syntax.Expr, to, from Type, what string) bool {
	t, ok := c.under(to).(*Basic)
	f, ok2 := c.under(from).(*Basic)
	if !ok || !ok2 || t == f || !isNumber(t) || !isNumber(f) || f == IntLit || f == FloatLit {
		return !ok || t != Char || from != IntLit || isPlainInt(x)
	}
	switch {
	case what == "assignment" && isFloat(t) && !isFloat(f) && (t != F64 || f != Int):
		_, constant := c.constInt(x)
		switch x.(type) {
		case *syntax.Call, *syntax.Binary:
			constant = false
		}
		return constant || isWrapped(x)
	case what == "`or` value":
		_, alias := from.(*Named)
		return isFloat(f) || alias || to != F32 && to != F64
	case strings.HasPrefix(what, "field `"):
		_, alias := from.(*Named)
		return !alias || t == Rune || t == Char || t == Usize || t == Isize
	}
	return true
}

// mayLose reports whether V does not take x, a number of type from, for a parameter of type to,
// since it may not fit.
func (c *checker) mayLose(x syntax.Expr, to, from Type) bool {
	if c.unit.Module == "builtin" {
		return false
	}
	whole := x
	t, ok := c.under(to).(*Basic)
	f, ok2 := c.under(from).(*Basic)
	if !ok || !ok2 || t == f || t.num == notNumber || f.num == notNumber || f == FloatLit || isWrapped(x) {
		return false
	}
	if f == IntLit {
		if t.num != unsigned || t == Rune {
			return false
		}
		if u, ok := x.(*syntax.Unary); ok { // -1 is told by inRange
			x = u.X
		}
		if _, isLit := x.(*syntax.Lit); isLit {
			return false
		}
		n, ok := c.constInt(whole)
		return ok && n < 0
	}
	switch {
	case t == U8 && f == Rune || t == Rune && f == U8, t == Int && f == I32, t == I32 && f == Int:
		return false
	case widens(t, f):
		return false
	}
	switch x := x.(type) {
	case *syntax.Lit:
		return x.Kind != syntax.Rune
	case *syntax.Ident:
		if o, _ := c.local(Plain(x.Name)); o != nil && o.count {
			return false
		}
	}
	if f != Int {
		return true
	}
	if call, ok := x.(*syntax.Call); ok && len(call.Args) == 1 {
		if _, written := call.Args[0].X.(*syntax.Lit); written {
			return false
		}
	}
	n, constant := c.constInt(x)
	return !constant || n < 0 && t.num == unsigned && t != Rune
}

// anyInt reports whether the method called name is one of those of the lists that take any
// integer, for a position or for an element to look for.
func anyInt(name string) bool {
	switch name[strings.LastIndexByte(name, '.')+1:] {
	case "insert", "delete", "contains", "index", "last_index":
		return true
	}
	return false
}

// isPlainInt reports whether x is a number as it is written, the only one that V turns into a
// `char`.
func isPlainInt(x syntax.Expr) bool {
	switch x.(type) {
	case *syntax.Lit, *syntax.Unsafe:
		return true
	}
	return false
}

// isWrapped reports whether x is of another expression, or of several, that V does not look at
// to tell whether a number fits.
func isWrapped(x syntax.Expr) bool {
	switch x.(type) {
	case *syntax.Paren, *syntax.If, *syntax.Match, *syntax.Lock:
		return true
	}
	return false
}
