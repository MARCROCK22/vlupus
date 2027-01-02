package sema

import (
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has when a value that holds others, such as a list, a map, a reference or a function,
// can stand for one that holds others of another type. V converts nothing there: a `[]u8` is not a
// `[]int`, although a `u8` is given for an `int` without more.

// holder is what holds the type that is compared.
type holder uint8

const (
	inList   holder = iota // V gives a list of what implements an interface for one of the interface
	inside                 // of a map, a list of fixed length, a channel or a thread
	byRef                  // of a reference
	asResult               // of a function
	asParam                // the same
)

// held reports whether V takes what holds values of type from for what holds values of type to. It
// answers yes when it cannot tell.
func (c *checker) held(to, from Type, how holder) bool {
	if to == nil || from == nil || !known(to) || !known(from) || identical(to, from) {
		return true
	}
	a, b := c.under(to), c.under(from)
	if from != IntLit && from != FloatLit && c.unmixable(to, from) {
		return !c.plain()
	}
	if a == nil || b == nil || isInline(a) && isInline(b) || identical(a, b) {
		return true
	}
	if isForeign(a) || isForeign(b) {
		return c.assignableDepth(to, from, 1)
	}
	switch b { // what a literal has until it gets a type
	case IntLit, FloatLit, Nil, None, Void:
		return true
	}
	if c.holding == maxLevels/2 { // a type that holds itself, and twice as much to look at each time
		return true
	}
	c.holding++
	ok := c.keeps(a, b, from, how)
	c.holding--
	return ok
}

// keeps is held for a and b, two types that are not the same. from is what b was called.
func (c *checker) keeps(a, b, from Type, how holder) bool {
	switch a := a.(type) {
	case *Basic:
		switch b := b.(type) {
		case *Basic:
			return heldBasic(a, b, how)
		case *Pointer:
			switch a {
			case Voidptr:
				return true
			case Byteptr, Charptr:
				return c.sameAddress(a, b, how)
			}
			return a == Void || a == Nil
		case *Fn:
			return a == Voidptr && how <= inside
		}
		return a == Void || a == Nil
	case *Pointer:
		switch b := b.(type) {
		case *Basic:
			return b == Voidptr && how != asResult || (b == Byteptr || b == Charptr) && c.sameAddress(b, a, how)
		case *Pointer:
			if how != byRef && !isVoid(a.Elem) && !isVoid(b.Elem) {
				return c.held(a.Elem, b.Elem, max(how, inside)) || how <= inside && byteLike(c.under(a.Elem)) && byteLike(c.under(b.Elem))
			}
			return c.refers(a, b)
		}
		return false
	case *Array:
		switch b := b.(type) {
		case *Array:
			if how >= asResult {
				return c.held(a.Elem, b.Elem, inside)
			}
			return c.held(a.Elem, b.Elem, inList)
		case *Named: // the untyped one of builtin
			return b.Pkg == c.w.Builtin.Key && b.Name == "array"
		}
		return how == byRef && elemOf(b) != nil && c.held(a.Elem, elemOf(b), inside)
	case *Fixed:
		b, ok := b.(*Fixed)
		return ok && a.Packed == b.Packed && (a.Len == b.Len || a.Len < 0 || b.Len < 0) && c.held(a.Elem, b.Elem, inside)
	case *Map:
		b, ok := b.(*Map)
		return ok && c.held(a.Key, b.Key, inside) && c.held(a.Val, b.Val, inside)
	case *Chan:
		b, ok := b.(*Chan)
		return ok && c.held(a.Elem, b.Elem, inside)
	case *Thread:
		b, ok := b.(*Thread)
		return ok && isVoid(a.Elem) == isVoid(b.Elem) && c.held(a.Elem, b.Elem, inside)
	case *Option:
		b, ok := b.(*Option)
		return ok && isVoid(a.Elem) == isVoid(b.Elem) && (isVoid(a.Elem) || c.held(a.Elem, b.Elem, inside))
	case *Result:
		b, ok := b.(*Result)
		return ok && isVoid(a.Elem) == isVoid(b.Elem) && (isVoid(a.Elem) || c.held(a.Elem, b.Elem, inside))
	case *Fn:
		b, ok := b.(*Fn)
		return ok && c.serves(a, b)
	case *Named:
		return c.heldNamed(a, b, from, how)
	}
	return true
}

func isForeign(t Type) bool {
	n, ok := t.(*Named)
	return ok && n.foreign()
}

func (c *checker) heldNamed(a *Named, b, from Type, how holder) bool {
	o := c.w.decl(c.pkg, a)
	if o == nil || o.Unsure {
		return true
	}
	n, named := b.(*Named)
	switch o.Kind {
	case InterfaceObj:
		switch {
		case o.Pkg == c.w.Builtin && o.Name != "IError":
			return true
		case how >= asResult, how == inside && !c.isKind(b, InterfaceObj):
			return false
		case b == Voidptr || c.isSum(b):
			in := c.w.info(o)
			return len(in.methods)+len(in.fields)+len(in.embeds) == 0
		}
		return c.implements(a, o, from)
	case SumObj:
		if how == inList {
			return c.sumTakes(a, o, b, from, 0)
		}
	case StructObj, EnumObj:
	default:
		return true
	}
	return named && c.w.decl(c.pkg, n) == o && !c.otherArgs(a, n)
}

// sumTakes reports whether a list of values of type from can be one of the sum type n. Any number
// is the one that n has.
func (c *checker) sumTakes(n *Named, o *Object, b, from Type, level int) bool {
	args := typeArgs(o.TypeParams(), n.Args)
	for _, v := range c.w.info(o).variants {
		v = subst(v, args)
		if isNumber(b) && isNumber(c.under(v)) && (!isFloat(b) || isFloat(c.under(v))) || c.held(v, from, inside) {
			return true
		}
		if inner, ok := c.under(v).(*Named); ok && level < maxLevels {
			if io := c.w.decl(c.pkg, inner); io != nil && io.Kind == SumObj && c.sumTakes(inner, io, b, from, level+1) {
				return true
			}
		}
	}
	return false
}

// sizes groups the numbers that a reference does not tell apart.
var sizes = map[*Basic]int{Int: 1, Isize: 1, Usize: 1, I8: 2, U8: 2, Char: 2, I16: 3, U16: 3, I32: 4, U32: 4, Rune: 4, I64: 5, U64: 5}

// heldBasic is held for two of the types of the language that are not the same.
func heldBasic(a, b *Basic, how holder) bool {
	address := func(t *Basic) bool { return t == Voidptr || t == Byteptr || t == Charptr }
	switch {
	case a == Void || a == Nil || a == None || a == IntLit || a == FloatLit:
		return true
	case address(a):
		return address(b) && (how < asResult || a == Voidptr || b == Voidptr && how == asParam)
	case how == byRef:
		return sizes[a] != 0 && sizes[a] == sizes[b] && (a != I8 || b != Char)
	case how == asResult && (a == Int && b == I64 || a == I64 && b == Int):
		return true
	case how >= asResult && (a == U32 && b == Rune || a == Rune && b == U32):
		return true
	}
	return a == Char && b == U8 && how < byRef
}

// refers reports whether a reference to what b does can be one to what a does.
func (c *checker) refers(a, b *Pointer) bool {
	if isVoid(a.Elem) || isVoid(b.Elem) || c.under(b.Elem) == Voidptr {
		return true
	}
	if c.isPtr(a.Elem) != c.isPtr(b.Elem) {
		return c.assignableDepth(a.Elem, b.Elem, 1)
	}
	return c.readsAs(a, b, false) || c.held(a.Elem, b.Elem, byRef) || byteLike(c.under(a.Elem)) && byteLike(c.under(b.Elem))
}

// sameAddress reports whether a, which is `byteptr` or `charptr`, is the same as the pointer p.
func (c *checker) sameAddress(a *Basic, p *Pointer, how holder) bool {
	switch u := c.under(p.Elem); u {
	case U8:
		return a == Byteptr || how < asResult
	case I8:
		return a == Byteptr && how < asResult
	case Char:
		return a == Charptr || how < asResult
	case Void:
		return true
	default:
		return !isNominal(u)
	}
}

func (c *checker) isPtr(t Type) bool {
	u := c.under(t)
	_, ok := u.(*Pointer)
	return ok || u == Byteptr || u == Charptr
}

// serves reports whether the function f can be where one like t is expected.
func (c *checker) serves(t, f *Fn) bool {
	if t.by != nil {
		t = t.by
	}
	if len(t.Params) != len(f.Params) || t.Variadic != f.Variadic {
		return false
	}
	open := t.Ret == nil || f.Ret == nil // a function with type parameters tells no more
	for i, p := range f.Params {
		if !c.stood(t.Params[i], p) {
			return false
		}
		open = open || !known(t.Params[i].Type) || !known(p.Type)
	}
	if open {
		return true
	}
	if isVoid(t.Ret) || isVoid(f.Ret) {
		return isVoid(t.Ret) == isVoid(f.Ret)
	}
	return c.held(t.Ret, f.Ret, asResult)
}

// stood reports whether what is given for want can be given for p, the same parameter of another
// function.
func (c *checker) stood(want, p Param) bool {
	if !known(want.Type) || !known(p.Type) {
		return true
	}
	a, b := want.Type, p.Type
	if (want.Kind == syntax.KwShared) != (p.Kind == syntax.KwShared) {
		return false
	}
	if want.Mut && c.isPtr(a) || p.Mut && c.isPtr(b) {
		return !c.takesOther(p, want)
	}
	if want.Mut {
		a = &Pointer{a}
	}
	if p.Mut {
		b = &Pointer{b}
	}
	return c.isKind(a, EnumObj) && c.isKind(b, EnumObj) || c.unmixable(a, b) || c.held(a, b, asParam)
}

func (c *checker) isKind(t Type, k Kind) bool {
	n, ok := c.under(t).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	return o != nil && o.Kind == k
}

// adapts reports whether V takes x, a function of type from, for one of type t, although serves
// does not: it lets a literal leave out the last parameters and the error that it never gives.
func (c *checker) adapts(x syntax.Expr, t *Fn, from Type, what string) bool {
	x = bare(x)
	f, ok := c.under(from).(*Fn)
	if !ok {
		return false
	}
	if t.by != nil {
		t = t.by
	}
	field := strings.HasPrefix(what, "field `")
	named, method := false, false
	switch x := x.(type) {
	case *syntax.Lambda: // V does not look at what it takes nor gives
		return true
	case *syntax.Ident, *syntax.Index:
		named = true
	case *syntax.Selector:
		id, ok := x.X.(*syntax.Ident)
		named, method = true, !ok || c.lookupQuiet(id.Name) != nil || c.variable(id) != nil
	case *syntax.FnLit:
		if field {
			return false
		}
	}
	if len(t.Params) > 0 && t.Params[0].Type == Voidptr {
		// The one that is left out can be the receiver of the method.
		if rest := (&Fn{Params: t.Params[1:], Ret: t.Ret, Variadic: t.Variadic}); method && field && c.serves(rest, f) || len(rest.Params) == 0 && (method || !field) && c.serves(rest, f) {
			return true
		}
	}
	if named || len(f.Params) > len(t.Params) || f.Variadic != t.Variadic {
		return false
	}
	like := &Fn{Params: t.Params[:len(f.Params)], Ret: t.Ret, Variadic: t.Variadic}
	if ret, wrapped := unwrap(t.Ret); wrapped {
		if _, both := unwrap(f.Ret); !both {
			like.Ret = ret
		}
	}
	return c.serves(like, f)
}

// copiesRows reports whether the fixed lists of rows get to be lists when they are appended to a.
func (c *checker) copiesRows(a, rows *Array) bool {
	f, ok := c.under(rows.Elem).(*Fixed)
	if !ok {
		return false
	}
	to, ok := c.under(a.Elem).(*Array)
	return ok && c.held(to.Elem, f.Elem, inside)
}

// copiesDecimals reports whether the numbers of a list become those with decimals of a when they are
// appended to it.
func (c *checker) copiesDecimals(a, list *Array) bool {
	t, u := c.under(a.Elem), c.under(list.Elem)
	return isFloat(t) && isNumber(u) && u != Rune && u != Char && u != Uint && u != Usize
}

// noAddress reports whether x, of type t, is no pointer nor what V takes for one where a `voidptr`
// is expected.
func (c *checker) noAddress(x syntax.Expr, t Type, what string) bool {
	field := strings.HasPrefix(what, "field")
	if !field && what != "assignment" && what != "return value" && what != "value sent" || !c.ruled() || len(c.tparams) > 0 || !known(t) || c.isReference(x) {
		return false
	}
	switch u := c.under(t).(type) {
	case *Basic:
		switch u {
		case Nil, None, Void, Voidptr, Byteptr, Charptr:
			return false
		case IntLit:
			n, ok := c.constInt(x)
			return !field && ok && n != 0
		}
		return !field || !isNumber(u) || isFloat(u)
	case *Array, *Fixed, *Map, *Chan, *Thread:
		return true
	case *Named:
		return !u.foreign()
	}
	return false
}

// takesAll reports whether t is an interface that asks for nothing, which even an option has.
func (c *checker) takesAll(t Type) bool {
	n, ok := c.under(t).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != InterfaceObj || o.Pkg == c.w.Builtin {
		return false
	}
	in := c.w.info(o)
	return len(in.methods)+len(in.fields)+len(in.embeds) == 0
}
