package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has the conversions that V refuses because of what a type is declared as: a struct, a
// sum type, an interface or a function takes only what it is made of.

// badCast reports x, a value of type from, if it cannot be converted to the type to.
func (c *checker) badCast(x syntax.Expr, to, from Type) bool {
	if from == None {
		return false
	}
	u := c.under(to)
	switch u := u.(type) {
	case *Basic:
		return isNumber(u) && c.badNumber(x, u, to, from)
	case *Fn, *Named:
	case *Pointer:
		return c.badPointee(x, to, u.Elem, from)
	case *Option:
		if n, ok := u.Elem.(*Named); ok && n.foreign() && isNumber(c.under(from)) && c.isOfC(n) && c.ruled() && len(c.tparams) == 0 {
			c.errorf(x, "cast", "`"+c.fmt(settle(from))+"` cannot be cast to the struct `"+c.fmt(n)+"`")
			return true
		}
		if _, both := c.under(from).(*Option); both {
			return false
		}
		if c.isPlaceOf(x) && !isAddress(c.under(from)) && c.isKind(u.Elem, SumObj) && c.isStruct(from) {
			from = &Pointer{from}
		}
		if n, ok := u.Elem.(*Named); ok && c.isKind(n, SumObj) && known(from) && (isAddress(c.under(from)) || from == Nil) && c.plainlyOrUnsafe() && !c.listsReference(n, from, map[*Object]bool{}) {
			c.errorf(x, "cast", "`"+c.fmt(settle(from))+"` is not a variant of `"+c.fmt(n)+"`: cast it to `"+c.fmt(n)+"` first, and that to `"+c.fmt(to)+"`")
			return true
		}
		if _, isFn := c.under(u.Elem).(*Fn); !isFn && !c.isKind(u.Elem, SumObj) && !c.isKind(u.Elem, InterfaceObj) && !(isNumber(c.under(from)) && c.isKind(u.Elem, StructObj)) {
			return false
		}
		return c.badCast(x, u.Elem, from)
	default:
		return false
	}
	if !c.ruled() || len(c.tparams) > 0 || from == nil || from == Void || !known(from) || !known(to) {
		return false
	}
	if _, ok := u.(*Fn); ok {
		return c.badFn(x, to, from)
	}
	n := u.(*Named)
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Unsure || o.Kind == StructObj && o.Pkg == c.w.Builtin {
		return false
	}
	if from == Nil && n.foreign() && o.Kind == StructObj {
		c.errorf(x, "cast", "`nil` cannot be cast to the struct `"+c.fmt(to)+"`")
		return true
	}
	if (o.Lang != "" || n.foreign()) && (to == Type(n) || o.Kind != StructObj) { // the name of a struct of C may be one of a function too
		return false
	}
	why := ""
	switch o.Kind {
	case StructObj:
		why = c.notStruct(x, n, o, to, from)
	case SumObj:
		if _, wrapped := from.(*Option); from != Nil && !(wrapped && to != Type(n)) && !c.listsType(n, settle(from), map[*Object]bool{}) && !c.listsNumber(n, from) {
			if _, cast := c.castOf(path(bare(x))); cast && c.isStruct(from) && c.wraps(from, n) {
				return false // V converts what it holds
			}
			why = "`" + c.fmt(settle(from)) + "` is not a variant of `" + c.fmt(to) + "`"
			if c.under(from) == Voidptr {
				why += ": cast it to `&" + c.fmt(to) + "`, and follow that with `*`"
			}
		} else if from == Nil && known(n) && !slices.ContainsFunc(c.w.info(o).variants, func(t Type) bool { return !known(t) || isAddress(c.under(t)) || isA[*Named](c.under(t)) }) {
			why = "`nil` is not a variant of `" + c.fmt(to) + "`"
		}
	case InterfaceObj:
		if !c.eachFits(x, n) {
			why = c.notIface(n, o, to, from)
		}
	}
	if why == "" {
		return false
	}
	c.errorf(x, "cast", why)
	return true
}

// isOfC reports whether n is a struct of C that the code declares.
func (c *checker) isOfC(n *Named) bool {
	o := c.w.decl(c.pkg, n)
	return o != nil && o.Kind == StructObj && !o.Unsure
}

// badPointee reports x, a value of type from that is converted to a reference to elem, if that is an interface or a sum
// type that the value is not for: V makes a new one with the value inside.
func (c *checker) badPointee(x syntax.Expr, to, elem, from Type) bool {
	n, ok := c.under(elem).(*Named)
	if !ok || n.foreign() || from == nil || from == Void || !known(from) || !known(to) || !c.plainlyOrUnsafe() {
		return false
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Unsure || o.Kind != SumObj && o.Kind != InterfaceObj {
		return false
	}
	if o.Kind == SumObj && c.isReference(x) && !isA[*syntax.Unsafe](x) {
		return false
	}
	f := c.under(from)
	switch of := c.under(deref(f)).(type) {
	case *Basic:
		if (isRawPointer(of) || of == Nil || of == None || isVoid(of)) && (o.Kind != InterfaceObj || f != Charptr && f != Byteptr) {
			return false
		}
		if isNumber(f) && c.unsafe == 0 { // madeReference says so
			return false
		}
	case *Named:
		if in := c.w.decl(c.pkg, of); in == nil || in.Lang != "" || in.Kind != EnumObj && in.Kind != StructObj && in.Kind != SumObj && in.Kind != InterfaceObj {
			return false
		} else if o.Kind == SumObj && (isAddress(f) || in == o) {
			return false
		}
	case *Array, *Fixed, *Map, *Chan, *Thread:
		if isAddress(f) {
			return false
		}
	case *Fn:
		if o.Kind == SumObj {
			return false
		}
	default:
		return false
	}
	why := ""
	if o.Kind == InterfaceObj {
		why = c.notIface(n, o, n, from)
	} else if (!c.listsType(n, settle(from), map[*Object]bool{}) || isA[*Fixed](f) && !c.isVariant(n, from, map[*Object]bool{})) && !c.listsNumber(n, from) && !c.fromInterface(x) {
		why = "`" + c.fmt(settle(from)) + "` is not a variant of `" + c.fmt(elem) + "`"
	}
	if why == "" {
		return false
	}
	c.errorf(x, "cast", why)
	return true
}

// otherForm reports whether the functions a and b take one of their parameters in another way: as a reference, to change
// it, or as one to anything.
func (c *checker) otherForm(a, b *Fn) bool {
	if a.by != nil {
		a = a.by
	}
	for i, p := range a.Params[:min(len(a.Params), len(b.Params))] {
		q := b.Params[i]
		if !known(p.Type) || !known(q.Type) {
			continue
		}
		t, u := c.under(p.Type), c.under(q.Type)
		if p.Mut != q.Mut || p.Kind != q.Kind || isAddress(t) != isAddress(u) || (t == Voidptr) != (u == Voidptr) {
			return true
		}
	}
	return false
}

// badNumber reports a function or a sum type that is converted to the number u.
func (c *checker) badNumber(x syntax.Expr, u *Basic, to, from Type) bool {
	switch from.(type) {
	case *Named, *Fn:
	default:
		return false
	}
	if u == Rune || u == Isize || u == Usize || !c.ruled() || len(c.tparams) > 0 {
		return false
	}
	if _, ok := c.under(from).(*Fn); ok {
		c.errorf(x, "cast", "a function cannot be cast to `"+c.fmt(to)+"`")
		return true
	}
	if !c.isKind(from, SumObj) || c.isAny(x) {
		return false
	}
	c.errorf(x, "cast", "the sum type `"+c.fmt(from)+"` cannot be cast to `"+c.fmt(to)+"`: use `as "+c.fmt(to)+"`")
	return true
}

// badFn reports a text that is converted to a function.
func (c *checker) badFn(x syntax.Expr, to, from Type) bool {
	if c.unsafe > 0 || c.under(from) != String {
		return false
	}
	c.errorf(x, "cast", "`"+c.fmt(from)+"` cannot be cast to the function `"+c.fmt(to)+"`")
	return true
}

// listsReference reports whether the sum type n, or one that it holds, has the reference t as a variant, and not what it refers
// to. It answers yes when it cannot tell.
func (c *checker) listsReference(n *Named, t Type, done map[*Object]bool) bool {
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != SumObj || done[o] {
		return o == nil
	}
	done[o] = true
	args := typeArgs(o.TypeParams(), n.Args)
	return slices.ContainsFunc(c.w.info(o).variants, func(v Type) bool {
		if v = subst(v, args); v == nil || !known(v) || identical(v, t) || identical(c.under(v), c.under(t)) || t == Nil && isAddress(c.under(v)) {
			return true
		}
		inner, ok := c.under(v).(*Named)
		return ok && c.isKind(inner, SumObj) && c.listsReference(inner, t, done)
	})
}

// listsNumber reports whether from is another name for a type of numbers that fits in the sum type n.
func (c *checker) listsNumber(n *Named, from Type) bool {
	_, named := from.(*Named)
	u := c.under(from)
	return named && isNumber(u) && (c.sumHoldsNumber(n, u, false, map[*Object]bool{}) || c.sumHoldsNumber(n, Int, false, map[*Object]bool{}))
}

// notStruct says why x, of type from, cannot be converted to the struct n.
func (c *checker) notStruct(x syntax.Expr, n *Named, o *Object, to, from Type) string {
	f := c.under(from)
	if _, wrapped := unwrap(f); wrapped && to == Type(n) {
		return "an option or a result cannot be cast: unwrap it first, for example with `or {}`"
	} else if wrapped {
		return ""
	} else if c.fromInterface(x) {
		if isA[*syntax.Unary](bare(x)) {
			return ""
		} else if identical(f, n) || identical(deref(f), n) {
			return "`" + c.source(x) + "` is a reference to what the interface has: use `" + c.fmt(to) + "(*" + c.source(x) + ")`"
		}
	} else if id, ok := bare(x).(*syntax.Ident); ok && identical(f, n) {
		if v, _ := c.local(Plain(id.Name)); v != nil && c.isPlaceOf(x) && !isAddress(c.under(v.Type)) {
			return "`" + id.Name + "` is a reference to what the list has: use `" + c.fmt(to) + "(*" + id.Name + ")`"
		}
	}
	if p, ok := f.(*Pointer); ok {
		if identical(c.under(p.Elem), n) {
			if a, ok := to.(*Named); ok && a != n && c.namesShared(a) {
				return ""
			}
			return "a pointer cannot be cast to the struct `" + c.fmt(to) + "`: use `*` to get what it points to"
		}
	} else if g, ok := f.(*Named); ok {
		if g.foreign() || c.w.decl(c.pkg, g) == o && !c.otherArgs(n, g) {
			return ""
		}
	}
	why := "`" + c.fmt(settle(from)) + "` cannot be cast to the struct `" + c.fmt(to) + "`"
	if f == Voidptr {
		why += ": cast it to `&" + c.fmt(to) + "`, and follow that with `*`"
	}
	return why
}

// namesShared reports whether n is another name of a `shared` type.
func (c *checker) namesShared(n *Named) bool {
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != AliasObj {
		return false
	}
	d, ok := o.Node.(*syntax.TypeDecl)
	if !ok || len(d.Variants) != 1 {
		return false
	}
	p, ok := d.Variants[0].(*syntax.PrefixType)
	return ok && p.Op == syntax.KwShared
}

// notIface says why a value of type from cannot be converted to the interface n.
func (c *checker) notIface(n *Named, o *Object, to, from Type) string {
	f := c.under(from)
	if _, wrapped := unwrap(f); wrapped && to == Type(n) {
		return "an option or a result cannot be cast: unwrap it first, for example with `or {}`"
	} else if wrapped || f == Nil || f == None && n.Name == "IError" {
		return ""
	}
	name := "`" + c.fmt(settle(from)) + "`"
	if _, ok := f.(*Fn); ok {
		return "a function cannot be cast to the interface `" + c.fmt(to) + "`"
	}
	if g, ok := deref(f).(*Named); ok {
		if g.foreign() {
			return ""
		}
		if other := c.w.decl(c.pkg, g); other == nil || other.Unsure {
			return ""
		} else if other.Kind == InterfaceObj {
			if other != o && !c.embedsIface(other, o, map[*Object]bool{}) {
				return name + " is another interface, which does not embed `" + c.fmt(to) + "`"
			}
			return ""
		}
	}
	if f != Voidptr && c.assignable(n, from) { // which also tells what goes together
		return ""
	}
	if f == Voidptr && c.takesAll(n) {
		return ""
	}
	return name + " does not implement `" + c.fmt(to) + "`" + c.whyNot(to, from)
}

func (c *checker) embedsIface(o, in *Object, done map[*Object]bool) bool {
	if done[o] {
		return false
	}
	done[o] = true
	return slices.ContainsFunc(c.w.info(o).embeds, func(t Type) bool {
		n, ok := t.(*Named)
		if !ok {
			return true
		}
		e := c.w.decl(o.Pkg, n)
		return e == nil || e == in || c.embedsIface(e, in, done)
	})
}

// listsType reports whether the sum type n, or one that it holds, has the variant t and no other that is
// like it. It answers yes when it cannot tell.
func (c *checker) listsType(n *Named, t Type, done map[*Object]bool) bool {
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != SumObj || done[o] {
		return o == nil
	}
	done[o] = true
	if same, ok := deref(c.under(t)).(*Named); ok && c.w.decl(c.pkg, same) == o {
		return !c.otherArgs(n, same)
	}
	of := c.under(t)
	elem := elemOf(of)
	args := typeArgs(o.TypeParams(), n.Args)
	for _, v := range c.w.info(o).variants {
		if v = subst(v, args); v == nil || !known(v) || identical(v, t) || identical(v, of) || identical(v, deref(t)) {
			return true
		}
		vu := c.under(v)
		if f, ok := of.(*Fn); ok {
			if want, both := vu.(*Fn); both && c.serves(want, f) && !c.otherForm(want, f) {
				return true
			}
		}
		if e := elemOf(vu); e != nil && elem != nil { // []Any for []int
			if in, ok := c.under(e).(*Named); ok && c.isKind(in, SumObj) && c.listsType(in, elem, map[*Object]bool{}) {
				return true
			}
		}
		if inner, ok := vu.(*Named); ok && c.isKind(inner, SumObj) && c.listsType(inner, t, done) {
			return true
		}
	}
	return false
}

// reshapes reports x, a value of type from that is cast to a type of another form: a list, a map, a struct and the like are
// several words of memory, and no number nor address. V lets many of these casts be, and the C that it writes for them does
// not compile, or reads what is not there. whole is the type that is written, and to what is asked of it.
func (c *checker) reshapes(x syntax.Expr, whole, to, from Type) {
	if !c.plainlyOrUnsafe() || len(c.tparams) > 0 || !known(from) || !known(to) || c.isAny(x) {
		return
	}
	bad, wide := false, c.isWide(from)
	sized := false // a reference cannot be one either
	f := c.under(from)
	word := isA[*Chan](f) || f == Bool || f == Nil || isA[*Fn](f) || c.isKind(from, EnumObj)
	switch u := c.under(to).(type) {
	case *Option:
		if !isOption(f) && !isOption(c.under(u.Elem)) {
			c.reshapes(x, whole, u.Elem, from)
		}
		return
	case *Basic:
		bad = wide && u != String && !isVoid(u) && u != Nil && u != None || u == String && f != String && (wide || f == Nil)
	case *Pointer:
		if c.interfaceOf(from) != nil && (isA[*Pointer](c.under(u.Elem)) || c.assignable(from, u.Elem)) {
			return // the one that it holds
		}
		if l, ok := c.under(u.Elem).(*Array); ok && isA[*Named](u.Elem) && isA[*Array](f) && identical(l, f) {
			return // V takes the address of the list for an alias of its type
		}
		bad = wide && known(u.Elem) && !c.isSum(u.Elem) && c.interfaceOf(u.Elem) == nil && !(f == String && u.Elem != String && c.under(u.Elem) == String)
	case *Fn:
		bad = wide
	case *Fixed:
		sized = true
		list, _ := f.(*Array)
		bad = wide && !isA[*Fixed](f) && !isWrittenList(x) && (list == nil || !identical(list.Elem, u.Elem)) || word
	case *Array:
		sized = true
		bad = wide && !isA[*Array](f) && !c.isUntyped(from) || word
	case *Map:
		sized = true
		bad = wide && !isA[*Map](f) || word
	case *Named:
		bad = wide && c.isKind(u, EnumObj) || c.isUntyped(u) && isA[*Array](f)
	}
	if bad && (!wide || sized || c.isItself(x, from)) && !(c.isInterface(from) && c.isSeveral(x)) { // there V takes the one that it has
		why := "`" + c.fmt(settle(from)) + "` cannot be cast to `" + c.fmt(whole) + "`"
		if u := c.under(to); f == String && isA[*Fn](u) {
			why = "a string is no function"
		} else if f == String && isAddress(u) {
			why = "a string cannot be cast to `" + c.fmt(whole) + "`: what it has is in its field `str`"
		}
		c.errorf(x, "cast", why)
	}
}

// takesAddress reports whether to is an option of a reference to what a value of type from is or may be: V takes the address of
// that, as in `?&string(text)`.
func takesAddress(to, from Type) bool {
	o, ok := to.(*Option)
	if !ok {
		return false
	}
	p, ok := o.Elem.(*Pointer)
	if of, both := from.(*Option); both {
		from = of.Elem
	}
	return ok && known(from) && identical(p.Elem, settle(from))
}

// isUntyped reports whether t is the struct that every list is in the end, without the type of its elements.
func (c *checker) isUntyped(t Type) bool {
	n, ok := t.(*Named)
	return ok && n.Name == "array" && n.Pkg == c.w.Builtin.Key
}

// followsAlias reports whether V takes the address of the struct, of type from, that x casts to a reference to one of its aliases. It makes a
// variable of it for that, which it only does where nothing else is done with the cast. want is the type of what it is for.
func (c *checker) followsAlias(x *syntax.Call, to, from, want Type) bool {
	p, ok := to.(*Pointer)
	if !ok || c.within == syntax.Expr(x) || want != nil && !isA[*Pointer](c.under(want)) && c.refusesStructs(want) || isOption(want) {
		return false
	}
	switch bare(x.Args[0].X).(type) {
	case *syntax.If, *syntax.Match:
		return false
	}
	return c.aliasOf(p.Elem) != nil && c.isStruct(from) && identical(c.under(p.Elem), c.under(from))
}

// isWide reports whether a value of type t takes more than one word of memory.
func (c *checker) isWide(t Type) bool {
	switch u := c.under(t).(type) {
	case *Array, *Map, *Thread:
		return true
	case *Basic:
		return u == String
	case *Named:
		o := c.w.decl(c.pkg, u)
		return o != nil && !o.Unsure && o.Lang == "" && !u.foreign() && (o.Kind == StructObj || o.Kind == SumObj || o.Kind == InterfaceObj)
	}
	return false
}
