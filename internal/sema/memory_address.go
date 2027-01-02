package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// castInPlace reports x, which casts something to a reference of the type of, if what that makes is in no variable: a map, an array
// of fixed size, an option or a channel. V only takes `nil` for one. call is the cast.
func (c *checker) castInPlace(x syntax.Expr, call *syntax.Call, of syntax.Expr) bool {
	never := false
	switch of := bare(of).(type) {
	case *syntax.MapType:
	case *syntax.ArrayType:
		if of.Len == nil {
			return false
		}
	case *syntax.PrefixType:
		if of.Op != syntax.Question {
			return false
		}
	case *syntax.ChanType:
		never = true
	default:
		return false
	}
	if len(call.Args) != 1 || !c.plainlyOrUnsafe() || c.inC() {
		return false
	}
	given := call.Args[0].X
	isNil := null(given) == "nil"
	if isNil && c.unsafe > 0 && !never {
		return false
	}
	if to, ok := c.asType(of); ok && c.refersAlready(given, to) {
		return false
	}
	told := c.told()
	c.value(given, nil)
	switch {
	case c.failed(told):
	case isNil && !never:
		c.noNull(given, "nil")
	default:
		c.errorf(x, "address", "`"+c.text(of)+"("+c.text(given)+")` has no address: keep it in a variable first")
	}
	return true
}

// refersAlready reports whether x is a reference to an array of fixed size of type t, which V takes as it is in a cast to one.
func (c *checker) refersAlready(x syntax.Expr, t Type) bool {
	if !isA[*Fixed](t) {
		return false
	}
	p, ok := c.typeQuietly(x).(*Pointer)
	return ok && identical(p.Elem, t)
}

// addressed reports x, a reference to a value of type t, if what it refers to has no place of its
// own, or can move or go away while it is there.
func (c *checker) addressed(x *syntax.Unary, t Type) {
	if t == nil || c.info == nil || !c.plain() {
		return
	}
	at := bare(x.X)
	switch v := at.(type) {
	case *syntax.Ident:
		if c.unsafe == 0 {
			c.fixedAddress(x, v, t)
		}
		return
	case *syntax.StructLit, *syntax.ArrayLit, *syntax.MapLit, *syntax.AsExpr, *syntax.BadExpr:
		return
	case *syntax.Call:
		if x.X != at && c.mayConvert(v) { // &(int(x)) is not &int(x)
			break
		}
		if len(v.Args) == 1 && c.mayConvert(v) && c.refersAlready(v.Args[0].X, t) {
			return
		}
		if u := c.under(t); c.mayConvert(v) && !((isA[*Fixed](u) || isA[*Map](u)) && len(v.Args) == 1 && null(v.Args[0].X) == "") { // V makes a place for no array
			if isA[*Array](u) && len(v.Args) == 1 && null(v.Args[0].X) == "nil" && c.safely() {
				c.noNull(v.Args[0].X, "nil")
			}
			return
		}
	case *syntax.Index:
		if list, ok := c.under(c.info.typeOf(v.X)).(*Fixed); ok && list.Packed {
			c.errorf(x, "address", "an element of a packed array has no address: it shares its bytes with the others")
			return
		}
		if c.unsafe == 0 && c.elementAddress(x, v) || cuts(v) || c.inMap(v) {
			return
		}
	case *syntax.Selector:
		if c.inMap(v) {
			c.mapAddress(x)
			return
		}
		if c.unsafe == 0 && isOption(c.option(t)) && c.optionalField(x, v) {
			return
		}
		if c.casts > 0 && c.wasOption(v) {
			c.rule(x, Error, "address", "`"+c.text(v)+"` is an option that was tested here: copy it to a variable to have a reference to its value")
			return
		}
	case *syntax.OrExpr:
		if c.inMap(v) {
			if s, ok := last(v.Body).(*syntax.ExprStmt); ok && c.unsafe > 0 && at == x.X && c.plainlyOrUnsafe() {
				if e := c.info.typeOf(s.X); known(e) && e != Void && e != Nil && !isAddress(c.under(e)) && identical(e, t) {
					c.mistake(s.X, "or-value", "this `or` must give `&"+c.fmt(t)+"`, not `"+c.fmt(e)+"`")
					return
				}
			}
			c.mapAddress(x)
			return
		}
		if call, ok := bare(v.X).(*syntax.Call); ok && at == x.X && !c.mayConvert(call) {
			c.rule(x, Error, "address", "`"+c.text(v.X)+"` has no address: keep what it returns in a variable first")
			return
		}
		if at == x.X && c.hasPlace(v.X) { // the `or` is for what `&` gives
			if s, ok := last(v.Body).(*syntax.ExprStmt); ok && c.plainlyOrUnsafe() {
				if t := c.info.typeOf(s.X); t != nil && t != Void && !c.leaves(s, true, true) {
					c.mistake(s.X, "or-value", "the `or` after a reference gives no value: leave with `return`, `continue`, `break` or `panic()`")
					return
				}
			}
			ix, element := bare(v.X).(*syntax.Index)
			if element || isOption(c.option(c.info.typeOf(v.X))) {
				if element && c.unsafe == 0 {
					c.elementAddress(x, ix)
				}
				return
			}
		}
	case *syntax.Postfix:
		if v.Op != syntax.Inc && v.Op != syntax.Dec {
			return
		}
	case *syntax.Lit:
		if v.Kind == syntax.KwNil {
			c.rule(x, Error, "address", "`nil` has no address")
			return
		}
	}
	if c.inC() {
		switch at.(type) {
		case *syntax.Selector, *syntax.Index:
			return
		}
	}
	if c.hasPlace(at) || !known(t) {
		return
	}
	if c.isStruct(t) && strings.IndexByte(c.text(at), '{') >= 0 { // V moves the ones that are made there to the heap
		return
	}
	c.rule(x, Error, "address", "`"+c.text(at)+"` has no address: keep it in a variable first")
}

// ofLiteral reports x, a reference to at, if that is a part of a struct that is written there. It returns whether V
// takes the reference for one to the struct, as it does where a method of it is called.
func (c *checker) ofLiteral(x *syntax.Unary, at syntax.Expr) bool {
	if c.info == nil || len(c.tparams) > 0 || c.unit.File.Translated {
		return false
	}
	p, inside := x.X.(*syntax.Paren)
	if inside {
		if l, ok := p.X.(*syntax.StructLit); ok && !holdsMany(l.Type) {
			c.rule(p, Warning, "parentheses", "`&` needs no parentheses here: write `&"+c.text(p.X)+"`")
		}
	}
	called := false
	for of := at; ; {
		switch y := of.(type) {
		case *syntax.Selector:
			of = bare(y.X)
			continue
		case *syntax.Index:
			of = bare(y.X)
			continue
		case *syntax.Call:
			if s, ok := y.Fn.(*syntax.Selector); ok {
				of, called = s.X, true
				continue
			}
		case *syntax.OrExpr:
			of, called = bare(y.X), true
			continue
		case *syntax.Postfix:
			of, called = bare(y.X), true
			continue
		case *syntax.StructLit:
			if of == at || c.inMap(at) {
				return false
			}
			if !called && !holdsMany(y.Type) && !c.unseen() {
				c.rule(x, Error, "address", "`"+c.text(at)+"` makes a value only to read a part of it: write what that has")
				return true
			}
			return !inside
		}
		return false
	}
}

// holdsMany reports whether x is the type of a list, a map or a channel, as it is written in a literal.
func holdsMany(x syntax.Expr) bool {
	switch x.(type) {
	case *syntax.ArrayType, *syntax.MapType, *syntax.ChanType:
		return true
	}
	return false
}

// optionIn returns the type of the field that x is, if it is an option. V gives a reference to the option then, with an `or` or without
// it; one to an option in a variable or in a list is an option with a reference.
func (c *checker) optionIn(x syntax.Expr) Type {
	if or, ok := x.(*syntax.OrExpr); ok {
		x = or.X
	}
	field, ok := bare(x).(*syntax.Selector)
	if !ok || c.info == nil {
		return nil
	}
	switch c.info.typeOf(field.X).(type) {
	case nil, *moduleRef, *typeValue:
		return nil
	}
	if t := c.info.typeOf(field); isOption(c.option(t)) {
		return t
	}
	return nil
}

// optionBehind returns what the option that t refers to has, nil if t is no reference to one. V does not look through such a reference,
// but in generic code.
func (c *checker) optionBehind(t Type) Type {
	p, ok := t.(*Pointer)
	if !ok || !c.plainlyOrUnsafe() {
		return nil
	}
	if opt, ok := c.under(p.Elem).(*Option); ok {
		return opt.Elem
	}
	return nil
}

// optionalField reports x, a reference to at, a field with an option, if it is in an element of a list that can move.
func (c *checker) optionalField(x *syntax.Unary, at *syntax.Selector) bool {
	of := bare(at.X)
	for {
		s, ok := of.(*syntax.Selector)
		if !ok {
			break
		}
		if isAddress(c.under(c.info.typeOf(s))) { // what it refers to does not move
			return false
		}
		of = bare(s.X)
	}
	ix, ok := of.(*syntax.Index)
	if !ok || len(ix.Args) != 1 || cuts(ix) {
		return false
	}
	switch list := c.base(c.info.typeOf(ix.X)).(type) {
	case *Array:
		if isAddress(c.under(list.Elem)) {
			return false
		}
	case *Fixed:
		if root := fixedRoot(ix); root != nil && !isAddress(c.under(list.Elem)) {
			return c.fixedAddress(x, root, c.info.typeOf(root))
		}
		return false
	default:
		return false
	}
	id, ok := partOf(ix).(*syntax.Ident)
	if !ok {
		return false
	}
	o, _ := c.local(Plain(id.Name))
	if o == nil || !o.Mut && !isAddress(c.under(o.Type)) && !slices.Contains(c.locked, o.Name) {
		return false
	}
	c.rule(x, Error, "unsafe", "`"+c.text(ix.X)+"` can grow and move its elements: a reference to a part of one needs an `unsafe` block")
	return true
}

// mayConvert reports whether x is a conversion, or can be one.
func (c *checker) mayConvert(x *syntax.Call) bool {
	if syntax.Casts(x.Fn) {
		return true
	}
	if s, ok := x.Fn.(*syntax.Selector); ok {
		id, ok := s.X.(*syntax.Ident)
		if ok && id.Name == "C" {
			return true
		}
	}
	return c.isType(x.Fn)
}

// isType reports whether x, which was read before, is a type.
func (c *checker) isType(x syntax.Expr) bool {
	_, ok := c.info.typeOf(x).(*typeValue)
	return ok
}

// hasPlace reports whether x is kept somewhere, so that there can be a reference to it.
func (c *checker) hasPlace(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Ident:
		return true
	case *syntax.ArrayLit:
		return !x.Fixed
	case *syntax.Paren:
		return c.hasPlace(x.X)
	case *syntax.Index:
		if cuts(x) {
			return false
		}
		t := c.under(c.info.typeOf(x.X))
		if _, isMap := c.base(t).(*Map); isMap {
			return false
		}
		if t == nil || isAddress(t) {
			return true
		}
		return c.hasPlace(x.X)
	case *syntax.Selector:
		of := c.info.typeOf(x.X)
		switch of := of.(type) {
		case nil:
			return true
		case *moduleRef:
			return true
		case *typeValue:
			return c.constantOfType(x) != nil
		default:
			if _, isFn := c.info.typeOf(x).(*Fn); isFn {
				if u := c.lastUse(x); u != nil && u.Obj != nil && u.Obj.Kind == MethodObj {
					return false
				}
			}
			return isAddress(c.under(of)) || c.hasPlace(x.X)
		}
	case *syntax.Unary:
		return x.Op == syntax.Star || x.Op == syntax.Power
	case *syntax.Postfix:
		return x.Op != syntax.Inc && x.Op != syntax.Dec && c.hasPlace(x.X)
	case *syntax.Unsafe:
		if n := len(x.Body.Stmts); n > 0 {
			s, ok := x.Body.Stmts[n-1].(*syntax.ExprStmt)
			return !ok || c.hasPlace(s.X)
		}
	case *syntax.StructLit, *syntax.AsExpr, *syntax.BadExpr, *syntax.ComptimeSelector, *syntax.MutExpr:
		return true
	case *syntax.ComptimeCall:
		return true
	}
	return false
}

// inMap reports whether x is a value of a map, or a part of one.
func (c *checker) inMap(x syntax.Expr) bool {
	for {
		switch v := x.(type) {
		case *syntax.Paren:
			x = v.X
		case *syntax.Selector:
			x = v.X
		case *syntax.OrExpr:
			x = v.X
		case *syntax.Index:
			if _, ok := c.base(c.info.typeOf(v.X)).(*Map); ok {
				return true
			}
			x = v.X
		default:
			return false
		}
	}
}

func (c *checker) mapAddress(x *syntax.Unary) {
	if c.unsafe == 0 {
		c.rule(x, Error, "unsafe", "a map moves its values when it grows: a reference to one needs an `unsafe` block")
	}
}

// elementAddress reports x, a reference to the element at, if its list can move.
func (c *checker) elementAddress(x *syntax.Unary, at *syntax.Index) bool {
	if c.inMap(at) {
		c.mapAddress(x)
		return true
	}
	if root := fixedRoot(at); root != nil && c.fixedAddress(x, root, c.info.typeOf(root)) {
		return true
	}
	id, ok := at.X.(*syntax.Ident)
	if !ok {
		return false
	}
	raw := c.info.typeOf(id)
	p, far := raw.(*Pointer)
	if far {
		raw = p.Elem
	}
	list, ok := raw.(*Array)
	if !ok {
		return false
	}
	if _, refs := c.under(list.Elem).(*Pointer); refs || list.Elem == nil {
		return false
	}
	if !far {
		o, _ := c.local(Plain(id.Name))
		if o == nil || !o.Mut && !slices.Contains(c.locked, path(id)) {
			return false
		}
	}
	if c.refersHeld(x) != nil {
		c.rule(x, Error, "mismatch", "`"+c.text(at)+"` is a reference already, to what the interface holds: write it without `&`")
		return true
	}
	c.rule(x, Error, "unsafe", "`"+id.Name+"` can grow and move its elements: a reference to one needs an `unsafe` block")
	return true
}

// fixedRoot returns the variable of which x is an element, if it is one.
func fixedRoot(x syntax.Expr) *syntax.Ident {
	for {
		switch v := x.(type) {
		case *syntax.Paren:
			x = v.X
		case *syntax.Index:
			x = v.X
		case *syntax.Ident:
			return v
		default:
			return nil
		}
	}
}

// fixedAddress reports x, a reference to the variable id, of type t, or to a part of it, if that is
// an array which goes away with the function, and x can stay.
func (c *checker) fixedAddress(x *syntax.Unary, id *syntax.Ident, t Type) bool {
	if p, ok := t.(*Pointer); ok {
		t = p.Elem
	}
	if _, ok := c.under(t).(*Fixed); !ok || c.inC() {
		return false
	}
	if o, _ := c.local(Plain(id.Name)); o == nil || c.lent(x) {
		return false
	}
	c.rule(x, Error, "unsafe", "`"+id.Name+"` goes away with the function: a reference to it that stays needs an `unsafe` block")
	return true
}

// lent reports whether x is only for the call that it is an argument of.
func (c *checker) lent(x *syntax.Unary) bool {
	way := c.unit.File.PathTo(x.Pos())
	i := len(way) - 1
	for i >= 0 && way[i] != syntax.Node(x) {
		i--
	}
	for i--; i >= 0; i-- {
		switch p := way[i].(type) {
		case *syntax.Paren, *syntax.IfBranch, *syntax.If, *syntax.MatchBranch, *syntax.Match, *syntax.Block, *syntax.ExprStmt, *syntax.Arg:
		case *syntax.Call:
			if !syntax.Casts(p.Fn) && !c.isType(p.Fn) {
				return true
			}
		case *syntax.Binary:
			if (p.Op < syntax.Eq || p.Op > syntax.Ge) && p.Op != syntax.Plus && p.Op != syntax.Minus {
				return false
			}
		default:
			return false
		}
	}
	return false
}

// overAddressed reports whether a is written `&x` where the value is asked for, or a reference to a reference: V only reads
// through a pointer that a variable has. later is as for argument.
func (c *checker) overAddressed(a *syntax.Arg, to, t Type, p *Param, later bool) bool {
	u, ok := a.X.(*syntax.Unary)
	if !ok || u.Op != syntax.Amp || later || a.Mut || p.Mut || !c.plain() || !known(to) || !known(t) {
		return false
	}
	if _, isMap := p.Type.(*Map); isMap && !known(p.Type) { // V does not know what it is given
		return false
	}
	if opt, ok := c.under(to).(*Option); ok {
		to = opt.Elem
	}
	if n, ok := to.(*Named); ok && c.namesShared(n) {
		return false
	}
	in := c.under(to)
	if far := pointed(in); !isRawPointer(in) && isA[*Pointer](far) && identical(far, t) { // one `&` makes one reference, and two are asked for
		return !c.isPtr(pointed(t)) && (c.turning(u.X) != nil || !c.isHeld(u.X) && (!c.isReference(u.X) || c.refersHere(u.X)))
	}
	if p, ok := in.(*Pointer); ok && c.recv != nil && isList(c.base(c.recv)) && c.isInterface(p.Elem) {
		return false
	}
	return !isRawPointer(in) && (isAddress(in) || !c.isInterface(to)) && c.pointersOf(t) > c.pointersOf(to) && !c.listsItself(to, t)
}

// keptElsewhere reports a if the function called name changes it in place, or reads it there, as what it
// is not: a list of structs is not one of interfaces, nor is an `int` stored as a sum type of it.
func (c *checker) keptElsewhere(a *syntax.Arg, to, t Type, name string, p *Param) bool {
	lent := p.Mut && a.Mut
	if !c.plain() || !known(to) || !known(t) || !lent && !isAddress(c.under(to)) || isRawPointer(c.under(to)) || isRawPointer(c.under(t)) || t == Nil {
		return false
	}
	in, has := c.under(deref(c.under(to))), c.under(deref(c.under(t)))
	what := ""
	if c.isSum(in) {
		whole := c.whole(a.X)
		if identical(in, has) || whole == nil || identical(in, c.under(deref(c.under(whole)))) || isLiteral(a.X) {
			return false
		}
		what = "a `" + c.fmt(in) + "`"
	} else if _, ok := in.(*Array); ok && (lent || isAddress(c.under(t))) {
		a, b := in, has
		for range maxLevels {
			if elemOf(a) == nil || elemOf(b) == nil {
				break
			}
			a, b = c.under(elemOf(a)), c.under(elemOf(b))
		}
		if a == in || !c.isSum(a) && !c.isInterface(a) || identical(a, b) || c.isInterface(b) {
			return false
		}
		what = "`" + c.fmt(in) + "`"
	} else if a, ok := in.(*Option); ok && lent {
		b, ok := has.(*Option)
		if !ok || c.storedAlike(deref(a.Elem), deref(b.Elem), 0) {
			return false
		}
		what = "a `" + c.fmt(in) + "`"
	} else if _, ok := in.(*Map); ok && lent && isA[*Map](has) {
		if c.storedAlike(in, has, 0) {
			return false
		}
		what = "`" + c.fmt(in) + "`"
	} else {
		return false
	}
	verb := "reads"
	if lent {
		verb = "changes"
	}
	c.errorf(a.X, "mismatch", "`"+name+"` "+verb+" this where it is, as "+what+": it needs a variable of that type, and this is `"+c.fmt(settle(t))+"`")
	return true
}

// storedAlike reports whether V can read a value of type b where it is, as one of type a. It says that it
// can if something is not known.
func (c *checker) storedAlike(a, b Type, depth int) bool {
	a, b = c.under(a), c.under(b)
	if !known(a) || !known(b) || depth > maxLevels/2 {
		return true
	}
	if x, ok := a.(*Map); ok {
		y, ok := b.(*Map)
		return ok && c.storedAlike(x.Key, y.Key, depth+1) && c.storedAlike(x.Val, y.Val, depth+1)
	}
	if x, ok := a.(*Array); ok {
		if y, ok := b.(*Array); ok {
			return c.storedAlike(x.Elem, y.Elem, depth+1)
		}
	}
	return identical(a, b)
}

// pointersOf returns how many pointers there are before what t is in the end.
func (c *checker) pointersOf(t Type) int {
	n := 0
	for n < maxLevels {
		p, ok := c.under(t).(*Pointer)
		if !ok {
			break
		}
		n++
		t = p.Elem
	}
	return n
}

// unlikeElem reports whether x, of type t, is a pointer and what a method of arrays called name looks
// for is not, or the reverse. V does not read through it there.
func (c *checker) unlikeElem(x syntax.Expr, elem, t Type, name string) bool {
	switch name[strings.LastIndexByte(name, '.')+1:] {
	case "contains", "index", "last_index":
		return c.recv != nil && isList(c.base(c.recv)) && c.otherLevel(x, elem, t)
	}
	return false
}

// otherLevel reports whether x, of type t, is a pointer where a value of type to is asked for, or the
// reverse, and V does not make one of the other.
func (c *checker) otherLevel(x syntax.Expr, to, t Type) bool {
	if !c.plain() || !known(to) || !known(t) || c.referring(x) || c.isInterface(deref(to)) {
		return false
	}
	a, b := c.under(to), c.under(t)
	return c.pointersOf(to) != c.pointersOf(t) && !isRawPointer(a) && !isRawPointer(b) && !isOption(a)
}
