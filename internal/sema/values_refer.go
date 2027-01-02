package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V makes a reference of without an `&`, and what it does not, where a reference goes. It is not the same for
// what has a place of its own, such as a variable, and for what has none, nor in each of the places.

// refersTo tells whether V takes x, a value of type from, for a reference to an elem. wrapped tells that an option or a result of
// the reference is expected. It is not sure of most types: byReference goes on with those.
func (c *checker) refersTo(x syntax.Expr, elem, from Type, wrapped bool, what string) (ok, sure bool) {
	y := bare(unwrapUnsafe(x))
	field := strings.HasPrefix(what, "field")
	if c.interfaceOf(elem) != nil {
		return false, what == "`or` value" && !identical(from, elem)
	}
	if isA[*Fn](c.under(elem)) {
		switch {
		case !isA[*syntax.FnLit](y):
			return false, what == "return value" || what == "argument" && wrapped && c.unkept(y)
		case what == "`or` value" || what == "value sent":
			return false, false
		}
		return true, true
	}
	if lit, isLit := y.(*syntax.ArrayLit); isLit && lit.Fixed {
		switch {
		case field:
			return true, true
		case what == "argument" || what == "assignment" || what == "return value":
			return wrapped, true
		case what == "element":
			return false, true
		}
		return false, false
	}
	switch {
	case what == "element":
		return false, c.losesPlace(y, from)
	case what == "return value" && wrapped && isA[*syntax.StructLit](y) && isList(c.base(from)):
		return false, false
	case what == "argument" && wrapped || what == "return value" || field && wrapped:
		return false, c.unkept(y)
	case what == "argument":
		return false, c.namesValue(y, from) || isA[*syntax.MapLit](y)
	case what == "assignment" && wrapped:
		return false, isA[*syntax.MapLit](y)
	}
	return false, false
}

// unkept reports whether x is a value that is in no variable, field or element, nor a constant.
func (c *checker) unkept(x syntax.Expr) bool {
	switch y := x.(type) {
	case *syntax.Lit:
		return y.Kind != syntax.KwNone && y.Kind != syntax.KwNil && null(y) == ""
	case *syntax.StringLit:
		return y.Prefix != 'c'
	case *syntax.MapLit, *syntax.EnumVal:
		return true
	case *syntax.Call:
		return !isC(y) && null(y) == ""
	case *syntax.Selector:
		return c.namesValue(y, c.typeQuietly(y))
	case *syntax.If:
		return false
	}
	return isMade(x)
}

// namesValue reports whether x, of type t, is a value of an enum with its name.
func (c *checker) namesValue(x syntax.Expr, t Type) bool {
	switch x := x.(type) {
	case *syntax.EnumVal:
		return true
	case *syntax.Selector:
		return c.enumOf(t) != nil && identical(c.typeNamed(x.X), t) && c.constantOfType(x) == nil
	}
	return false
}

// losesPlace reports whether x, a value of type t in a list of references that is written, is something whose address V takes wrong:
// the program stops, or the C of it does not compile.
func (c *checker) losesPlace(x syntax.Expr, t Type) bool {
	kind := c.nature(t)
	listed := kind == aString || kind == aList
	if _, o := c.declOf(t); o != nil && o.Kind == AliasObj {
		return !listed || isA[*syntax.Ident](x)
	}
	ix, ok := x.(*syntax.Index)
	return ok && !cuts(ix) && !listed && isList(c.base(c.typeQuietly(ix.X))) && !isA[*Fixed](c.under(t)) && !c.isHeld(x)
}

// heldStruct reports whether x is a struct that an interface is known to hold, for which V has the reference that is in the
// interface. It has the value of anything else.
func (c *checker) heldStruct(x syntax.Expr) bool {
	x = bare(x)
	if stays, ok := c.kept[x]; ok {
		return stays || follows(x)
	}
	if !c.fromInterface(x) {
		return false
	}
	t, _ := c.castOf(path(x))
	switch u := c.under(t).(type) {
	case *Basic, *Array, *Fixed, *Map, *Chan, *Fn:
		return false
	case *Named:
		o := c.w.decl(c.pkg, u)
		return o == nil || o.Kind == StructObj || o.Kind == InterfaceObj
	}
	return true
}

// keepsEnd takes down that x, which ends a branch of an `if` or of a `match`, is what heldStruct tells, for when that branch is read no more.
// own tells that it is that `match` which says what the interface holds.
func (c *checker) keepsEnd(x syntax.Expr, own bool) {
	if x = bare(x); c.casts == 0 || c.silent() || !c.heldStruct(x) {
		return
	}
	if c.kept == nil {
		c.kept = map[syntax.Expr]bool{}
	}
	c.kept[x] = !own
}

// keptThere reports whether x ends the branch of a `match` that says what an interface holds, and is that. V has a reference to it, and
// takes it for a value too.
func (c *checker) keptThere(x syntax.Expr) bool {
	x = bare(x)
	_, ok := c.kept[x]
	return ok && !c.heldStruct(x)
}

// twiceReferred reports x if it is the address of what heldStruct tells, where V asks for only one reference, or for none.
func (c *checker) twiceReferred(x syntax.Expr, to Type, what string) bool {
	u, ok := bare(x).(*syntax.Unary)
	if !ok || u.Op != syntax.Amp || c.casts == 0 || !known(to) || !c.plainlyOrUnsafe() || !c.heldStruct(u.X) {
		return false
	}
	inner, wrapped := unwrap(c.option(to))
	if t := c.under(inner); isRawPointer(t) || c.pointersOf(t) > 1 || !isAddress(t) && !c.isStruct(t) {
		return false
	}
	switch value := !isAddress(c.under(inner)); {
	case what == "argument":
	case what == "return value":
		if !wrapped && !value {
			return false
		}
	case !value:
		v, _ := c.local(Plain(rootOf(u.X)))
		if !strings.HasPrefix(what, "field") || v == nil || v.Kind != ParamObj || !v.Mut {
			return false
		}
	}
	c.rule(x, Error, "mismatch", "`"+c.text(u.X)+"` is a reference already, to what the interface holds: write it without `&`")
	return true
}

// heldReturned reports x, which is returned from an `unsafe` block for a struct or an option of one, if V has a reference to what an
// interface holds for it.
func (c *checker) heldReturned(x syntax.Expr, want Type) bool {
	if c.casts == 0 || !c.plainlyOrUnsafe() {
		return false
	}
	inner, _ := unwrap(c.option(want))
	y := bare(unwrapUnsafe(x))
	if !c.isStruct(inner) || !isA[*syntax.Unsafe](bare(x)) || !c.heldStruct(y) {
		return false
	}
	c.rule(x, Error, "mismatch", "V has a reference to what `"+c.text(y)+"` is here, and a `"+c.fmt(inner)+"` is returned: give the value, as in `*"+c.text(y)+"`")
	return true
}

// heldGiven reports x, an argument for an option of a struct, if V has a reference to what an interface holds for it.
func (c *checker) heldGiven(x syntax.Expr, want Type) bool {
	if c.casts == 0 || !known(want) || !c.plainlyOrUnsafe() {
		return false
	}
	inner, wrapped := unwrap(c.option(want))
	y := bare(unwrapUnsafe(x))
	if !wrapped || !c.isStruct(inner) || follows(y) || !c.heldStruct(y) {
		return false
	}
	c.rule(x, Error, "mismatch", "V has a reference to what `"+c.text(y)+"` is here, and makes no `"+c.fmt(want)+"` of it: give the value, as in `*"+c.text(y)+"`")
	return true
}

// gives counts what the branches of an `if` or a `match` give.
type gives struct {
	refs, values, held, nones int
	there                     int   // how many are what keptThere tells
	ref, value, kept          *tail // the first of each, where kept is of those that an interface is known to hold
	twin                      *tail // the first that is the address of one of those, which is a reference already
	star                      *tail // the first that is one of those after a `*`
	noneFirst, keptFirst      bool
	thereFirst                bool
}

// givesOf counts what the branches of y, those of a `match` or of an `if`, give for something of type elem. It is nil if one of them is not known, or cannot be for it.
func (c *checker) givesOf(y *tails, elem Type, isMatch bool) *gives {
	g := &gives{}
	for i := range y.list {
		switch e := &y.list[i]; {
		case e.t == None:
			g.noneFirst = g.noneFirst || g.refs+g.values+g.held == 0
			g.nones++
		case e.t == nil || !known(e.t) || e.x == nil || isOption(e.t):
			return nil
		case e.t == Nil || isVoid(e.t) || c.isError(e.t) || null(unwrapUnsafe(e.x)) != "":
		case isRawPointer(c.under(e.t)):
			return nil
		case e.held && c.isStruct(deref(e.t)) && identical(elem, deref(e.t)):
			if g.twin == nil {
				g.twin = e
			}
		case isAddress(c.under(e.t)):
			if e.held || !c.assignable(elem, deref(c.under(e.t))) {
				return nil
			}
			if g.refs++; g.ref == nil {
				g.ref = e
			}
		case !c.assignable(elem, e.t):
			return nil
		case c.keptThere(e.x):
			g.there++
			g.thereFirst = g.thereFirst || g.refs+g.values+g.held == 0
		case c.heldStruct(e.x):
			if g.star == nil && follows(e.x) {
				g.star = e
			}
			if !isMatch && follows(e.x) { // V has the value
				if g.values++; g.value == nil {
					g.value = e
				}
			} else if g.held++; g.kept == nil {
				g.kept = e
				g.keptFirst = g.refs+g.values+g.there == 0
			}
		case (c.isReference(e.x) || c.isHeld(e.x)) && !(c.isLent(e.x) && c.isStruct(elem)): // V may have the reference
			return nil
		default:
			if g.values++; g.value == nil {
				g.value = e
			}
		}
	}
	return g
}

// oddAmong returns the first branch of x that gives a reference where others give a value, or the reverse, for something of type
// want: V wants all of them to be alike, unless it is for an interface. It does not read through all of them in every place either.
func (c *checker) oddAmong(x syntax.Expr, y *tails, want Type, wrapped, isMatch bool) *tail {
	if !c.plainlyOrUnsafe() || len(y.list) == 0 || c.taken(x) != nil || !known(want) || isVoid(want) || isParam(want) {
		return nil
	}
	u := c.under(want)
	p, isRef := u.(*Pointer)
	elem := want
	switch {
	case isRef:
		if elem = p.Elem; c.opaque(p) || c.isPtr(elem) || c.foreignSum(elem) || c.interfaceOf(elem) != nil || isVoid(elem) {
			return nil
		}
	case isAddress(u) || isA[*Fn](u):
		return nil
	}
	if n, ok := c.under(elem).(*Named); ok && (n.foreign() || c.isSum(n) && c.hasReference(n)) {
		return nil
	}
	g := c.givesOf(y, elem, isMatch)
	if g == nil {
		return nil
	}
	handed := c.handed == x
	given := wrapped && c.givenTo == x
	switch {
	case g.twin != nil:
		if g.refs+g.values+g.held+g.there > 0 || !isRef || wrapped && (handed || given && isMatch) {
			return g.twin
		}
		return nil
	case isRef && g.star != nil:
		return g.star
	case len(y.list) < 2:
		if g.held > 0 && !isRef && isMatch && !handed && !follows(g.kept.x) {
			return g.kept
		}
		return nil
	}
	if isRef {
		if g.values > 0 && (g.refs+g.held > 0 || g.there > 0 && !g.thereFirst && (handed || c.filled == x)) {
			return g.value
		}
		if g.held > 0 && isMatch && !handed {
			if v, _ := c.local(Plain(rootOf(g.kept.x))); v != nil && v.Kind == ParamObj && v.Mut {
				return g.kept
			}
		}
		return nil
	}
	if c.interfaceOf(want) != nil {
		switch {
		case handed:
			return nil
		case isMatch && g.refs > 0 && (g.values > 0 || c.pushed != x):
			return g.ref
		case !isMatch && c.pushed != x && c.orGives != x && c.fellow != x:
			return nil
		}
		returned := c.fellow == x && c.givenTo != x
		if !isMatch && c.pushed == x && g.values == 0 {
			return nil
		}
		if e := c.otherKind(y, isMatch, isMatch && !returned, isMatch || c.fellow != x); e != nil || !isMatch || g.refs > 0 || c.pushed == x || returned {
			return e
		}
		if c.givesStruct(y) { // V makes no interface of what comes out
			return &y.list[0]
		}
		return nil
	}
	switch {
	case g.there > 0 && g.refs > 0:
		return g.ref
	case g.held > 0 && g.refs > 0 && (g.values > 0 || handed || given || isMatch):
		return g.ref
	case g.held > 0:
		if isMatch && !handed && g.keptFirst && !follows(g.kept.x) { // V goes by the first one
			return g.kept
		}
	case g.refs == 0:
	case g.values > 0:
		return g.ref
	case g.nones == 0:
		if handed || isMatch && (wrapped || c.isSum(want)) {
			return g.ref
		}
	case isMatch:
		return g.ref
	case c.isSum(want):
	case g.noneFirst && (handed || c.putIn == x && c.filled != x), c.givenTo == x:
		return g.ref
	}
	return nil
}

// refersTwice reports the branch e, which gives the address of what is a reference already.
func (c *checker) refersTwice(e *tail) {
	c.mistake(e.n, "mismatch", "`"+c.text(bare(e.x).(*syntax.Unary).X)+"` is a reference already, to what the interface holds: write it without `&`, or with `*` for the value")
}

// otherKind returns the first of y, which are for an interface, that is not of the type of the one before it: V makes an interface of
// what comes out, and not of each. It is nil if all are alike. alone tells that V does not see that one of them is an interface already,
// if it comes first, and mixed that it minds one that comes later.
func (c *checker) otherKind(y *tails, isMatch, alone, mixed bool) *tail {
	var first *tail
	for i := range y.list {
		switch e := &y.list[i]; {
		case e.t == nil || !known(e.t) || e.x == nil || isOption(e.t) || isAddress(c.under(e.t)) && c.interfaceOf(deref(e.t)) != nil:
			return nil
		case e.t == Nil || e.t == None || isVoid(e.t) || c.isError(e.t):
		case first == nil && c.interfaceOf(e.t) != nil && !alone, first != nil && c.interfaceOf(e.t) != nil && !mixed:
			return nil
		case first == nil:
			first = e
		case !identical(settle(first.t), settle(e.t)) && (!isMatch || !isAddress(c.under(e.t)) && !isAddress(c.under(first.t))):
			return e
		}
	}
	return nil
}

// givesStruct reports whether what the first branch of y gives is a struct.
func (c *checker) givesStruct(y *tails) bool {
	_, o := c.declOf(y.list[0].t)
	return o != nil && o.Kind == StructObj
}

// oddElement reports x, an `if` or a `match` that is an element of a list of the interface to, if its branches do not give the same.
func (c *checker) oddElement(x syntax.Expr, to Type) bool {
	if c.info == nil || c.interfaceOf(to) == nil || !c.plainlyOrUnsafe() {
		return false
	}
	_, isMatch := bare(x).(*syntax.Match)
	if f, ok := bare(x).(*syntax.If); !isMatch && (!ok || f.Comptime) || c.taken(x) != nil {
		return false
	}
	y := &tails{}
	for _, b := range blocksOf(bare(x)) {
		e := lastOf(b)
		if e == nil {
			return false
		}
		y.list = append(y.list, tail{n: e, x: e, t: c.info.typeOf(e)})
	}
	e := c.otherKind(y, false, isMatch, isMatch)
	if e == nil && isMatch && c.givesStruct(y) {
		e = &y.list[0]
		c.mistake(e.n, "mismatch", "this branch must give `"+c.fmt(to)+"`, not `"+c.fmt(settle(e.t))+"`: convert it, as in `"+c.fmt(to)+"("+c.text(e.x)+")`")
		return true
	}
	if e == nil {
		return false
	}
	c.mistake(e.n, "mismatch", "this branch gives `"+c.fmt(settle(e.t))+"`, and the first one `"+c.fmt(settle(y.list[0].t))+"`: convert it, as in `"+c.fmt(to)+"("+c.text(e.x)+")`")
	return true
}

// oddRefers reports the first branch of y that gives a value where others give what an interface is known to hold, and nothing says
// what they are for. A `match` cannot give the latter at all.
func (c *checker) oddRefers(y *tails, isMatch bool) bool {
	if c.casts == 0 && len(c.kept) == 0 && !slices.ContainsFunc(y.list, func(e tail) bool { return e.held }) || len(y.list) == 0 {
		return false
	}
	g := c.givesOf(y, deref(y.list[0].t), isMatch)
	if g != nil && g.twin != nil && g.refs+g.values+g.held+g.there > 0 {
		c.refersTwice(g.twin)
		return true
	}
	if g == nil || g.held == 0 || g.refs > 0 || g.values > 0 && isMatch && !g.keptFirst {
		return false
	}
	if g.values > 0 {
		c.mistake(g.value.n, "mismatch", "this branch gives `"+c.fmt(settled(g.value.t))+"`, and `"+c.text(g.kept.x)+"` is a reference to one here: give the value there too, as in `*"+c.text(g.kept.x)+"`")
		return true
	}
	if isMatch && follows(g.kept.x) {
		c.mistake(g.kept.n, "mismatch", "V does not take `"+c.text(g.kept.x)+"` from a `match`, as an interface holds it: use an `if`")
		return true
	}
	if isMatch {
		c.mistake(g.kept.n, "mismatch", "V has a reference to what `"+c.text(g.kept.x)+"` is here, and takes none from a `match`: give the value, as in `*"+c.text(g.kept.x)+"`")
		return true
	}
	return false
}
