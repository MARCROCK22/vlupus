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
		return false, what == "`or` value" && c.orOfMap && identical(from, elem)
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
		case field, what == "argument" && isA[*Array](c.under(elem)) && !isA[*syntax.Unsafe](bare(x)):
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

// writtenFixed reports y, which is given to the parameter p of obj in the call x, if it is written as an array of fixed size where a
// list of pt goes: the C of that does not compile, unless it is what a method takes, without parentheses.
func (c *checker) writtenFixed(x *syntax.Call, y syntax.Expr, p *Param, pt, at Type, obj *Object) bool {
	lit, ok := bare(y).(*syntax.ArrayLit)
	if !ok || !lit.Fixed || len(lit.Elems) == 0 || !isA[*Array](c.under(pt)) || !isA[*Fixed](at) || has(p.Type, isParam) || !c.plainlyOrUnsafe() {
		return false
	}
	switch {
	case obj != nil && obj.Kind == MethodObj:
		if !isA[*syntax.Paren](y) {
			return false
		}
	case obj != nil && obj.Kind == FnObj || isA[*syntax.Ident](x.Fn):
	default:
		return false
	}
	c.errorf(y, "mismatch", "V makes no `"+c.fmt(pt)+"` of an array of fixed size that is written in the call: leave out the `!`")
	return true
}

// writtenInC reports whether x may be one of the functions of the module `math` that V writes in C for each program, where a
// function that takes the same is expected: it need not know for which type it is then.
func (c *checker) writtenInC(x *syntax.Selector, want Type) bool {
	n := 1
	switch x.Sel.Name {
	case "abs":
	case "min":
		n = 2
	default:
		return false
	}
	inner, _ := unwrap(c.option(want))
	f, ok := c.under(inner).(*Fn)
	return ok && f.Ret == F64 && len(f.Params) == n && !slices.ContainsFunc(f.Params, func(p Param) bool { return p.Type != F64 })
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
	if !ok || u.Op != syntax.Amp || c.casts == 0 || !known(to) || !c.plainlyOrUnsafe() {
		return false
	}
	if c.sumReferred(u, to) {
		return true
	}
	if !c.heldStruct(u.X) {
		return false
	}
	inner, wrapped := unwrap(c.option(to))
	if t := c.under(inner); isRawPointer(t) || c.pointersOf(t) > 1 || !isAddress(t) && !c.isStruct(t) {
		return false
	}
	switch value := !isAddress(c.under(inner)); {
	case what == "argument", what == "`or` value":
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

// sumReferred reports x, which is given for an interface, if it is the address of a variable or an element that a sum type is known to hold:
// V takes it for the one of the sum type, and no method is found there. It looks in the sum type if that is a field.
func (c *checker) sumReferred(x *syntax.Unary, to Type) bool {
	y := bare(x.X)
	inner, _ := unwrap(c.option(to))
	if c.casts == 0 || path(y) == "" || isA[*syntax.Selector](y) || isAddress(c.under(inner)) || c.interfaceOf(inner) == nil {
		return false
	}
	of := deref(c.whole(y))
	t, ok := c.castOf(path(y))
	if !ok || !c.isSum(of) {
		return false
	}
	c.mistake(x, "mismatch", "V gives `"+c.fmt(inner)+"` the address of the `"+c.fmt(of)+"` here, not of the `"+c.fmt(deref(t))+"` in it, and the program stops: give the value, as in `"+c.text(y)+"`")
	return true
}

// ofBoxed returns the variable that x is the address of, if that is one of a loop that is the reference which is in the list, and that
// V takes for what it refers to.
func (c *checker) ofBoxed(x syntax.Expr) *Object {
	if u, ok := bare(x).(*syntax.Unary); ok && u.Op == syntax.Amp && c.plainlyOrUnsafe() {
		if v := c.variable(u.X); v != nil && v.boxed {
			return v
		}
	}
	return nil
}

func (c *checker) boxedAddress(x syntax.Expr) {
	c.mistake(x, "mismatch", "`"+c.text(bare(x).(*syntax.Unary).X)+"` is the reference that is there, and V reads the address of that here: write it without `&`")
}

// A spot is where a value is given, for what V does differently there.
type spot uint8

const (
	anywhere spot = iota
	argued        // an argument
	casted        // what a cast converts
	branched      // what a branch gives
)

// furtherAway reports x, of type from, if it is a reference to a reference where less than that goes: V takes the address of the
// reference for the one of the value, and reads another thing there. It does not find the methods of an interface in it either.
func (c *checker) furtherAway(x syntax.Expr, to, from Type, at spot) bool {
	if u, ok := bare(x).(*syntax.Unary); ok && u.Op == syntax.Amp && c.plainlyOrUnsafe() && !(at == branched && isA[*syntax.Ident](bare(u.X))) && c.sumReferred(u, to) {
		return true
	}
	if c.followsDrawn(x, to) {
		return true
	}
	n := c.pointersOf(from)
	if n == 0 || !known(to) || !known(from) || c.unit.File.Translated || !c.plainlyOrUnsafe() {
		return false
	}
	inner, _ := unwrap(c.option(to))
	m := c.pointersOf(inner)
	of, in := c.pointedLast(from), c.pointedLast(inner)
	holds := func() bool {
		n, ok := in.(*Named)
		if m > 0 || !ok || c.isInterface(of) {
			return false
		}
		if _, face := c.iface(n); face != nil { // the fields are found, unless it is a cast
			return slices.ContainsFunc(c.w.Demands(c.pkg, face), func(m Member) bool { return m.Method || at == casted })
		}
		return c.isSum(in) && c.hasVariant(n, of)
	}
	if v := c.ofBoxed(x); v != nil && n == 1 && (m == 1 && identical(in, of) && !(at == argued && v.entry) || c.isInterface(in) && holds()) {
		c.boxedAddress(x)
		return true
	}
	if n < 2 || m >= n || isRawPointer(c.under(inner)) || !known(of) || isVoid(of) || isRawPointer(of) || !identical(in, of) && !holds() {
		return false
	}
	if _, o := c.declOf(from); c.listsItself(inner, from) || o != nil && o.Kind == AliasObj && c.interfaceOf(inner) != nil { // V gives what the name of the reference has
		return false
	}
	why, off := "V reads the address in it as a `"+c.fmt(inner)+"`", n-m
	if m == 0 {
		why = "V makes no `" + c.fmt(inner) + "` of it"
		if c.interfaceOf(inner) != nil { // which takes a reference too
			off--
		}
	}
	how := "`" + strings.Repeat("*", off) + c.text(x) + "`"
	if u, ok := bare(x).(*syntax.Unary); ok && u.Op == syntax.Amp {
		if how = "it without `&`"; off > 1 {
			how = "`" + strings.Repeat("*", off-1) + c.text(u.X) + "`"
		}
	} else if len(blocksOf(bare(x))) > 0 {
		how = "what each branch gives with `" + strings.Repeat("*", off) + "`"
	}
	c.mistake(x, "mismatch", "this is a `"+c.fmt(from)+"`, a reference to a reference, and "+why+": write "+how)
	return true
}

// listsItself reports whether t, which is a sum type, has from among its types as it is, with each of its references.
func (c *checker) listsItself(t, from Type) bool {
	n, ok := c.under(t).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != SumObj {
		return false
	}
	args := typeArgs(o.TypeParams(), n.Args)
	return slices.ContainsFunc(c.w.info(o).variants, func(v Type) bool { return v != nil && identical(subst(v, args), from) })
}

// pointedLast returns what t is a reference to, after all of them.
func (c *checker) pointedLast(t Type) Type {
	for range maxLevels {
		p, ok := c.under(t).(*Pointer)
		if !ok {
			break
		}
		t = p.Elem
	}
	return c.under(t)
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

// givesOf counts what the branches y of x, a `match` or an `if`, give for something of type elem. It is nil if one of them is not known, or cannot be for it.
func (c *checker) givesOf(x syntax.Expr, y *tails, elem Type, isMatch bool) *gives {
	g := &gives{}
	for i := range y.list {
		switch e := &y.list[i]; {
		case e.t == None:
			g.noneFirst = g.noneFirst || g.refs+g.values+g.held == 0
			g.nones++
		case e.t == nil || !known(e.t) || e.x == nil || isOption(e.t) || e.cast:
			return nil
		case e.t == Nil || isVoid(e.t) || c.isError(e.t) || null(unwrapUnsafe(e.x)) != "":
		case isRawPointer(c.under(e.t)):
			return nil
		case e.held && c.isStruct(deref(e.t)) && identical(elem, deref(e.t)):
			if u, ok := bare(e.x).(*syntax.Unary); g.twin == nil && !(ok && follows(u.X) && !c.decidedBy(x)) { // V takes `&(*x)` where nothing goes by its type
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
	case isAddress(u) || isA[*Fn](u) || c.foreignSum(want):
		return nil
	}
	if n, ok := c.under(elem).(*Named); ok && (n.foreign() || c.isSum(n) && c.hasReference(n)) {
		return nil
	}
	if c.interfaceOf(want) != nil {
		y = c.endsFor(x, y)
	}
	g := c.givesOf(x, y, elem, isMatch)
	if g == nil {
		return nil
	}
	handed := c.handed == x
	given := wrapped && c.givenTo == x
	switch {
	case g.twin != nil:
		if g.refs+g.values+g.held+g.there > 0 || !isRef || wrapped && (handed || (given || c.filled == x) && isMatch) {
			return g.twin
		}
		return nil
	case isRef && g.star != nil:
		return g.star
	case c.interfaceOf(want) != nil:
		return c.oddForInterface(x, y, g, wrapped, isMatch)
	case len(y.list) < 2:
		if g.held > 0 && !isRef && isMatch && !handed && !follows(g.kept.x) {
			return g.kept
		}
		return nil
	}
	if isRef {
		if given := c.givenTo == x && !wrapped; given && isMatch && g.held > 0 && g.refs == 0 && !g.keptFirst { // V goes by the first one
			return nil
		}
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
	switch {
	case g.there > 0 && g.refs > 0:
		return g.ref
	case g.held > 0 && g.refs > 0 && (g.values > 0 || handed || given || isMatch && g.keptFirst):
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
	case len(y.list) > 2 && (!g.noneFirst || handed): // V reads the last two as an `if` of their own, which gives an option
		return g.ref
	case c.isSum(want):
	case g.noneFirst && (handed || c.putIn == x && c.filled != x), c.givenTo == x:
		return g.ref
	}
	return nil
}

// oddForInterface is oddAmong where an interface is wanted. V makes one of what comes out of a `match`, as if each branch gave what
// the first one does, and has no value of a struct there. It only takes one when it is returned, or said by name.
func (c *checker) oddForInterface(x syntax.Expr, y *tails, g *gives, wrapped, isMatch bool) *tail {
	if c.endsInside(c.handed, x, false) || len(y.list) == 0 {
		return nil
	}
	if !isMatch {
		switch moved := c.pushed == x || c.orGives == x; {
		case moved && g.values+g.held+g.there == 0 || !moved && (c.fellow != x || c.chained(y.list)):
			return nil
		case moved:
			return c.otherKind(y, false, true, true)
		}
		return c.otherKind(y, false, false, false)
	}
	moved := c.endsInside(c.pushed, x, false) || c.endsInside(c.orGives, x, false)
	returned := c.fellow != c.givenTo && c.endsInside(c.fellow, x, true)
	first := &y.list[0]
	if first.t == None && len(y.list) > 1 {
		first = &y.list[1]
	}
	if moved && len(blocksOf(bare(lastOf(blocksOf(x)[0])))) > 0 { // V does not look for the type that far
		return first
	}
	if g.values == 0 && g.refs > 0 {
		switch {
		case moved || wrapped && c.filled == x:
			return nil
		case returned || c.fellow != c.givenTo && c.endsInside(c.fellow, x, false):
			return c.otherKind(y, false, false, false)
		}
		return g.ref
	}
	if g.refs > 0 {
		return g.ref
	}
	if returned { // V goes by what each branch gives first
		firsts := *y
		firsts.list = nil
		for _, b := range blocksOf(x) {
			e := bare(lastOf(b))
			for isA[*syntax.If](e) {
				e = bare(lastOf(blocksOf(e)[0]))
			}
			if i := slices.IndexFunc(y.list, func(t tail) bool { return t.x != nil && bare(t.x) == e }); i >= 0 {
				firsts.list = append(firsts.list, y.list[i])
			}
		}
		if len(firsts.list) > 0 {
			y = &firsts
		}
	}
	if e := c.otherKind(y, !returned, true, false); e != nil {
		return e
	}
	if c.interfaceOf(first.t) != nil {
		if c.oneOf == x {
			return first
		}
		return nil
	}
	stops, leaves := false, false // a branch ends with `panic()`, or with `return` and the like
	for _, b := range blocksOf(x) {
		if e := lastOf(b); e == nil {
			leaves = true
		} else if !isA[*syntax.If](bare(e)) && !slices.ContainsFunc(y.list, func(t tail) bool { return t.x == e }) {
			stops = true
		}
	}
	switch {
	case !c.givesStruct(first), returned, !stops && !leaves && moved:
		return nil
	case wrapped && !leaves && (stops && c.filled == x || !stops && g.nones > 0 && c.filled != x):
		return nil
	}
	return first
}

// chained reports whether list is of an `if` with more than two branches, or others inside, which all give a struct that is written
// there, or an interface: V sees that each is for the interface then.
func (c *checker) chained(list []tail) bool {
	all := c.allEnds(list)
	return len(all) > 2 && !slices.ContainsFunc(all, func(e tail) bool {
		return e.x == nil || !isA[*syntax.StructLit](bare(e.x)) && c.interfaceOf(e.t) == nil
	})
}

// endsInside reports whether x is what the branches of outer end with, or outer itself. Each of those in between is a `match` if only is
// true.
func (c *checker) endsInside(outer, x syntax.Expr, only bool) bool {
	if outer == nil || outer == x {
		return outer != nil
	}
	if only && !isA[*syntax.Match](outer) {
		return false
	}
	return slices.ContainsFunc(blocksOf(outer), func(b *syntax.Block) bool {
		e := lastOf(b)
		return e != nil && c.endsInside(bare(e), x, only)
	})
}

// endsFor returns y, what the branches of x end with, with what the branches of an `if` that one of them ends with do in its place.
func (c *checker) endsFor(x syntax.Expr, y *tails) *tails {
	inside := func(b *syntax.Block) bool { return isA[*syntax.If](bare(lastOf(b))) }
	if c.info == nil || !slices.ContainsFunc(blocksOf(x), inside) {
		return y
	}
	all := *y
	all.list = nil
	for _, b := range blocksOf(x) {
		if i := slices.IndexFunc(y.list, func(t tail) bool { return t.x != nil && t.x == lastOf(b) }); i >= 0 {
			all.list = append(all.list, y.list[i])
		} else if inside(b) {
			all.list = append(all.list, tail{n: lastOf(b), x: lastOf(b)})
		}
	}
	all.list = c.allEnds(all.list)
	return &all
}

// refersTwice reports the branch e, which gives the address of what is a reference already.
func (c *checker) refersTwice(e *tail) {
	c.mistake(e.n, "mismatch", "`"+c.text(bare(e.x).(*syntax.Unary).X)+"` is a reference already, to what the interface holds: write it without `&`, or with `*` for the value")
}

// otherKind returns the first of y, which are for an interface, that is not of the type of the one before it: V makes an interface of
// what comes out, and not of each. It is nil if all are alike. alone tells that V does not see that one of them is an interface already,
// if it comes first, mixed that it minds one that comes later, and loose that a reference is like what it is to.
func (c *checker) otherKind(y *tails, alone, mixed, loose bool) *tail {
	var first *tail
	list := c.allEnds(y.list)
	for i := range list {
		switch e := &list[i]; {
		case e.t == nil || !known(e.t) || e.x == nil || isOption(e.t) || isAddress(c.under(e.t)) && c.interfaceOf(deref(e.t)) != nil:
			return nil
		case e.t == Nil || e.t == None || isVoid(e.t) || c.isError(e.t):
		case first == nil && c.interfaceOf(e.t) != nil && !alone, first != nil && c.interfaceOf(e.t) != nil && !mixed:
			return nil
		case first == nil:
			first = e
		case identical(settle(first.t), settle(e.t)):
		case !(loose || isAddress(c.under(e.t)) == isAddress(c.under(first.t))) || !c.oneStruct(deref(first.t), deref(e.t)):
			return e
		}
	}
	return nil
}

// allEnds returns list with what the branches of an `if` in it end with in its place.
func (c *checker) allEnds(list []tail) []tail {
	if c.info == nil || !slices.ContainsFunc(list, func(e tail) bool { return e.x != nil && isA[*syntax.If](bare(e.x)) }) {
		return list
	}
	var all []tail
	for _, e := range list {
		f, ok := (*syntax.If)(nil), false
		if e.x != nil {
			f, ok = bare(e.x).(*syntax.If)
		}
		if !ok || f.Comptime {
			all = append(all, e)
			continue
		}
		var inside []tail
		for _, b := range f.Branches {
			if x := lastOf(b.Body); x != nil {
				inside = append(inside, tail{n: x, x: x, t: c.info.typeOf(x)})
			}
		}
		all = append(all, c.allEnds(inside)...)
	}
	return all
}

// decidedBy reports whether V goes by x, or by what it is the end of a branch of, to tell the type of a variable, or of what has a field or is
// dumped. So it does for an argument in an `unsafe` block.
func (c *checker) decidedBy(x syntax.Expr) bool {
	return c.endsInside(c.judged, x, false) || c.blocked(x)
}

// blocked reports whether x is the value of an `unsafe` block that is an argument.
func (c *checker) blocked(x syntax.Expr) bool {
	return isA[*syntax.Unsafe](c.givenTo) && c.endsInside(c.givenTo, x, false)
}

// asksItself reports whether the branch e gives the struct that an interface holds, and what holds it is not known to be that out of it: the
// condition before it tells.
func (c *checker) asksItself(e *tail) bool {
	x := bare(e.x)
	if follows(x) {
		x = bare(x.(*syntax.Unary).X)
	}
	return path(x) != "" && e.t != nil && c.isStruct(deref(e.t)) && c.interfaceOf(c.whole(x)) != nil && !c.fromInterface(x)
}

// refersHeld returns x, or what an `unsafe` block gives, if it is the address of what heldStruct tells: a reference to a reference, as
// nothing tells V to take one of them. It does not see it in `&(x)`.
func (c *checker) refersHeld(x syntax.Expr) *syntax.Unary {
	if c.casts == 0 || !c.plainlyOrUnsafe() {
		return nil
	}
	u, ok := bare(unwrapUnsafe(x)).(*syntax.Unary)
	if !ok || u.Op != syntax.Amp || isA[*syntax.Paren](u.X) || c.isSeveral(u.X) || !c.heldStruct(u.X) {
		return nil
	}
	return u
}

// refersHeldIn reports the address of what heldStruct tells, x, where something keeps it and nothing says what for.
func (c *checker) refersHeldIn(x syntax.Expr) {
	if c.ofBoxed(x) != nil {
		c.boxedAddress(x)
		return
	}
	if u := c.refersHeld(x); u != nil {
		c.mistake(u, "mismatch", "`"+c.text(u.X)+"` is a reference already, to what the interface holds: write it without `&`")
	}
}

// followsHeld reports x, which is followed or printed, if it is a variable with the address of what heldStruct tells.
func (c *checker) followsHeld(x syntax.Expr) {
	if len(c.twice) == 0 {
		return
	}
	id, ok := bare(x).(*syntax.Ident)
	if !ok {
		return
	}
	o, _ := c.local(Plain(id.Name))
	if u := c.twice[o]; u != nil {
		c.mistake(x, "mismatch", "`"+id.Name+"` is a reference to the reference that the interface holds, and V reads another place: make it with `"+id.Name+" := "+c.text(u.X)+"`, without the `&`")
	}
}

// givesStruct reports whether e is a struct, also if it goes by another name.
func (c *checker) givesStruct(e *tail) bool { return e.t != nil && c.isStruct(e.t) }

// oneStruct reports whether s and t are names of the same struct.
func (c *checker) oneStruct(s, t Type) bool {
	return c.isStruct(s) && c.isStruct(t) && identical(c.base(s), c.base(t))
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
		t := c.info.typeOf(e)
		if isMatch && (t == nil || isVoid(t)) { // it stops there, and V goes by the others
			return false
		}
		y.list = append(y.list, tail{n: e, x: e, t: t})
	}
	e := c.otherKind(y, isMatch, isMatch, false)
	if e == nil && isMatch && c.givesStruct(&y.list[0]) {
		e = &y.list[0]
		c.mistake(e.n, "mismatch", "this branch must give `"+c.fmt(to)+"`, not `"+c.fmt(settle(e.t))+"`: convert it, as in `"+c.fmt(to)+"("+c.text(e.x)+")`")
		return true
	}
	if e == nil || !isMatch && c.chained(y.list) {
		return false
	}
	c.mistake(e.n, "mismatch", "this branch gives `"+c.fmt(settle(e.t))+"`, and the first one `"+c.fmt(settle(y.list[0].t))+"`: convert it, as in `"+c.fmt(to)+"("+c.text(e.x)+")`")
	return true
}

// oddRefers reports the first branch of y that gives a value where others give what an interface is known to hold, and nothing says
// what they are for. A `match` cannot give the latter at all. Nor does x, an `if` that asks for it, give it from its first branch, if it is
// what decides the type of something.
func (c *checker) oddRefers(x syntax.Expr, y *tails, isMatch bool) bool {
	if len(y.list) == 0 {
		return false
	}
	e := &y.list[0]
	if in, ok := bare(e.x).(*syntax.If); ok && isMatch && c.givenTo != x && c.entered != x && !c.decidedBy(in) { // V goes by what its first branch has first
		if in := lastOf(in.Branches[0].Body); in != nil {
			e = &tail{n: in, x: in, t: c.info.typeOf(in)}
		}
	}
	if follows(e.x) && !isA[*syntax.Selector](bare(bare(e.x).(*syntax.Unary).X)) && (e != &y.list[0] || !isMatch && c.decidedBy(x)) && c.asksItself(e) {
		c.mistake(e.n, "mismatch", "V takes `"+c.text(e.x)+"` for the interface where it decides what this `if` gives: copy it, as in `"+c.fmt(settled(e.t))+"{..."+c.text(e.x)+"}`")
		return true
	}
	if c.casts == 0 && len(c.kept) == 0 && !slices.ContainsFunc(y.list, func(e tail) bool { return e.held }) {
		return false
	}
	g := c.givesOf(x, y, deref(y.list[0].t), isMatch)
	if g != nil && g.twin != nil && g.refs+g.values+g.held+g.there > 0 {
		c.refersTwice(g.twin)
		return true
	}
	if g == nil || g.held == 0 || g.refs > 0 || g.values > 0 && isMatch && !g.keptFirst {
		return false
	}
	if g.values > 0 {
		how := "*" + c.text(g.kept.x)
		if follows(g.kept.x) {
			c.mistake(g.kept.n, "mismatch", "V does not take `"+c.text(g.kept.x)+"` from a `match`, as an interface holds it: copy it, as in `"+c.fmt(settled(g.value.t))+"{..."+c.text(g.kept.x)+"}`")
			return true
		} else if c.asksItself(g.kept) {
			how = c.fmt(settled(g.value.t)) + "{..." + how + "}"
		}
		c.mistake(g.value.n, "mismatch", "this branch gives `"+c.fmt(settled(g.value.t))+"`, and `"+c.text(g.kept.x)+"` is a reference to one here: give the value there too, as in `"+how+"`")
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
