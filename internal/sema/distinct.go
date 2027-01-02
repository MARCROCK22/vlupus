package sema

import (
	"math"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// The types of numbers that V keeps apart from the others: `type Meters = distinct f64`, which
// does not mix with them, `type Percent = int in 0..100`, which has only some of them, and
// `[Color]int`, whose indexes are the values of an enum.

// aliasDecl returns the declaration of t, if it is another name for a type of numbers.
func (e *env) aliasDecl(t Type) *syntax.TypeDecl {
	n, ok := t.(*Named)
	if !ok {
		return nil
	}
	o := e.w.decl(e.pkg, n)
	if o == nil || o.Kind != AliasObj {
		return nil
	}
	d, _ := o.Node.(*syntax.TypeDecl)
	return d
}

func (e *env) isDistinct(t Type) bool {
	d := e.aliasDecl(t)
	return d != nil && d.Distinct
}

// unmixable reports whether a and b are numbers of types that do not mix.
func (e *env) unmixable(a, b Type) bool {
	_, na := a.(*Named)
	_, nb := b.(*Named)
	return (na || nb) && isNumber(e.under(a)) && isNumber(e.under(b)) && !identical(a, b) && (e.isDistinct(a) || e.isDistinct(b))
}

// unmixed reports x, a number of type from, where one of a type that does not mix with it goes.
// V converts only a number that is written there, and not everywhere.
func (c *checker) unmixed(x syntax.Expr, to, from Type, what string) bool {
	in, wrapped := unwrap(to)
	if wrapped {
		to = in
	}
	if !c.unmixable(to, from) || !c.plain() {
		return false
	}
	if (from == IntLit || from == FloatLit) && isNumeral(x) {
		switch what {
		case "`or` value", "value sent", "value to append":
		case "argument":
			if wrapped || isA[*syntax.Paren](x) {
				return false
			}
		default:
			return false
		}
	}
	c.errorf(x, "mismatch", what+": expected `"+c.fmt(to)+"`, not `"+c.fmt(settle(from))+"`, and they do not mix: write `"+c.fmt(to)+"("+c.text(bare(x))+")`")
	return true
}

func isNumeral(x syntax.Expr) bool {
	l, ok := bare(x).(*syntax.Lit)
	return ok && l.Kind == syntax.Number
}

// mixedNumbers reports an operation x between numbers of types that do not mix.
func (c *checker) mixedNumbers(x *syntax.Binary, a, b Type) bool {
	if !c.unmixable(a, b) || !c.plain() {
		return false
	}
	c.errorf(x, "mismatch", "`"+x.Op.String()+"`: `"+c.fmt(settle(a))+"` and `"+c.fmt(settle(b))+"` do not mix: convert one of them")
	return true
}

// packedWithDecimal reports an operation x between an integer such as u24 and a decimal number.
func (c *checker) packedWithDecimal(x *syntax.Binary, a, b Type) bool {
	side, t, other := x.X, a, b
	if !packed(c.under(t)) {
		side, t, other = x.Y, b, a
	}
	n, ok := c.under(t).(*Basic)
	if !ok || !packed(n) || !isFloat(c.under(other)) {
		return false
	}
	msg := "`" + x.Op.String() + "` does not take a `" + c.fmt(t) + "` with a decimal number"
	if n.bits <= 64 {
		msg += ": write `f64(" + c.text(bare(side)) + ")`"
	}
	c.errorf(x, "mismatch", msg)
	return true
}

// bounds returns the first and the last number of t, if it has only some of them.
func (e *env) bounds(t Type) (low, high int64, ok bool) {
	d := e.aliasDecl(t)
	if d == nil || d.Low == nil || d.High == nil {
		return 0, 0, false
	}
	low, a := boundOf(d.Low)
	high, b := boundOf(d.High)
	return low, high, a && b
}

func boundOf(x syntax.Expr) (int64, bool) {
	sign := int64(1)
	if u, ok := x.(*syntax.Unary); ok {
		x, sign = u.X, -1
	}
	l, ok := x.(*syntax.Lit)
	if !ok {
		return 0, false
	}
	n, err := strconv.ParseInt(l.Text, 0, 64)
	return sign * n, err == nil
}

// overRange reports a loop over `Percent.range` with more than a variable that does not change.
func (c *checker) overRange(s *syntax.ForIn) {
	sel, ok := bare(s.X).(*syntax.Selector)
	if !ok || sel.Sel.Name != "range" || c.info == nil || !c.plain() {
		return
	}
	v, ok := c.info.typeOf(sel.X).(*typeValue)
	if !ok {
		return
	}
	if _, _, ok := c.bounds(v.T); ok && (len(s.Vars) > 1 || s.Vars[0].Mut) {
		c.errorf(s.X, "count", "a loop over a range has only one variable, which is not `mut`")
	}
}

// rangeRules reports a range without numbers in it.
func (c *checker) rangeRules(d *syntax.TypeDecl) {
	if d.Low == nil || d.High == nil {
		return
	}
	at := syntax.Span{P: int32(d.Low.Pos()), E: int32(d.High.End())}
	low, a := boundOf(d.Low)
	high, b := boundOf(d.High)
	switch {
	case !a || !b:
	case min(low, high) < math.MinInt32 || max(low, high) > math.MaxInt32:
		c.rule(at, Error, "range", "the numbers of a range have 32 bits")
	case low > high:
		c.rule(at, Error, "range", "there are no numbers from "+strconv.FormatInt(low, 10)+" to "+strconv.FormatInt(high, 10))
	}
}

// outside reports the number x if t has only some of them, and not that one. It is true if t is such a type.
func (c *checker) outside(x syntax.Expr, t Type) bool {
	if in, wrapped := unwrap(t); wrapped {
		t = in
	}
	low, high, ok := c.bounds(t)
	if !ok {
		return false
	}
	if n, known := c.constInt(x); known && (n < low || n > high) {
		c.reject(x, "overflow", "`"+c.source(x)+"` is not a `"+c.fmt(t)+"`, which goes from "+strconv.FormatInt(low, 10)+" to "+strconv.FormatInt(high, 10))
	}
	return true
}

// keepsRange reports `x op= y` and `x++` for a number that has to stay in a range.
func (c *checker) keepsRange(at syntax.Node, x syntax.Expr, t Type) bool {
	if _, _, ok := c.bounds(t); !ok || !c.plain() {
		return false
	}
	s := c.text(x)
	c.errorf(at, "operand", "a `"+c.fmt(t)+"` only changes with `=`, which looks at its range: `"+s+" = "+c.fmt(t)+"(int("+s+") + 1)`")
	return true
}

// zeroless returns the type with a range without 0 that a place of type t has without a value, or nil.
func (c *checker) zeroless(t Type) Type {
	for {
		f, ok := t.(*Fixed)
		if !ok {
			break
		}
		t = f.Elem
	}
	if low, high, ok := c.bounds(t); ok && (low > 0 || high < 0) {
		return t
	}
	return nil
}

// startsAtZero reports x, a list of type t whose elements begin with a 0 that they cannot have.
func (c *checker) startsAtZero(x *syntax.StructLit, t Type) {
	l, fixed := t.(*Fixed)
	elem := elemOf(t)
	if fixed && l.Len == 0 {
		return
	}
	for _, f := range x.Fields {
		switch {
		case f.Name == nil || f.Name.Name == "init":
			return
		case f.Name.Name == "len":
			n, ok := c.constInt(f.X)
			fixed = !ok || n != 0
		}
	}
	if z := c.zeroless(elem); z != nil && fixed {
		c.reject(x, "required", "the elements need a value, as in `init: 1`: 0 is not a `"+c.fmt(z)+"`")
	}
}

// coversRange reports the numbers of t, the type of what x matches, that no branch is for. It is false if t has no range.
func (c *checker) coversRange(x *syntax.Match, t Type, valued bool) bool {
	low, high, ok := c.bounds(t)
	if !ok {
		return false
	}
	type span struct{ from, to int64 }
	var spans []span
	for _, b := range x.Branches {
		for _, cond := range b.Conds {
			r, isRange := cond.(*syntax.Range)
			if !isRange {
				if n, ok := c.constInt(cond); ok {
					spans = append(spans, span{n, n})
				}
				continue
			}
			from, a := c.constInt(r.Lo)
			to, b := c.constInt(r.Hi)
			if a && b {
				spans = append(spans, span{from, to})
			}
		}
	}
	slices.SortFunc(spans, func(a, b span) int { return int(a.from - b.from) })
	next := low
	for _, s := range spans {
		if s.from > next {
			break
		}
		next = max(next, s.to+1)
	}
	if next <= high {
		c.gap(Error, x, []string{strconv.FormatInt(next, 10)}, valued)
	}
	return true
}

// indexEnum returns the enum that `x` is in `[x]int`, whose values are its indexes, or nil if it is a number.
func (e *env) indexEnum(x syntax.Expr) *Named {
	id, ok := x.(*syntax.Ident)
	if s, isSel := x.(*syntax.Selector); isSel {
		if _, ok = s.X.(*syntax.Ident); ok {
			id = s.Sel
		}
	}
	if !ok || !capitalized(id.Name) {
		return nil
	}
	quiet := *e
	quiet.c = nil
	n, ok := quiet.typ(x).(*Named)
	if !ok {
		return nil
	}
	if o := e.w.decl(e.pkg, n); o == nil || o.Kind != EnumObj {
		if e.c != nil && o != nil && o.Kind != ConstObj {
			e.c.rule(x, Error, "type", "`"+e.c.fmt(n)+"` is no number of elements: only an enum can be the index of an array, with an element for each of its values")
		}
		return nil
	}
	return n
}

// byEnum gives the type of `[x]elem`, where x is the enum n.
func (e *env) byEnum(x *syntax.ArrayType, n *Named, elem Type) Type {
	o := e.w.decl(e.pkg, n)
	fields := e.w.info(o).fields
	if e.c != nil {
		e.typ(x.Len)
		valued := slices.ContainsFunc(fields, func(f *Object) bool {
			d, ok := f.Node.(*syntax.EnumField)
			return ok && d.Value != nil
		})
		if valued || o.HasAttr("flag") {
			e.c.rule(x.Len, Error, "type", "the values of `"+e.c.fmt(n)+"` are not 0, 1, 2…, as the indexes of an array have to be")
		}
	}
	return &Fixed{Elem: elem, Len: int64(len(fields)), By: n}
}

// indexedBy reports x, of type t, an index of an array that has one element for each value of the enum n.
func (c *checker) indexedBy(x syntax.Expr, n *Named, t Type) {
	switch {
	case !known(t) || !c.plain():
	case !identical(t, n):
		c.errorf(x, "index", "the indexes of this array are the values of `"+c.fmt(n)+"`, not `"+c.fmt(settle(t))+"`")
	case !c.surelyOf(x):
		c.errorf(x, "index", "V does not see that this is a `"+c.fmt(n)+"`: an index here is one of its values, a parameter, what a function returns or a variable declared with one of them")
	}
}

// surelyOf reports whether V sees that x is of an enum before it looks at types.
func (c *checker) surelyOf(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.EnumVal, *syntax.Call:
		return true
	case *syntax.Selector:
		_, isType := c.info.typeOf(x.X).(*typeValue)
		return isType
	case *syntax.Ident:
		o := c.variable(x)
		if o == nil || o.Kind == ParamObj {
			return o != nil
		}
		init := c.initializer(o)
		return init != nil && c.surelyOf(init)
	}
	return false
}

// partOf reports whether x is the type that a type parameter has inside, as in `T.element_type`.
func (e *env) partOf(x syntax.Expr) bool {
	s, ok := x.(*syntax.Selector)
	if !ok || s.Sel.Name == "unaliased_typ" {
		return false
	}
	id, isName := s.X.(*syntax.Ident)
	return isName && slices.Contains(e.tparams, id.Name) && slices.Contains(typeParts, s.Sel.Name)
}

// partOfAsked is partOf for what `typeof` gives, as in `typeof(x).element_type`.
func partOfAsked(x syntax.Expr) bool {
	s, ok := x.(*syntax.Selector)
	if !ok || !strings.HasSuffix(s.Sel.Name, "_type") || !slices.Contains(typeParts, s.Sel.Name) {
		return false
	}
	of, ok := s.X.(*syntax.Builtin)
	return ok && of.Kind == syntax.KwTypeOf
}

// notInside reports x, which is part of another type, if it is an array with an enum for its length.
func (e *env) notInside(x syntax.Expr) {
	if isA[*syntax.Selector](x) {
		if e.c != nil && e.partOf(x) {
			e.c.errorf(x, "unknown-type", "`"+e.c.text(x)+"` cannot be part of another type")
		}
		return
	}
	a, ok := x.(*syntax.ArrayType)
	if !ok || a.Len == nil || e.c == nil {
		return
	}
	quiet := *e
	if quiet.c = nil; quiet.indexEnum(a.Len) != nil {
		e.c.rule(a, Error, "type", "an array that an enum indexes cannot be part of another type, only what a variable, a parameter or a field is")
	}
}
