package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// asEach reads the branch b of a `match` of x again with each of the types in casts, which it is for, as V
// does, and reports what is wrong with one of them. told is how much was reported before the branch.
func (c *checker) asEach(x syntax.Expr, b *syntax.MatchBranch, casts []cast, told int, valued bool, want Type) {
	if len(casts) < 2 || !c.plain() || c.single || c.info == nil || !mentions(b.Body, x) {
		return
	}
	var places statements
	wrong := map[syntax.Span]bool{} // where something has been said
	for _, k := range casts {
		if k.t == nil || !known(k.t) {
			continue
		}
		q, e := *c, *c.env
		e.c, q.env, q.single = &q, &e, true
		q.info = &part{in: c.info.in, span: c.info.span, stmts: c.info.stmts}
		s := q.open(b)
		s.thin = true
		q.narrow([]cast{{path: k.path, t: k.t, each: true}}, b.Body.Pos())
		if valued {
			q.blockValue(b.Body, want)
		} else {
			q.block(b.Body)
		}
		q.close(s)
		if !slices.ContainsFunc(q.info.diags, func(g Diag) bool { return g.Severity == Error }) {
			continue
		}
		if places == nil {
			places = statementsIn(b.Body)
			for _, g := range c.info.diags[told:] {
				wrong[places.around(g.Span)] = wrong[places.around(g.Span)] || g.Severity == Error
			}
		}
		for _, g := range q.info.diags {
			at := places.around(g.Span)
			if g.Severity != Error || wrong[at] {
				continue
			}
			wrong[at] = true
			g.Msg += ", when `" + c.text(x) + "` is `" + c.fmt(k.t) + "`"
			c.tell(g)
		}
	}
}

// isEach reports whether x is what a branch for several types is read again for.
func (c *checker) isEach(x syntax.Expr) bool {
	if p := path(bare(x)); c.single && p != "" {
		k, ok := c.findCast(p)
		return ok && k.each
	}
	return false
}

// isSeveral reports whether x can have several types, in a branch for them: V compiles that branch once for each.
func (c *checker) isSeveral(x syntax.Expr) bool {
	if _, ok := bare(x).(*syntax.Ident); !ok && path(bare(x)) == "" {
		return false
	}
	return c.isEach(x) || c.isAny(x) || len(c.eachOne(x)) > 1
}

// narrowsAgain reports whether x, which can have several types in a branch for them, has only one of them where an `is` tells which:
// V does not see that for an element of a sum type, nor for the field that holds an interface.
func (c *checker) narrowsAgain(x syntax.Expr) bool {
	switch x := bare(x).(type) {
	case *syntax.Ident:
		return !c.isCopy(x)
	case *syntax.Selector:
		return c.isSum(c.whole(x))
	case *syntax.Index:
		return c.isInterface(c.whole(x))
	}
	return false
}

// takesOne reports x, which is asked for the one of its types that it has, if it can have several in a branch for them: what V
// writes for that does not compile.
func (c *checker) takesOne(x syntax.Expr) {
	if c.isSeveral(x) || c.isCopy(x) {
		c.untold(x)
	}
}

// setsElement reports x, of type t, which is assigned to an element of a list or a map that is known to hold something else here: V
// takes the element for a variable of the type that it was found to have. An interface takes nothing at all, nor does a map take a
// field of it that is assigned alone.
func (c *checker) setsElement(to, x syntax.Expr, t Type, alone bool) bool {
	to = bare(to)
	sel, field := to.(*syntax.Selector)
	if field {
		to = bare(sel.X)
	}
	ix, ok := to.(*syntax.Index)
	if !ok || !known(t) || !c.plainlyOrUnsafe() {
		return false
	}
	k, ok := c.findCast(path(ix))
	if !ok || k.t == nil || k.anew || k.opened || k.empty || len(k.any) > 0 || len(k.also) > 0 || !known(k.t) {
		return false
	}
	of := c.whole(ix)
	if field {
		if _, isMap := c.base(c.typeQuietly(ix.X)).(*Map); !isMap || !alone || c.interfaceOf(of) == nil {
			return false
		}
		c.mistake(sel, "mismatch", "V does not write into `"+c.text(ix)+"`, which a map holds as an interface: put another `"+c.fmt(k.t)+"` in its place")
		return true
	}
	if c.isSum(of) && (c.assignable(k.t, t) || isA[*Map](c.base(c.typeQuietly(ix.X)))) || !c.isSum(of) && c.interfaceOf(of) == nil {
		return false
	}
	is := "`" + c.text(ix) + "` is known to be `" + c.fmt(k.t) + "` here, and V "
	if c.isSum(of) {
		c.mistake(x, "mismatch", is+"takes nothing else for it: assign the `"+c.fmt(settle(t))+"` after this")
	} else {
		c.mistake(x, "mismatch", is+"takes nothing for it then: assign the `"+c.fmt(settle(t))+"` after this")
	}
	return true
}

// swapsKnown reports what s, which assigns several, gives of a field that it changes too and that is known to hold something here: V keeps it
// as something else than what it is then.
func (c *checker) swapsKnown(s *syntax.AssignStmt) {
	if s.Op != syntax.Assign || len(s.Lhs) < 2 || len(s.Lhs) != len(s.Rhs) || c.casts == 0 || !c.plainlyOrUnsafe() {
		return
	}
	for _, l := range s.Lhs {
		sel, ok := bare(l).(*syntax.Selector)
		if !ok {
			continue
		}
		p := path(sel)
		if k, ok := c.findCast(p); !ok || k.opened || !known(k.t) || !c.isSum(c.whole(sel)) && !c.isInterface(c.whole(sel)) {
			continue
		}
		for _, r := range s.Rhs {
			syntax.Walk(r, func(n syntax.Node) bool {
				if x, ok := n.(*syntax.Selector); ok && path(x) == p {
					c.mistake(x, "mismatch", "V does not keep `"+c.text(x)+"` right while this changes it, as its type is known here: give what it is a name first")
					return false
				}
				return true
			})
		}
	}
}

// declaresOne reports x, which a variable is declared with, if it takes one of the types of what can have several in a branch for
// them out of an interface: V gives the variable the type of each, and the value of only that one.
func (c *checker) declaresOne(x syntax.Expr) {
	if as, ok := bare(x).(*syntax.AsExpr); ok && c.isSeveral(as.X) && !c.isSum(c.whole(as.X)) {
		c.untold(as.X)
	}
	if k, ok := c.findCast(path(bare(x))); ok && k.again && c.casts > 0 {
		c.untold(x)
	}
}

// asksCopy reports x, which is asked for its type, if it is a copy of what can have several in a branch for them: V takes it for
// a value of a sum type there, and the C that it writes does not. Nor does V ask it of an element of a sum type, or in a `match` of
// any element or field.
func (c *checker) asksCopy(x syntax.Expr, match bool) {
	_, name := bare(x).(*syntax.Ident)
	if c.isCopy(x) || (match && !name || isA[*syntax.Index](bare(x)) && !c.isInterface(c.whole(x))) && c.casts > 0 && c.isSeveral(x) {
		c.untold(x)
	}
}

func (c *checker) isCopy(x syntax.Expr) bool {
	o := c.copyOfSeveral(x)
	return o != nil && o.several
}

// isApart reports whether x is a copy of a field or of an element that can have several types, in a branch for them.
func (c *checker) isApart(x syntax.Expr) bool {
	o := c.copyOfSeveral(x)
	return o != nil && o.apart
}

func (c *checker) copyOfSeveral(x syntax.Expr) *Object {
	id, ok := bare(x).(*syntax.Ident)
	if !ok || c.casts == 0 {
		return nil
	}
	o, _ := c.local(Plain(id.Name))
	return o
}

// comparesCopy reports `y == x`, where y is a copy of x, which can have several types: V takes only one of them for a value of what
// holds them.
func (c *checker) comparesCopy(x *syntax.Binary) {
	for _, o := range [2][2]syntax.Expr{{x.X, x.Y}, {x.Y, x.X}} {
		if c.isCopy(o[0]) && !c.isApart(o[0]) && isA[*syntax.Ident](bare(o[1])) && c.isSeveral(o[1]) {
			c.untold(o[0])
			return
		}
	}
}

// setsCopy reports the value x, that is assigned to the variable o, if that is a copy of what can have several types: it has the
// type of each, and only that one goes there.
func (c *checker) setsCopy(o *Object, x syntax.Expr) {
	if o != nil && o.several && c.casts > 0 && c.plain() && !c.single && !c.isSeveral(x) && !c.isCopy(x) {
		c.rule(x, Error, "variant", "`"+o.Name+"` has in this branch the type of each of the ones that it is for, and V cannot give it another value: declare it before the `match`")
	}
}

// takesWhole reports whether want is what the name x was declared as, before something told its type.
func (c *checker) takesWhole(x syntax.Expr, want Type) bool {
	return want != nil && c.holdsOthers(want) && identical(deref(c.whole(x)), deref(want))
}

// untold reports x, which V only answers what type it is of, and cannot use as that.
func (c *checker) untold(x syntax.Expr) {
	if c.plain() && !c.single {
		c.rule(x, Error, "variant", "V cannot find out which type `"+c.text(x)+"` has in a branch for several of them: write a branch for each")
	}
}

// mentions reports whether the name that x begins with is in b.
func mentions(b *syntax.Block, x syntax.Expr) (found bool) {
	id, ok := beginning(x).(*syntax.Ident)
	if !ok {
		return false
	}
	syntax.Walk(b, func(n syntax.Node) bool {
		if i, ok := n.(*syntax.Ident); ok && i.Name == id.Name {
			found = true
		}
		return !found
	})
	return found
}

// isAny reports whether x can have several types, in a branch of a `match` for them.
func (c *checker) isAny(x syntax.Expr) bool {
	if c.isEach(x) {
		return false
	}
	list := c.choices(bare(x))
	return len(list) > 1 && slices.ContainsFunc(list[1:], func(t Type) bool { return !identical(t, list[0]) })
}

// holdsAny reports the elements of x that can have several types, if some of them is not what the first
// element is: V gives the array the type of that one.
func (c *checker) holdsAny(x *syntax.ArrayLit) {
	if !c.plain() {
		return
	}
	var first Type
	for i, e := range x.Elems {
		if c.isApart(e) {
			c.untold(e)
			return
		}
		list := c.choices(bare(e))
		if i == 0 {
			if first = settle(c.typeQuietly(e)); len(list) > 0 {
				first = list[0]
			}
		}
		for _, t := range list {
			if known(t) && known(first) && (!c.assignable(first, t) || isFloat(c.under(t)) && !isFloat(c.under(first))) {
				c.errorf(e, "mismatch", "this array holds `"+c.fmt(first)+"`, not `"+c.fmt(t)+"`, which `"+c.text(e)+"` can be here")
				return
			}
		}
	}
}

// ofFirst reports x, which is given to the generic function name where the type parameter tp is, if it can have several
// types: V calls the function of the first one of them, or of is if that is known.
func (c *checker) ofFirst(x syntax.Expr, is Type, name string, tp *TypeParam) {
	list := c.choices(bare(x))
	if len(list) < 2 || !c.plain() {
		return
	}
	if is == nil {
		is = list[0]
	}
	for _, t := range list {
		if known(t) && known(is) && (!c.assignable(is, t) || isFloat(c.under(t)) && !isFloat(c.under(is))) {
			c.errorf(x, "mismatch", "V calls here the `"+name+"` where `"+tp.Name+"` is `"+c.fmt(is)+"`, and `"+c.text(x)+"` can be a `"+c.fmt(t)+"` too: write a branch for each")
			return
		}
	}
}

// eachOne are the types that the value x of an interface can have, in a branch of a `match` for several of them.
func (c *checker) eachOne(x syntax.Expr) []Type {
	if c.casts == 0 {
		return nil
	}
	if p := path(bare(x)); p != "" {
		if k, ok := c.findCast(p); ok {
			return k.also
		}
	}
	return nil
}

// eachFits reports whether x is of an interface, and each of the types that it can have here can go where one of type to does.
func (c *checker) eachFits(x syntax.Expr, to Type) bool {
	list := c.eachOne(x)
	return len(list) > 0 && !slices.ContainsFunc(list, func(t Type) bool { return !c.assignableArg(to, t) })
}

// eachHas returns the type of the member name of x, a value of an interface that lacks it, if each of the types that it can have
// here has it.
func (c *checker) eachHas(x syntax.Expr, name string, call bool) (t Type, ok bool) {
	for i, of := range c.eachOne(x) {
		m, f := c.find(of, name, call)
		if f != present {
			return nil, false
		}
		if i == 0 {
			t = m.Type
		} else if t != nil && (m.Type == nil || !identical(t, m.Type)) {
			t = nil
		}
		ok = true
	}
	return t, ok
}
