package sema

import (
	"strconv"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of the value that a branch of an `if` or of a `match`, or the block of
// an `or`, ends with.

// tail is what a block ends with: a value of type t.
type tail struct {
	n syntax.Node
	x syntax.Expr // nil for several values
	t Type
}

// tails follows what the branches of an `if` or a `match` give, where something takes it.
type tails struct {
	list    []tail
	blank   []*syntax.Block // the ones that end with a call that gives nothing
	lacking []*syntax.Block // those that end with something else than a value
	clash   int             // the first in list that no type is for together with the ones before it
	was     Type            // what those before it are
}

// last returns the statement that a block ends with, also if it is in another one.
func last(b *syntax.Block) syntax.Stmt {
	for i := len(b.Stmts) - 1; i >= 0; i-- {
		switch s := b.Stmts[i].(type) {
		case *syntax.EmptyStmt:
			continue
		case *syntax.Block:
			if len(s.Stmts) > 0 {
				return last(s)
			}
			return s
		default:
			return s
		}
	}
	return nil
}

// add takes down that the branch b gives a value of type t, which is Void if it has none.
func (y *tails) add(b *syntax.Block, t Type) {
	switch s := last(b).(type) {
	case *syntax.ExprStmt:
		if t == Void {
			y.blank = append(y.blank, b)
		} else if t != nil {
			y.list = append(y.list, tail{s.X, s.X, t})
		}
	case *syntax.Return: // several values
		if t != nil {
			y.list = append(y.list, tail{s, nil, t})
		}
	case *syntax.BadStmt:
	default:
		y.lacking = append(y.lacking, b)
	}
}

// join is the type of a value that is one of type was until now, or one of type t, which is the
// last that was added. alike tells that nothing says what type it has to be of.
func (c *checker) join(y *tails, was, t Type, alike bool) Type {
	all := c.merge(was, t)
	if y.clash > 0 || len(y.list) < 2 || was == nil || t == nil {
		return all
	}
	if all == nil && t != Void && was != Void || alike && (c.onlyOneRefers(y, was, t) || c.besideRune(was, t)) {
		y.clash, y.was = len(y.list)-1, was
		return nil
	}
	return all
}

// onlyOneRefers reports whether only one of the last two values of y is a reference, to what the
// other is.
func (c *checker) onlyOneRefers(y *tails, was, t Type) bool {
	p, one := c.under(was).(*Pointer)
	q, other := c.under(t).(*Pointer)
	if one == other || one && !identical(p.Elem, t) || other && !identical(q.Elem, was) {
		return false
	}
	for _, e := range y.list[len(y.list)-2:] {
		if e.x == nil || c.isReference(e.x) {
			return false
		}
	}
	return true
}

// besideRune reports whether one of the types of two numbers is that of characters, and the other
// has decimals.
func (c *checker) besideRune(s, t Type) bool {
	s, t = c.under(s), c.under(t)
	return s == Rune && isFloat(t) || t == Rune && isFloat(s)
}

// gathered reports what is wrong with the values that the branches of x give, for something that
// expects one of type want, if it is known.
func (c *checker) gathered(x syntax.Expr, y *tails, want Type) {
	if c.silent() {
		return
	}
	m, isMatch := x.(*syntax.Match)
	if len(y.list) > 0 {
		for _, b := range y.blank {
			c.noLast(b)
		}
	}
	if c.arrow == x { // by a lambda, which may be for what it does
		return
	}
	if f, ok := x.(*syntax.If); ok && f.Branches[len(f.Branches)-1].Cond != nil {
		c.errorf(syntax.Span{P: int32(f.Pos()), E: int32(f.Pos()) + 2}, "else", "an `if` used as a value needs an `else`")
	}
	for _, b := range y.lacking {
		s := last(b)
		if isMatch && len(y.list) == 0 && !isAssignment(s) { // V takes it for one whose value is not used
			continue
		}
		at := syntax.Node(s)
		if s == nil {
			at = syntax.Span{P: int32(b.Pos()), E: int32(b.Pos()) + 1}
		}
		c.rule(at, Error, "branch-value", "this branch must end with a value, or leave with `return`, `continue`, `break` or `panic()`")
	}
	if want != nil && known(want) && !isVoid(want) {
		if c.misfitsIn(y, want, isMatch) {
			return
		}
	} else if isMatch {
		c.numbersAfter(m, y)
	}
	if y.clash > 0 && (want == nil || isMatch) {
		e := y.list[y.clash]
		c.unlikeBefore(e, y.was, y.clash)
	}
}

func isAssignment(s syntax.Stmt) bool {
	switch s.(type) {
	case *syntax.AssignStmt, *syntax.DefineStmt:
		return true
	}
	return false
}

// byAddress reports x, of type at, which is a reference to a key of a map instead of the key.
func (c *checker) byAddress(x syntax.Expr, key, at Type) bool {
	p, ok := c.under(at).(*Pointer)
	if !ok || !known(key) || !known(p) || isAddress(c.under(key)) || c.isReference(x) || !identical(c.under(p.Elem), c.under(key)) || !c.ruled() || len(c.tparams) > 0 {
		return false
	}
	c.errorf(x, "mismatch", "the keys of this map are `"+c.fmt(key)+"`, not `"+c.fmt(at)+"`: give the value, with `*`")
	return true
}

// unlikeBefore reports e, the value of the branch i, which cannot be a was as the ones before it.
func (c *checker) unlikeBefore(e tail, was Type, i int) {
	before := "the first one"
	if i > 1 {
		before = "the ones before it"
	}
	c.mistake(e.n, "mismatch", "this branch gives `"+c.fmt(settle(e.t))+"`, and "+before+" `"+c.fmt(settle(was))+"`")
}

// misfitsIn looks at the values of branches that have no type together where one of type want is
// expected. It reports the first that cannot be it, and is true if there is no more to say.
func (c *checker) misfitsIn(y *tails, want Type, isMatch bool) bool {
	if y.clash == 0 {
		return true
	}
	inner, wrapped := unwrap(c.option(want))
	if wrapped && !isMatch { // V says nothing of an `if` there
		return true
	}
	for _, e := range y.list {
		if e.t == Nil || e.t == None && wrapped || c.isError(e.t) && wrapped || c.assignable(want, e.t) || e.x != nil && c.byReference(e.x, want, e.t, "return value") {
			continue
		}
		c.mistake(e.n, "mismatch", "this branch must give `"+c.fmt(inner)+"`, not `"+c.fmt(settle(e.t))+"`"+c.whyNot(inner, e.t))
		break
	}
	return true
}

// numbersAfter reports the numbers that the branches of a `match` give where nothing says what they are:
// the first one decides, and V only takes some of the others after it.
func (c *checker) numbersAfter(m *syntax.Match, y *tails) {
	if y.clash > 0 && !isNumber(c.under(y.list[0].t)) || len(y.list) < 2 || c.unit.File.Translated {
		return
	}
	first := y.list[0]
	converted := -1 // the first one that says its type
	for i, e := range y.list {
		if e.x == nil || !known(e.t) || !isNumber(c.under(e.t)) {
			return
		}
		if call, ok := e.x.(*syntax.Call); ok && converted < 0 && c.isType(call.Fn) {
			converted = i
		}
	}
	for i, e := range y.list[1:] {
		call, isCall := e.x.(*syntax.Call)
		says := isCall && c.isType(call.Fn)
		switch {
		case converted == 0 && e.t == IntLit && c.isNegative(e.x) && isUnsigned(c.under(first.t)):
			c.reject(e.n, "overflow", "a `"+c.fmt(first.t)+"`, as the first branch gives, cannot be negative")
			return
		case says && converted == 0 && !identical(first.t, e.t),
			i+1 == converted && first.t == IntLit && e.t != Int && e.t != I32,
			isFloat(c.under(e.t)) && !isFloat(c.under(first.t)),
			isFloat(c.under(first.t)) && c.under(e.t) == Rune:
			c.unlikeBefore(e, first.t, 1)
			return
		case converted == 0 && e.t == IntLit:
			told := c.told()
			if c.inRange(e.x, first.t, toConvert); c.told() > told {
				return
			}
		}
	}
}

// endOf returns the value of type t that a block ends with.
func endOf(b *syntax.Block, t Type) tail {
	switch s := last(b).(type) {
	case *syntax.ExprStmt:
		return tail{s.X, s.X, t}
	case *syntax.Return:
		return tail{s, nil, t}
	}
	return tail{}
}

// orUnused is orValue for an `or` whose value nothing takes, which V asks for a value of that type
// if it has any.
func (c *checker) orUnused(x *syntax.OrExpr, inner Type) {
	if c.silent() || !known(inner) || isVoid(inner) {
		return
	}
	s, ok := last(x.Body).(*syntax.ExprStmt)
	if !ok {
		return
	}
	t := c.info.typeOf(s.X)
	if call, ok := s.X.(*syntax.Call); ok && (c.neverReturns(call.Fn) || !known(t)) || c.orValue(x, tail{s.X, s.X, t}, inner, nil) {
		return
	}
	if value, _ := unwrap(t); known(t) && t != Void && t != None && t != Nil && !c.isError(t) && !c.assignable(inner, value) && !c.unlimitedBody() {
		c.errorf(s.X, "or-value", "this `or` must give `"+c.fmt(inner)+"`, as what is before it, not `"+c.fmt(settle(t))+"`")
	}
}

func (c *checker) isNegative(x syntax.Expr) bool {
	w, ok := writtenIn(x)
	return ok && w.minus && w.n > 0
}

func isUnsigned(t Type) bool { num, _ := numeric(t); return num == unsigned && t != Rune }

// orValue reports the value that the block of x ends with, if it cannot be that of x.X, which is
// of type inner. outer is what is expected from x, where something is.
func (c *checker) orValue(x *syntax.OrExpr, e tail, inner, outer Type) (told bool) {
	if c.silent() || len(c.tparams) > 0 || !known(inner) || isVoid(inner) || e.t == nil || e.t == Void || c.unit.File.Translated {
		return false
	}
	if want, ok := inner.(*Tuple); ok {
		got, ok := e.t.(*Tuple)
		if !ok {
			return false
		}
		if len(want.Elems) != len(got.Elems) {
			c.errorf(e.n, "or-value", "this `or` must give "+count(len(want.Elems), "value")+", as `"+sourceOf(x.X)+"`, not "+strconv.Itoa(len(got.Elems)))
			return true
		}
		for i, t := range got.Elems {
			if known(t) && !c.assignable(want.Elems[i], t) {
				c.errorf(e.n, "or-value", "this `or` must give `"+c.fmt(want)+"`, not `"+c.fmt(settle(got))+"`")
				return true
			}
		}
		return false
	}
	if e.x == nil {
		return false
	}
	v := bare(e.x)
	returned := c.fn != nil && c.handed == x
	opt, maybe := c.option(outer).(*Option)
	if returned && !maybe {
		opt, maybe = c.option(c.fn.ret).(*Option)
	}
	what := "`" + c.fmt(settle(e.t)) + "`"
	switch t := e.t.(type) {
	case *Option:
		if maybe && !returned && c.assignable(opt.Elem, inner) && c.assignable(opt.Elem, t.Elem) || c.assignable(inner, t) {
			return false
		}
	case *Result:
		if returned {
			return false
		}
	case *Basic:
		if t == None {
			if maybe && c.assignable(opt.Elem, inner) || c.assignable(inner, None) {
				return false
			}
			what = "`none`"
			break
		}
		if t != Nil {
			return false // the types were compared
		}
		if _, isFn := c.under(inner).(*Fn); isFn || isAddress(c.under(inner)) || c.assignable(inner, Nil) {
			return false
		}
		what = "`nil`"
	case *Named:
		if _, short := v.(*syntax.EnumVal); short && c.isKind(t, EnumObj) {
			name := v.(*syntax.EnumVal).Name.Name
			c.errorf(e.n, "or-value", "V does not know which enum `."+name+"` is of at the end of an `or`: write `"+c.fmt(t)+"."+name+"`")
			return true
		}
		if !c.isError(t) || c.assignable(inner, t) || c.under(inner) == String {
			return false
		}
		if fails, ok := c.option(c.fn.ret).(*Result); ok && (returned || isA[*syntax.Call](v) && c.assignable(fails.Elem, inner)) {
			return false
		}
		what = "an error"
	case *Pointer:
		if u, ok := v.(*syntax.Unary); !ok || u.Op != syntax.Amp || c.isPtr(inner) || !known(t) || c.isInterface(inner) || c.isKind(inner, SumObj) {
			return false
		}
	default:
		return false
	}
	how := ", or leave with `return`, `continue`, `break` or `panic()`"
	c.errorf(e.n, "or-value", "this `or` must give `"+c.fmt(inner)+"`, not "+what+how)
	return true
}

// sourceOf is how x is called in a message, where several values come from it.
func sourceOf(x syntax.Expr) string {
	if call, ok := bare(x).(*syntax.Call); ok {
		return calleeName(call) + "()"
	}
	return "the value before it"
}
