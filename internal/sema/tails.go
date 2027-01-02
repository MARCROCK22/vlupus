package sema

import (
	"slices"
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

	held bool // it is `&` and what an interface is known to hold, which V takes for the value too
	cast bool // it is a reference to a sum type that is known to hold one of its types there, which V gives the value of
}

// tails follows what the branches of an `if` or a `match` give, where something takes it.
type tails struct {
	list    []tail
	blank   []*syntax.Block // the ones that end with a call that gives nothing
	lacking []*syntax.Block // those that end with something else than a value
	clash   int             // the first in list that no type is for together with the ones before it
	was     Type            // what those before it are
	strict  bool            // the first one decides
	several bool            // they are for several variables
	lines   bool            // a branch has more than one line
	free    bool            // V does not compare them
	on      string          // what a `match` asks for its type, 'true' if each of its branches does
}

// last returns the statement that a block ends with, also if it is in another one.
func last(b *syntax.Block) syntax.Stmt {
	for _, s := range slices.Backward(b.Stmts) {
		switch s := s.(type) {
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

// endsWith takes down that the branch b gives a value of type t, which is Void if it has none.
func (c *checker) endsWith(y *tails, b *syntax.Block, t Type) {
	switch s := last(b).(type) {
	case *syntax.ExprStmt:
		if t == Void {
			y.blank = append(y.blank, b)
		} else if t != nil {
			u, ok := s.X.(*syntax.Unary)
			c.keepsEnd(s.X, y.strict && (y.on == "true" || y.on == path(s.X)))
			y.list = append(y.list, tail{s.X, s.X, t, ok && u.Op == syntax.Amp && c.fromInterface(u.X), c.casts > 0 && isA[*Pointer](c.under(t)) && c.isSum(deref(t)) && c.isCast(s.X)})
		}
	case *syntax.Return: // several values
		if t != nil {
			y.list = append(y.list, tail{n: s, t: t})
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
	if a, ok := all.(*Tuple); ok && slices.Contains(a.Elems, nil) && known(was) && known(t) {
		all = nil
	}
	if y.clash > 0 || len(y.list) < 2 || was == nil || t == nil {
		return all
	}
	if n := len(y.list); (y.list[n-1].held || y.list[n-2].held) && identical(deref(was), deref(t)) {
		return all
	}
	if r := c.refersToSum(was, t); r != nil {
		if of := deref(r); identical(of, deref(was)) && identical(of, deref(t)) { // it gives the value of the other one too
			return of
		}
		return r
	}
	if n := len(y.list); !y.strict && isAddress(c.under(was)) != isAddress(c.under(t)) && identical(deref(was), deref(t)) && (c.heldStruct(y.list[n-1].x) || c.heldStruct(y.list[n-2].x)) {
		if isAddress(c.under(was)) { // both are references for V
			return was
		}
		return t
	}
	if p, ok := was.(*Pointer); ok && y.strict && identical(p.Elem, t) && c.heldStruct(y.list[len(y.list)-1].x) && !follows(y.list[len(y.list)-1].x) {
		return was
	}
	if p, ok := was.(*Pointer); ok && !y.strict && identical(p.Elem, t) && c.foreignNumber(t) {
		return was
	}
	if p, ok := was.(*Pointer); ok && !y.strict && c.isInterface(p.Elem) && identical(p.Elem, t) { // V makes a reference of the other one
		return was
	}
	_, several := was.(*Tuple)
	if _, too := t.(*Tuple); y.free || several != too && (!y.several || y.lines) { // V takes values that are each in a line
		return all
	}
	if all == nil && t != Void && was != Void || farther(was, t) || alike && c.optionBeside(y) || alike && (c.onlyOneRefers(y, was, t) || c.besideRune(was, t) || y.strict && c.isSum(t) && !c.isSum(was) && !c.isInterface(was) && known(was) && !isOptionOf(was, t)) {
		y.clash, y.was = len(y.list)-1, was
		return nil
	}
	return all
}

// isOptionOf reports whether o is an option of t.
func isOptionOf(o, t Type) bool {
	opt, ok := o.(*Option)
	return ok && identical(opt.Elem, t)
}

// optionBeside reports whether the last of several values of y and some of those before it, at the same
// place, are an option and what that can have.
func (c *checker) optionBeside(y *tails) bool {
	n := len(y.list) - 1
	last, ok := y.list[n].t.(*Tuple)
	if !ok {
		return false
	}
	for _, e := range y.list[:n] {
		one, too := e.t.(*Tuple)
		if !too || len(one.Elems) != len(last.Elems) {
			continue
		}
		for i, a := range one.Elems {
			b := last.Elems[i]
			if known(a) && known(b) && isOption(a) != isOption(b) && a != None && b != None {
				return true
			}
		}
	}
	return false
}

// decidesAlone reports whether V reads x without thinking of want, the type it is converted to or the
// one of the number beside it: the branches of a `match` have to agree by themselves, and those of an
// `if` too if an interface is wanted.
func (c *checker) decidesAlone(x syntax.Expr, want Type) bool {
	switch bare(x).(type) {
	case *syntax.Match:
		return !c.isSum(want) && !c.isKind(want, EnumObj)
	case *syntax.If:
		return c.isInterface(want)
	}
	return false
}

// covering returns the type of a branch of an `if` that can be what all the others give.
func (c *checker) covering(y *tails) Type {
	for _, e := range y.list {
		if c.isSum(e.t) || c.isInterface(e.t) {
			if !slices.ContainsFunc(y.list, func(o tail) bool { return !c.assignable(e.t, o.t) }) {
				return e.t
			}
		}
	}
	return nil
}

// onlyOneRefers reports whether only one of the last two values of y is a reference, to what the
// other is.
func (c *checker) onlyOneRefers(y *tails, was, t Type) bool {
	p, one := c.under(was).(*Pointer)
	q, other := c.under(t).(*Pointer)
	if !y.strict && (one && c.foreignNumber(p.Elem) || other && c.foreignNumber(q.Elem)) {
		return false
	}
	if one == other || one && !identical(p.Elem, t) || other && (!identical(q.Elem, was) || y.strict && c.isSum(was)) {
		return false
	}
	for _, e := range y.list[len(y.list)-2:] {
		if e.x == nil || c.isReference(e.x) {
			return false
		}
	}
	return true
}

// farther reports whether s and t are references to the same, one of them through more of them:
// &T and &&T, or T and &&T.
func farther(s, t Type) bool {
	n := 0
	a, far := s.(*Pointer)
	b, farToo := t.(*Pointer)
	for ; far && farToo; n++ {
		s, t = a.Elem, b.Elem
		a, far = s.(*Pointer)
		b, farToo = t.(*Pointer)
	}
	if far {
		s, n = a.Elem, n+1
		if a, far = s.(*Pointer); far {
			s, n = a.Elem, n+1
		}
	} else if farToo {
		t, n = b.Elem, n+1
		if b, farToo = t.(*Pointer); farToo {
			t, n = b.Elem, n+1
		}
	} else {
		return false
	}
	return n > 1 && known(s) && identical(s, t)
}

// besideRune reports whether one of the types of two numbers is that of characters, and the other
// has decimals.
func (c *checker) besideRune(s, t Type) bool {
	s, t = c.under(s), c.under(t)
	return s == Rune && isFloat(t) || t == Rune && isFloat(s)
}

// lastsAgree reports the branches of x, a `match` that gives several values, whose last ones are
// numbers of different types. V only compares those, and only if they are written with their types.
func (c *checker) lastsAgree(x syntax.Expr) {
	m, ok := bare(x).(*syntax.Match)
	if !ok || c.silent() || c.info == nil {
		return
	}
	var of Type
	for i, b := range m.Branches {
		all := severalOf(b.Body)
		if len(all) == 0 {
			return
		}
		v := bare(all[len(all)-1])
		call, isCall := v.(*syntax.Call)
		t := c.info.typeOf(v)
		cast := isCall && c.mayConvert(call) && isNumber(c.under(t))
		switch l, isLit := v.(*syntax.Lit); {
		case i == 0 && (cast || isLit && l.Kind == syntax.Number && t == IntLit):
			of = t
		case i == 0:
			return
		case cast && (of == IntLit && c.under(t) != Int && c.under(t) != I32 || of != IntLit && !identical(of, t)):
			c.rule(v, Error, "branch-value", "the last value of this branch is `"+c.fmt(t)+"`, and that of the first one is `"+c.fmt(settle(of))+"`")
			return
		case cast && of == IntLit:
			return
		}
	}
}

// gathered reports what is wrong with the values that the branches of x give, for something that
// expects one of type want, if it is known.
func (c *checker) gathered(x syntax.Expr, y *tails, want Type) {
	if c.silent() {
		return
	}
	_, isMatch := x.(*syntax.Match)
	for _, b := range blocksOf(x) {
		if all := severalOf(b); c.info != nil {
			if i := slices.IndexFunc(all, func(x syntax.Expr) bool { return c.info.typeOf(x) == Void }); i >= 0 {
				c.noValue(all[i])
			}
		}
	}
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
	if f, ok := x.(*syntax.If); ok {
		for _, b := range f.Branches {
			if s, ok := last(b.Body).(*syntax.ExprStmt); ok && b.Cond != nil && isA[*syntax.Lambda](bare(s.X)) {
				c.mistake(s.X, "misplaced", "V does not know what a function written like this takes in a branch of an `if`: write it as in `fn (a int) int { ... }`")
			}
		}
	}
	if isMatch && len(y.list) == 0 && len(y.blank) == 0 && len(y.lacking) > 0 && !slices.ContainsFunc(y.lacking, func(b *syntax.Block) bool { return last(b) != nil }) {
		c.rule(syntax.Span{P: int32(x.Pos()), E: int32(x.Pos()) + 5}, Error, "branch-value", "no branch of this `match` gives a value")
		return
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
	if f, ok := x.(*syntax.If); ok && (want == nil || known(want) && !isVoid(want)) && c.oddChain(f, y, want) || c.onlyNones(x, y, want, isMatch) || c.oddCast(x, y) || want != nil && (isMatch && c.firstOnly(x, y, want) || !isMatch && c.refersLater(x, y, want)) {
		return
	}
	if want != nil && known(want) && !isVoid(want) {
		if c.handed == x && c.unconverted(y, want) || c.nullBranch(x, y, want, isMatch) || c.filled == x && c.noneInMatch(x, want, false) {
			return
		}
		if c.misfitsIn(x, y, want, isMatch) || !isMatch && (c.element == x || c.blocked(x)) && y.clash == 0 && c.oddRefers(x, y, false) {
			return
		}
	} else if want == nil && y.clash == 0 && c.oddRefers(x, y, isMatch) {
		return
	} else if isMatch {
		c.numbersAfter(y)
	}
	if y.clash > 0 && (want == nil || isMatch) {
		if !isMatch {
			c.mixed(x)
		}
		if e := y.list[y.clash]; !c.leftUnhandled(e) && !c.leftUnhandled(y.list[y.clash-1]) && !(y.several && c.toldUnhandled(x)) {
			c.unlikeBefore(e, y.was, y.clash)
		}
	} else if want == nil && y.clash == 0 {
		c.oddBranch(y, isMatch)
	}
}

// oddBranch reports the value of a branch of y that V refuses next to that of the first one, or that it takes and
// does not compile.
func (c *checker) oddBranch(y *tails, isMatch bool) {
	if !c.plainlyOrUnsafe() || len(c.tparams) > 0 || len(y.list) < 2 {
		return
	}
	if !slices.ContainsFunc(y.list, func(e tail) bool { return e.t != None }) {
		c.errorf(y.list[0].n, "mismatch", "every branch gives `none`: one has to give a value, or be an option such as `?int(none)`")
		return
	}
	first := y.list[0]
	for i, e := range y.list[1:] {
		if lit, ok := bare(e.x).(*syntax.ArrayLit); ok && lit.Fixed { // V does not look at the one before
			e.t = c.typeQuietly(lit)
		}
		if first.t == None {
			first = e
		} else if !isMatch && first.x != nil && e.x != nil && (c.heldStruct(first.x) && !follows(first.x) && isAddress(c.under(e.t)) || c.heldStruct(e.x) && !follows(e.x) && isAddress(c.under(first.t))) && identical(deref(first.t), deref(e.t)) { // V has the reference that is in the interface
			continue
		} else if isMatch && e.x != nil && c.heldStruct(e.x) && !follows(e.x) && isAddress(c.under(first.t)) && identical(deref(first.t), deref(e.t)) {
			continue // V has the reference that the interface keeps
		} else if c.refersToSum(first.t, e.t) != nil || !isMatch && c.foreignNumber(deref(first.t)) && identical(deref(first.t), deref(e.t)) {
			continue
		} else if e.t != None && e.x != nil && first.x != nil && known(first.t) && known(e.t) &&
			!((first.held || e.held || isMatch && c.isSum(first.t) && !c.isPtr(first.t) && !takesAddressOf(e.x)) && identical(deref(first.t), deref(e.t))) && (c.standsApart(first.t, e.t, isMatch) || !isFloat(c.under(first.t)) && c.tooWide(first.t, e.t)) {
			c.unlikeBefore(e, first.t, i+1)
			return
		}
	}
}

// standsApart reports whether b cannot be what one branch gives when another one before it gives a.
func (c *checker) standsApart(a, b Type, isMatch bool) bool {
	ua, ub := c.under(a), c.under(b)
	for _, p := range [][2]Type{{a, b}, {b, a}} {
		if n, ok := c.under(p[0]).(*Named); ok && c.isSum(n) && (isAddress(c.under(p[1])) || c.under(p[1]) == Nil) {
			return !c.listsReference(n, p[1], map[*Object]bool{})
		}
	}
	if na, nb := ua == Nil || ua == Voidptr, ub == Nil || ub == Voidptr; na && nb {
		return false
	} else if na != nb {
		other := ua
		if na {
			other = ub
		}
		if isA[*Fn](other) {
			return isMatch && nb
		}
		return !isAddress(other)
	}
	if o, ok := ua.(*Option); ok && known(o.Elem) { // V follows the type of the first one, and takes what it can have
		if p, both := ub.(*Option); both {
			b = p.Elem
		}
		return c.interfaceOf(o.Elem) == nil && isAddress(c.under(o.Elem)) != isAddress(c.under(b)) && !isA[*Fn](c.under(b)) && !isA[*Chan](c.under(b))
	}
	if n, o := c.iface(a); o != nil && isMatch {
		return c.isStruct(deref(ub)) && !identical(n, b)
	} else if n, o := c.iface(b); o != nil && c.interfaceOf(a) == nil {
		return c.isStruct(deref(ua)) && !identical(n, a)
	}
	for _, p := range [][2]Type{{a, b}, {b, a}} {
		if n, ok := c.under(p[0]).(*Named); ok && c.isSum(n) && isNumber(c.under(p[1])) {
			return !c.listsType(n, settle(p[1]), map[*Object]bool{})
		}
	}
	if isAddress(ua) != isAddress(ub) && c.interfaceOf(a) == nil && !isA[*Fn](ua) && !isA[*Fn](ub) && !isA[*Chan](ua) && !isA[*Chan](ub) {
		return true
	}
	la, isList := ua.(*Array)
	lb, isFixed := ub.(*Fixed)
	if isList && isFixed {
		return !identical(settle(la.Elem), settle(lb.Elem))
	}
	return isMatch && isFloat(ua) && ua != F32 && ub == Usize
}

// unconverted reports the branches y of an `if` or a `match` that a function returns, if one of them gives
// several values with a call and those are not of the types that the function gives: V converts none.
func (c *checker) unconverted(y *tails, want Type) bool {
	if !c.plain() {
		return false
	}
	for _, e := range y.list {
		if e.x == nil {
			if c.endsInOption(e.t) && c.endsInOption(want) {
				c.mistake(e.n, "mismatch", "V cannot return several values from a branch if the last one is an option: write `return` before them, and not before the `if` or the `match`")
				return true
			}
			continue
		}
		if w, g := c.mustConvert(want, e.t, true); w != nil {
			c.mistake(e.x, "mismatch", "return value: expected `"+c.fmt(want)+"`, not `"+c.fmt(e.t)+"`: V does not convert `"+c.fmt(g)+"` to `"+c.fmt(w)+"` here")
			return true
		}
	}
	return false
}

// endsInOption reports whether t is of several values, and the last one is an option.
func (c *checker) endsInOption(t Type) bool {
	if r, ok := c.option(t).(*Result); ok {
		t = r.Elem
	}
	several, ok := t.(*Tuple)
	if !ok || len(several.Elems) == 0 {
		return false
	}
	last := several.Elems[len(several.Elems)-1]
	return last == None || isOption(c.option(last))
}

// leftUnhandled reports whether e is the result of a call whose error is for nobody, which was told.
func (c *checker) leftUnhandled(e tail) bool {
	if _, fails := e.t.(*Result); !fails || e.x == nil || c.info == nil {
		return false
	}
	return slices.ContainsFunc(c.info.diags, func(d Diag) bool { return d.Code == "unhandled" && d.Span.End() == e.x.End() })
}

// toldUnhandled reports whether something in x was told to be an option or a result that nobody opens.
func (c *checker) toldUnhandled(x syntax.Expr) bool {
	return c.info != nil && slices.ContainsFunc(c.info.diags, func(d Diag) bool {
		return d.Code == "unhandled" && x.Pos() <= d.Span.Pos() && d.Span.End() <= x.End()
	})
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
	c.mistake(e.n, "mismatch", "this branch gives `"+c.fmt(settled(e.t))+"`, and "+before+" `"+c.fmt(settled(was))+"`")
}

// settled is settle for each of several values too.
func settled(t Type) Type {
	several, ok := t.(*Tuple)
	if !ok {
		return settle(t)
	}
	all := &Tuple{}
	for _, e := range several.Elems {
		all.Elems = append(all.Elems, settle(e))
	}
	return all
}

// valueAmong returns the first branch of x that gives a value, where others give references to one and a reference is expected: V
// does not take its address. An interface can be among them, unless a `match` begins with a reference.
func (c *checker) valueAmong(x syntax.Expr, y *tails, want Type, wrapped, isMatch bool) *tail {
	p, ok := c.under(want).(*Pointer)
	if !ok || !c.plainlyOrUnsafe() || c.foreignSum(p.Elem) || !(c.isStruct(p.Elem) || c.isSum(p.Elem) || isMatch && c.interfaceOf(p.Elem) != nil) {
		return nil
	}
	if y := c.taken(x); y != nil && (wrapped || c.isStruct(p.Elem) || isAddress(c.under(c.info.typeOf(y)))) { // V goes by that one
		return nil
	}
	var value *tail
	refs := 0
	for i := range y.list {
		switch e := &y.list[i]; {
		case e.t == nil || !known(e.t) || e.held || e.x != nil && c.keptThere(e.x):
			return nil
		case e.t == Nil || e.t == None || isVoid(e.t) || c.isError(e.t):
		case isAddress(c.under(e.t)), c.interfaceOf(p.Elem) != nil && e.x != nil && c.isLent(e.x):
			refs++
		case !c.assignable(p.Elem, e.t) || e.x != nil && c.isHeld(e.x):
			return nil
		case value == nil && refs == 0 && c.interfaceOf(p.Elem) != nil:
			return nil
		case value == nil:
			value = e
		}
	}
	if refs == 0 {
		return nil
	}
	return value
}

// numberAmong returns the first branch that gives a number that is written, where others give a reference and one is wanted.
func (c *checker) numberAmong(y *tails, want Type) *tail {
	if p, ok := c.under(want).(*Pointer); !ok || c.opaque(p) || !c.plainlyOrUnsafe() || c.refersToSum(p, IntLit) != nil {
		return nil
	}
	refs := slices.ContainsFunc(y.list, func(e tail) bool { return e.t != Nil && e.t != None && known(e.t) && isA[*Pointer](c.under(e.t)) })
	i := slices.IndexFunc(y.list, func(e tail) bool { return e.t == IntLit || e.t == FloatLit })
	if !refs || i < 0 {
		return nil
	}
	return &y.list[i]
}

// misfitsIn looks at the values of branches that have no type together where one of type want is
// expected. It reports the first that cannot be it, and is true if there is no more to say.
func (c *checker) misfitsIn(x syntax.Expr, y *tails, want Type, isMatch bool) bool {
	if n, ok := c.under(want).(*Named); ok && isMatch && c.handed == x && c.isSum(want) {
		for _, e := range y.list {
			if isNumber(c.under(e.t)) && e.t != IntLit && !c.listsType(n, settle(e.t), map[*Object]bool{}) {
				c.mistake(e.n, "mismatch", "this branch must give a variant of `"+c.fmt(want)+"`, which `"+c.fmt(settle(e.t))+"` is not")
				return true
			}
		}
	}
	inner, wrapped := unwrap(c.option(want))
	_, result := c.option(want).(*Result)
	for _, e := range y.list {
		if result && e.t == None && c.handed == x && !c.assignable(inner, None) && c.plain() {
			c.errorf(e.n, "return", "a result needs an error, as in `error('...')`, and this branch gives `none`")
			return true
		}
	}
	if e := c.oddAmong(x, y, inner, wrapped, isMatch); e != nil {
		how := ""
		if e.held {
			c.refersTwice(e)
			return true
		} else if isAddress(c.under(inner)) && follows(e.x) {
			how = ": write it without the `*`"
		} else if isAddress(c.under(inner)) && c.heldStruct(e.x) {
			how = ": V takes none to what can change from a `match`, and does from an `if`"
		} else if isAddress(c.under(e.t)) || c.heldStruct(e.x) {
			how = ": give the value, with `*`"
		} else if c.interfaceOf(inner) != nil && c.interfaceOf(e.t) != nil { // it is another one that gives something else
			for i := range y.list {
				if o := &y.list[i]; o.x != nil && c.interfaceOf(o.t) == nil && known(o.t) && o.t != None && o.t != Nil && !isVoid(o.t) {
					e = o
				}
			}
			if c.interfaceOf(e.t) != nil {
				c.mistake(x, "mismatch", "V takes no interface from a `match` for one of several values: write an `if`, or give it a name before")
				return true
			}
			how = ": convert it, as in `" + c.fmt(inner) + "(" + c.text(e.x) + ")`"
		} else if c.interfaceOf(inner) != nil {
			how = ": convert it, as in `" + c.fmt(inner) + "(" + c.text(e.x) + ")`"
		}
		c.mistake(e.n, "mismatch", "this branch must give `"+c.fmt(inner)+"`, not `"+c.fmt(settle(e.t))+"`"+how)
		return true
	}
	if e := c.valueAmong(x, y, inner, wrapped, isMatch); e != nil {
		c.mistake(e.n, "mismatch", "this branch must give `"+c.fmt(inner)+"`, not `"+c.fmt(settle(e.t))+"`")
		return true
	}
	if e := c.numberAmong(y, inner); e != nil {
		c.mistake(e.n, "mismatch", "this branch must give `"+c.fmt(inner)+"`, not `"+c.fmt(settle(e.t))+"`")
		return true
	}
	if y.clash == 0 {
		return true
	}
	chosen := c.taken(x) // the other one is as if it was not there
	for _, e := range y.list {
		if e.x != nil && (c.furtherAway(e.x, inner, e.t, branched) || result && c.isError(e.t) && !c.isError(inner) && c.furtherAway(e.x, c.ierror(), e.t, branched)) {
			break
		}
		if isAddress(c.under(inner)) && e.x != nil && (c.keptThere(e.x) || c.heldStruct(e.x)) || chosen != nil && e.x != chosen && isAddress(c.under(inner)) || e.t == Nil || e.t == None && wrapped || c.isError(e.t) && result || c.assignable(want, e.t) || e.x != nil && c.byReference(e.x, want, e.t, "return value") {
			continue
		}
		what := "`" + c.fmt(inner) + "`"
		if isVoid(inner) {
			what = "nothing"
		}
		c.mistake(e.n, "mismatch", "this branch must give "+what+", not `"+c.fmt(settled(e.t))+"`"+c.whyNot(inner, e.t))
		break
	}
	return true
}

// numbersAfter reports the numbers that the branches of a `match` give where nothing says what they are:
// the first one decides, and V only takes some of the others after it.
func (c *checker) numbersAfter(y *tails) {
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
			if c.inRange(e.x, first.t, toConvert); c.failed(told) {
				return
			}
		}
	}
}

// endOf returns the value of type t that a block ends with.
func endOf(b *syntax.Block, t Type) tail {
	switch s := last(b).(type) {
	case *syntax.ExprStmt:
		return tail{n: s.X, x: s.X, t: t}
	case *syntax.Return:
		return tail{n: s, t: t}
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
	if or := emptyOr(s.X); or != nil && c.plain() {
		if of, fails := unwrap(c.option(c.info.typeOf(or.X))); fails && known(of) && !isVoid(of) {
			c.lacksOr(or.Body, of)
			return
		}
	}
	if call, ok := s.X.(*syntax.Call); ok && (c.neverReturns(call.Fn) || !known(t)) || c.orValue(x, tail{n: s.X, x: s.X, t: t}, inner, nil) {
		return
	}
	if value, _ := unwrap(t); known(t) && t != Void && t != None && t != Nil && !c.isError(t) && !c.assignable(inner, value) && !c.unlimitedBody() {
		c.errorf(s.X, "or-value", "this `or` must give `"+c.fmt(inner)+"`, as what is before it, not `"+c.fmt(settle(t))+"`")
	}
}

// emptyOr returns the `or {}` without a value that x is, or that an `unsafe` block which is x ends with.
func emptyOr(x syntax.Expr) *syntax.OrExpr {
	if u, ok := x.(*syntax.Unsafe); ok {
		s, ok := last(u.Body).(*syntax.ExprStmt)
		if !ok {
			return nil
		}
		x = s.X
	}
	if or, ok := x.(*syntax.OrExpr); ok && len(or.Body.Stmts) == 0 {
		return or
	}
	return nil
}

func (c *checker) isNegative(x syntax.Expr) bool {
	w, ok := writtenIn(x)
	return ok && w.minus && w.n > 0
}

func isUnsigned(t Type) bool { num, _ := numeric(t); return num == unsigned && t != Rune }

// orValue reports the value that the block of x ends with, if it cannot be that of x.X, which is
// of type inner. outer is what is expected from x, where something is.
func (c *checker) orValue(x *syntax.OrExpr, e tail, inner, outer Type) (told bool) {
	if c.silent() || len(c.tparams) > 0 || !known(inner) || isVoid(inner) || c.unit.File.Translated {
		return false
	}
	_, basic := c.under(inner).(*Basic)
	if v, ok := e.x.(*syntax.EnumVal); ok && e.t == nil && basic {
		c.errorf(e.n, "or-value", "this `or` must give `"+c.fmt(inner)+"`, and `."+v.Name.Name+"` is a value of an enum")
		return true
	}
	if e.t == nil || e.t == Void {
		return false
	}
	if e.x != nil && (c.twiceReferred(e.x, inner, "`or` value") || c.furtherAway(e.x, inner, e.t, anywhere)) {
		return true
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
	returned := c.fn != nil && c.handed == syntax.Expr(x)
	opt, maybe := c.option(outer).(*Option)
	if returned && !maybe {
		opt, maybe = c.option(c.fn.ret).(*Option)
	}
	what := "`" + c.fmt(settle(e.t)) + "`"
	switch t := e.t.(type) {
	case *Option:
		if maybe && !returned && c.filled != syntax.Expr(x) && c.assignable(opt.Elem, inner) && c.assignable(opt.Elem, t.Elem) || c.assignable(inner, t) {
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
		if t != Nil || c.behindRef == x {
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

// saved reads m, the value of a `match` that an `or`, a `?` or a `!` comes after. They are for what is
// matched: subject is the type of that without its error, and nil if it has none.
func (c *checker) saved(m *syntax.Match, want Type, used bool) (t, subject Type) {
	c.rescues, c.rescued = m, nil
	t = c.record(m, c.matchExpr(m, want, used))
	subject, c.rescued = c.rescued, nil
	return t, subject
}

// orMatch reads x, the `or` after the `match` m.
func (c *checker) orMatch(x *syntax.OrExpr, m *syntax.Match, want Type, used bool) Type {
	told := c.told()
	t, subject := c.saved(m, want, used)
	if subject == nil && !c.silent() && known(c.info.typeOf(m.Subject)) && t != nil && len(c.tparams) == 0 && !c.failed(told) {
		c.errorf(syntax.Span{P: int32(m.End()), E: x.Body.P}, "or", "this `or` is never used: it is for what is matched, which is neither an option nor a result")
	}
	s := c.open(x.Body)
	defer c.close(s)
	c.magic("err", c.ierror(), x.Body)
	told = c.told()
	given, ends := c.blockValue(x.Body, subject)
	if ends || c.failed(told) || !known(subject) || isVoid(subject) {
		return t
	}
	if given == Void {
		if lacksValue(x.Body) {
			c.lacksOr(x.Body, subject)
		}
		return t
	}
	if e := endOf(x.Body, given); !c.orValue(x, e, subject, nil) && e.x != nil && given != None && given != Nil && !c.isError(given) {
		c.assign(e.x, subject, given, "`or` value")
	}
	return t
}

// lacksOr reports b, the block of an `or`, which has to end with a value of type t.
func (c *checker) lacksOr(b *syntax.Block, t Type) {
	at := syntax.Node(b)
	if n := len(b.Stmts); n > 0 {
		at = b.Stmts[n-1]
	}
	c.errorf(at, "or-value", "this `or` block must end with a value of type `"+c.fmt(settle(t))+"`, or leave with `return`, `continue`, `break` or `panic()`")
}

// sourceOf is how x is called in a message, where several values come from it.
func sourceOf(x syntax.Expr) string {
	if call, ok := bare(x).(*syntax.Call); ok {
		return calleeName(call) + "()"
	}
	return "the value before it"
}
