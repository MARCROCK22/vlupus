package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// optionNamed returns the alias of an option that t is or has.
func (c *checker) optionNamed(t Type) *Named {
	if o, ok := t.(*Option); ok {
		t = o.Elem
	}
	if n, ok := t.(*Named); ok && isOption(c.option(n)) {
		return n
	}
	return nil
}

// noneForName reports x, of type from, if it is a `none` or an error for a type that is another name of an
// option.
func (c *checker) noneForName(x syntax.Expr, to, from Type, what string) bool {
	if from != None && (what != "return value" || !c.isError(from)) || what == "field default" || !c.plain() {
		return false
	}
	n := c.optionNamed(to)
	if n == nil {
		return false
	}
	c.errorf(x, "mismatch", what+": V does not take this for a `"+c.fmt(n)+"`, only what the option is of: write `"+c.fmt(c.option(n))+"` in place of that name")
	return true
}

// assign reports a value of type from that cannot be stored in a place of type to.
func (c *checker) assign(x syntax.Expr, to, from Type, what string) {
	if from == IntLit {
		c.fitsIn(x, to, what)
	}
	if c.unmixed(x, to, from, what) {
		return
	}
	if from == Void && to != nil && known(to) {
		c.noValue(x)
		return
	}
	if c.noneForName(x, to, from, what) || c.lambdaFor(x, to, what) || c.twiceReferred(x, to, what) || c.furtherAway(x, to, from, anywhere) {
		return
	}
	if (what == "return value" || strings.HasPrefix(what, "field")) && c.toPointer(to) && c.fnAddress(x) { // V takes it here
		return
	}
	switch from {
	case nil, Nil, IntLit, Voidptr:
		if what != "element" && what != "initial value" && what != "value sent" && c.nullFor(x, to) {
			return
		}
		if from == Nil && (what == "assignment" || what == "field default") && c.nilOption(x, to, false) || c.nilFn(x, to, what) {
			return
		}
	}
	if (from == IntLit || isNumber(c.under(from))) && c.notReference(x, to, from, what) || c.noPointer(x, to, from, what) {
		return
	}
	if from == Nil && c.isInterface(to) && strings.HasPrefix(what, "field `") && !isA[*syntax.Unsafe](bare(x)) && c.safely() {
		c.noNull(x, "nil")
		return
	}
	if from == Nil && c.isInterface(to) && (strings.HasPrefix(what, "field `") || what == "field default" && c.plainlyOrUnsafe()) { // V leaves it without a value, and defaults has the other
		return
	}
	if from == Nil && c.isSum(to) && strings.HasPrefix(what, "field `") && c.plainlyOrUnsafe() { // V takes it everywhere else, if a variant is a reference
		c.mistake(x, "mismatch", what+": expected `"+c.fmt(to)+"`, not `"+c.fmt(from)+"`")
		return
	}
	if c.assignable(to, from) {
		if to == Voidptr && c.noAddress(x, from, what) {
			c.errorf(x, "mismatch", what+": expected a pointer, not `"+c.fmt(settle(from))+"`")
			return
		}
		if in := c.heldDeeper(to, from); in != nil && what == "assignment" && c.plain() { // V looks deeper everywhere else
			c.errorf(x, "mismatch", what+": `"+c.fmt(to)+"` holds a `"+c.fmt(settle(from))+"` only inside of `"+c.fmt(in)+"`: convert it, as in `"+c.fmt(in)+"("+c.text(x)+")`")
			return
		}
		if !c.converts(x, to, from, what) {
			c.mistake(x, "mismatch", what+": expected `"+c.fmt(to)+"`, not `"+c.fmt(settle(from))+"`")
			return
		}
		c.unfilled(x, to, what)
		if c.isInterface(to) {
			c.callsNothing(x, from, to)
		}
		return
	}
	if c.byReference(x, to, from, what) || what == "assignment" && c.sumHoldsList(to, from) {
		return
	}
	if r, ok := from.(*Result); ok && c.lets(to, r, what) {
		c.dropped(x, r)
		return
	}
	switch from.(type) {
	case *Result, *Option:
		if inner, _ := unwrap(from); c.assignable(to, inner) {
			if call, ok := x.(*syntax.Call); ok {
				c.unhandled(call, from)
				return
			}
			c.errorf(x, "unhandled", what+": `"+c.fmt(from)+"` must be unwrapped first, for example with `or {}`")
			return
		}
	}
	if what == "assignment" && c.infersFrom(x, to, from) {
		return
	}
	c.errorf(x, "mismatch", what+": expected `"+c.fmt(to)+"`, not `"+c.fmt(settle(from))+"`"+c.whyNot(to, from))
}

// infersFrom reports whether x, of type from, calls a generic function without its types: where it is assigned,
// V takes them from to, and converts the numbers that are given.
func (c *checker) infersFrom(x syntax.Expr, to, from Type) bool {
	switch y := x.(type) {
	case *syntax.Paren:
		return c.given != nil && c.infersFrom(y.X, to, from)
	case *syntax.If:
		for _, b := range y.Branches {
			if len(b.Body.Stmts) == 0 {
				return false
			}
			last, ok := b.Body.Stmts[len(b.Body.Stmts)-1].(*syntax.ExprStmt)
			if !ok || !c.infersFrom(last.X, to, from) {
				return false
			}
		}
		return true
	case *syntax.Call:
		if isA[*syntax.Index](y.Fn) {
			return false
		}
		if o, ok := to.(*Option); ok {
			to = o.Elem
		}
		return !isNumber(from) && identical(c.numberless(to), c.numberless(from))
	}
	return false
}

// numberless is t with int in the place of the numbers that it holds.
func (c *checker) numberless(t Type) Type {
	switch t := t.(type) {
	case *Basic:
		if isNumber(t) {
			return Int
		}
	case *Named:
		args := make([]Type, len(t.Args))
		for i, a := range t.Args {
			args[i] = c.numberless(a)
		}
		return t.with(args)
	case *Array:
		return &Array{c.numberless(t.Elem)}
	case *Map:
		return &Map{c.numberless(t.Key), c.numberless(t.Val)}
	case *Option:
		return &Option{c.numberless(t.Elem)}
	case *Pointer:
		return &Pointer{c.numberless(t.Elem)}
	}
	return t
}

// lets reports whether V does not mind the error that r may be where a value of type to is
// expected: a sum type of a module that is not `main`, or the several values that a function
// returns.
func (c *checker) lets(to Type, r *Result, what string) bool {
	switch t := c.under(to).(type) {
	case *Tuple:
		return what == "return value" && c.assignable(to, r.Elem)
	case *Named:
		if what == "return value" || what == "assignment" || what == "argument" || what == "element" {
			o := c.w.decl(c.pkg, t)
			return o != nil && o.Kind == SumObj && o.Unit.Module != "main" && c.assignable(r.Elem, to)
		}
	}
	return false
}

// readsAs reports whether the code is in an `unsafe` block, where a pointer to a number can be given
// for one to another kind of number. All of them can if any is true.
func (c *checker) readsAs(to, from *Pointer, any bool) bool {
	t, f := c.under(to.Elem), c.under(from.Elem)
	return c.unsafe > 0 && isNumber(t) && isNumber(f) && (any || t != Char && f != Char && (isFloat(t) || !isFloat(f)))
}

// byReference reports whether V takes the address of x by itself where a pointer
// is expected.
func (c *checker) byReference(x syntax.Expr, to, from Type, what string) bool {
	asked := to
	_, result := c.under(to).(*Result)
	to, wrapped := unwrap(c.under(to))
	if wrapped {
		from, _ = unwrap(from)
	}
	p, ok := c.under(to).(*Pointer)
	if !ok {
		t, ok := c.under(to).(*Fn)
		return ok && !wrapped && c.adapts(x, t, from, what)
	}
	if u, ok := x.(*syntax.Unary); ok && u.Op == syntax.Amp && c.isReference(u.X) && c.assignable(p.Elem, from) {
		return true // that of a `mut` parameter is a pointer to a pointer
	}
	if u, ok := x.(*syntax.Unary); ok && u.Op == syntax.Amp && what == "argument" && isA[*Pointer](p.Elem) && isA[*syntax.Ident](u.X) && known(from) && len(c.tparams) == 0 {
		if f, ok := from.(*Pointer); ok && !c.isPtr(f.Elem) && !c.isHeld(u.X) && c.plain() { // it is only one
			return false
		}
	}
	if f, both := c.under(from).(*Pointer); both && !c.isPtr(p.Elem) && !c.isPtr(f.Elem) && !c.refers(p, f) {
		return c.readsAs(p, f, what == "assignment")
	}
	elem := deref(p)
	if inner, wrapped := unwrap(elem); wrapped {
		elem = inner
	}
	if !c.assignable(elem, from) {
		return false
	}
	if in := dumped(x); in != nil && (what == "argument" || what == "return value") && !isAddress(c.under(from)) && c.plainlyOrUnsafe() {
		if c.turning(in) != nil { // V has the reference to the element
			return true
		} else if !wrapped { // what `dump` gives has no address
			return false
		}
	}
	inOption := wrapped && !result && !isAddress(c.under(from)) && c.plainlyOrUnsafe()
	if c.foreignSum(elem) && !isAddress(c.under(from)) && c.plainlyOrUnsafe() {
		return c.givesSum(identical(elem, from), wrapped, what)
	}
	if !isAddress(c.under(from)) && c.plainlyOrUnsafe() {
		if ok, sure := c.refersTo(x, elem, from, wrapped, what); sure {
			return ok
		}
	}
	if y := c.taken(x); y != nil && c.plainlyOrUnsafe() {
		if t := c.info.typeOf(y); t != nil {
			return isAddress(c.under(t)) || c.byReference(y, asked, t, what)
		}
	}
	f := c.forkOf(x)
	if f != nil && f.starred && c.plainlyOrUnsafe() {
		return false
	}
	if f != nil && f.loose > 0 && !f.match && (wrapped || what != "argument") && c.plainlyOrUnsafe() {
		return false
	}
	if f != nil && f.values == 0 && f.held > 0 && c.plainlyOrUnsafe() { // V has the reference that is in the interface
		return true
	}
	if f != nil && f.there > 0 && c.plainlyOrUnsafe() { // V has the value and the reference, but assigns only the first
		return what != "assignment" && (!wrapped || f.values == 0)
	}
	if f != nil && f.values > 0 && c.plainlyOrUnsafe() {
		switch {
		case c.isSum(elem) || c.isStruct(elem): // V takes the address of no branch, and lets a value in two places
			return f.refs == 0 && (what == "argument" && !wrapped || what == "assignment" && wrapped && !f.match)
		case c.interfaceOf(elem) == nil:
		case f.match && what == "return value":
			return false
		case f.match && f.values == f.lent: // they all refer to something
			return true
		case f.match && what == "element":
			return f.refs+f.lent == 0
		case f.match && (f.first || f.lentFirst): // V goes by the first one
			return false
		case f.match && what == "argument":
			return !wrapped
		case f.match && what == "value":
			return true
		case f.match && (what == "assignment" || strings.HasPrefix(what, "field `")):
			return !inOption
		case what == "return value":
			return f.first
		case what == "argument" || what == "element" || what == "value":
			return true
		}
	}
	turned := what == "return value" && c.turning(x) != nil && c.plainlyOrUnsafe()
	looped := turned && !isA[*syntax.Unsafe](bare(x))
	if n, ok := c.under(elem).(*Named); ok {
		switch o := c.w.decl(c.pkg, n); {
		case o == nil:
			return true
		case turned && o.Kind == InterfaceObj: // V gives the value itself, and it does not compile
			return false
		case looped && o.Kind == SumObj:
			return true
		case looped && o.Kind == StructObj:
			return wrapped || c.unsafe > 0
		case o.Kind == InterfaceObj && (what != "return value" || wrapped && !result || isAddress(c.under(from)) || !c.plainlyOrUnsafe()):
			return true
		case o.Kind == InterfaceObj:
			return c.isHeld(x) || c.isReference(x) && !isA[*syntax.Unsafe](bare(x)) && (!result || identical(elem, from))
		case o.Kind == SumObj && wrapped && !result && what == "return value" && !isAddress(c.under(from)) && c.plainlyOrUnsafe():
			return isPlace(bare(x)) || follows(x) || c.isReference(x) || c.isHeld(x) // V makes the reference to a variable only
		case o.Kind == SumObj && strings.HasPrefix(what, "field `") && !isAddress(c.under(from)) && c.plainlyOrUnsafe() && (wrapped && !result && isMade(x) || !wrapped && isA[*syntax.Unsafe](bare(x)) && !c.isHeld(x) && !c.refersHere(x)):
			return false
		case (o.Kind == SumObj || o.Kind == StructObj) && what == "argument" && inOption && isMade(x):
			return false
		case o.Kind == SumObj && (wrapped && !result || !c.plainlyOrUnsafe() || what == "argument" || what == "element"):
			return true
		case o.Kind == SumObj:
			return what != "return value" && (c.isReference(x) && !c.keepsValue(x, from) || c.isHeld(x))
		case o.Kind == StructObj && (what == "assignment" || what == "value" || strings.HasPrefix(what, "field `")) && (!wrapped || what != "assignment" && !result && isMade(x)) && c.keepsValue(x, from):
			return false
		}
	}
	if wrapped && (what == "assignment" || isPlace(x) || follows(x)) {
		return true
	}
	switch what {
	case "argument", "element":
		return true
	case "return value":
		switch y := bare(x).(type) {
		case *syntax.StructLit:
			return isListType(y.Type)
		case *syntax.Call, *syntax.OrExpr, *syntax.AsExpr, *syntax.If, *syntax.Match:
			return false
		}
		return true
	case "assignment":
		if lit, ok := x.(*syntax.ArrayLit); ok && lit.Fixed {
			return true
		}
	}
	return c.isReference(x) || c.isHeld(x)
}

// foreignSum reports whether t is a sum type of a module other than `main` whose declaration is known.
func (c *checker) foreignSum(t Type) bool { return c.isSum(t) && c.sumElsewhere(t) }

// foreignNumber reports whether t is a name that another module gives to a type of numbers.
func (c *checker) foreignNumber(t Type) bool {
	n, ok := t.(*Named)
	return ok && n.Pkg != c.pkg.Key && isNumber(c.under(t)) && !c.isKind(t, EnumObj)
}

// refersToSum returns the one of a and b that is a reference to a sum type of another module, if the other one is a value that V
// takes for it. It is nil if they are something else.
func (c *checker) refersToSum(a, b Type) Type {
	for range 2 {
		if p, ok := c.under(a).(*Pointer); ok && known(b) && !isAddress(c.under(b)) && c.foreignSum(p.Elem) && c.assignable(p.Elem, b) && c.plainlyOrUnsafe() {
			return a
		}
		a, b = b, a
	}
	return nil
}

// givesSum reports whether V makes the reference to a sum type of another module of a value: one of that type itself if same is
// true, and one of its variants if it is not. An option of the reference is wanted if wrapped is true.
func (c *checker) givesSum(same, wrapped bool, what string) bool {
	switch {
	case what == "return value":
		return wrapped
	case what == "argument" && !same:
		return wrapped
	case what == "argument", what == "assignment", what == "element", what == "value", strings.HasPrefix(what, "field"):
		return !same || !wrapped
	case what == "`or` value":
		return !c.orOfMap
	}
	return false
}

// isMade reports whether x is a value that is in no variable, or what `dump` gives.
func isMade(x syntax.Expr) bool {
	switch x := bare(unwrapUnsafe(x)).(type) {
	case *syntax.StructLit, *syntax.Call, *syntax.OrExpr:
		return true
	case *syntax.Builtin:
		return x.Kind == syntax.KwDump
	case *syntax.If:
		return !slices.ContainsFunc(x.Branches, func(b *syntax.IfBranch) bool { return !isMade(lastOf(b.Body)) })
	}
	return false
}

// A fork is what the branches of an `if` or a `match` give where a reference goes.
type fork struct {
	refs, values int  // how many of them give a reference and how many a value
	held         int  // how many of the references are to what an interface is known to hold
	there        int  // how many others are what keptThere tells
	first        bool // the first one gives a reference
	lent         int  // how many of the values are a `mut` parameter, which a `match` takes for a reference to an interface
	lentFirst    bool
	match        bool
	loose        int  // how many of the values are no struct, and an interface is known to hold them
	starred      bool // one of them is what an interface holds, after a `*`: V takes no address of it
}

// forkOf counts what the branches of x give, if it is an `if` or a `match`. It is nil if it is something else, or if nobody knows.
func (c *checker) forkOf(x syntax.Expr) *fork {
	if c.info == nil {
		return nil
	}
	f := &fork{}
	var blocks []*syntax.Block
	switch x := bare(x).(type) {
	case *syntax.If:
		if x.Comptime {
			return nil
		}
		for _, b := range x.Branches {
			blocks = append(blocks, b.Body)
		}
	case *syntax.Match:
		if f.match = true; x.Comptime {
			return nil
		}
		for _, b := range x.Branches {
			blocks = append(blocks, b.Body)
		}
	}
	for _, b := range blocks {
		last := lastOf(b)
		if last == nil {
			continue
		}
		if call, ok := bare(last).(*syntax.Call); ok && c.neverReturns(call.Fn) {
			continue
		}
		switch t := c.info.typeOf(last); {
		case t == nil || !known(t):
			return nil
		case t == Nil || t == None || isVoid(t):
		case isAddress(c.under(t)):
			f.first = f.first || f.refs+f.values == 0
			f.refs++
		case c.keptThere(last):
			f.there++
		case c.heldStruct(last):
			f.first = f.first || f.refs+f.values == 0
			f.refs++
			f.held++
			f.starred = f.starred || follows(last)
		default:
			if c.isLent(last) {
				f.lentFirst = f.lentFirst || f.refs+f.values == 0
				f.lent++
			}
			if c.fromInterface(last) && !c.isStruct(t) {
				f.loose++
			}
			f.values++
		}
	}
	if f.refs+f.values+f.there == 0 {
		return nil
	}
	return f
}

// isLent reports whether x is a `mut` parameter, which is a reference to what the caller has.
func (c *checker) isLent(x syntax.Expr) bool {
	v := c.variable(bare(x))
	return v != nil && v.Refers() && !v.turns
}

// taken is the value of the branch that V takes of x, if it is an `if` with `true` or `false` for its condition. It is nil if it is
// something else.
func (c *checker) taken(x syntax.Expr) syntax.Expr {
	of, ok := bare(x).(*syntax.If)
	if !ok || of.Comptime || len(of.Branches) != 2 || c.info == nil {
		return nil
	}
	is, ok := bare(of.Branches[0].Cond).(*syntax.Lit)
	if !ok || is.Kind != syntax.KwTrue && is.Kind != syntax.KwFalse {
		return nil
	}
	if is.Kind == syntax.KwFalse {
		return lastOf(of.Branches[1].Body)
	}
	return lastOf(of.Branches[0].Body)
}

// keepsValue reports whether x, of type from, is a value in an `unsafe` block, which makes no reference of it.
func (c *checker) keepsValue(x syntax.Expr, from Type) bool {
	return isA[*syntax.Unsafe](bare(x)) && !isAddress(c.under(from)) && !c.isHeld(x) && !c.refersHere(x) && c.plainlyOrUnsafe()
}

// misread reports whether a value of type from, whose address V would give to a function that takes
// a to, is a number that is not stored like the one that the function reads there.
func (c *checker) misread(to, from Type) bool {
	p, ok := c.under(to).(*Pointer)
	if !ok || c.unsafe > 0 || c.unit.File.Translated {
		return false
	}
	a, b := stored(c.under(p.Elem)), stored(c.under(from))
	return a != 0 && b != 0 && a != b
}

// stored tells how a number is in memory: two that are the same there can be read through a pointer
// to the other. It is 0 for what is not a number, or for one that is only written.
func stored(t Type) int {
	num, bits := numeric(t)
	switch {
	case num == notNumber || t == IntLit || t == FloatLit:
		return 0
	case t == Int || t == Isize || t == Usize:
		return 1
	case num == float:
		return bits + 1
	}
	return bits
}

func isListType(x syntax.Expr) bool { _, ok := x.(*syntax.ArrayType); return ok }

// fromInterface reports whether x is known to be of some type by a smart cast from an
// interface, which holds a reference.
func (c *checker) fromInterface(x syntax.Expr) bool {
	p := path(x)
	if c.casts == 0 || p == "" {
		return false
	}
	if _, ok := c.castOf(p); !ok {
		return false
	}
	return c.isInterface(c.whole(x))
}

// dumped returns what x shows with `dump`, nil if it is something else.
func dumped(x syntax.Expr) (of syntax.Expr) {
	for {
		b, ok := bare(unwrapUnsafe(x)).(*syntax.Builtin)
		if !ok || b.Kind != syntax.KwDump || len(b.Args) != 1 {
			return of
		}
		x = bare(b.Args[0])
		of = x
	}
}

// follows reports whether x is what a pointer points to, written with `*`.
func follows(x syntax.Expr) bool {
	u, ok := bare(x).(*syntax.Unary)
	return ok && u.Op == syntax.Star
}

// isPlace reports whether x names something that has an address.
func isPlace(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Paren:
		return isPlace(x.X)
	case *syntax.Ident, *syntax.Selector, *syntax.Index:
		return true
	}
	return false
}

// isReference reports whether x is a `mut` parameter or the like, which V passes
// by reference and lets stand for a pointer.
func (c *checker) isReference(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Ident:
		o, _ := c.local(Plain(x.Name))
		return o != nil && o.Refers()
	case *syntax.Paren:
		return c.isReference(x.X)
	case *syntax.Postfix: // *x++, for the x of a loop
		o := c.variable(x.X)
		return (x.Op == syntax.Inc || x.Op == syntax.Dec) && o != nil && o.ref && !o.captured
	case *syntax.MutExpr:
		return true
	case *syntax.Unsafe:
		return true
	}
	return false
}

// assignable reports whether V accepts a value of type from where to is expected.
// It answers yes when it cannot tell.
func (c *checker) assignable(to, from Type) bool {
	if n, ok := to.(*Named); ok && n.Name == inlineStruct {
		c.tie(n, from, nil)
	}
	return c.assignableDepth(to, from, 0)
}

// takesOther reports whether p and q, the same parameter of two functions, are of different
// types, so that one cannot stand for the other: V does not convert what a function value is
// given. Some of the types of numbers are the same for it.
func (c *checker) takesOther(p, q Param) bool {
	if !known(p.Type) || !known(q.Type) {
		return false
	}
	a, b := c.under(p.Type), c.under(q.Type)
	if (isAddress(a) || p.Mut) != (isAddress(b) || q.Mut) {
		return c.declares(a) && c.declares(b)
	}
	a, b = c.under(deref(a)), c.under(deref(b))
	switch a {
	case Voidptr, Byteptr, Charptr, Char, Rune, Uint, Usize, Isize:
		return false
	}
	switch b {
	case Voidptr, Byteptr, Charptr, Char, Rune, Uint, Usize, Isize:
		return false
	}
	return !identical(a, b) && isNominal(a) && isNominal(b) && c.declares(a) && c.declares(b)
}

func isNominal(t Type) bool {
	switch t.(type) {
	case *Basic, *Named:
		return true
	}
	return false
}

// declares reports whether V knows what t is, which it does not for a type of C.
func (c *checker) declares(t Type) bool {
	switch t := t.(type) {
	case *Named:
		return !t.foreign() && c.w.decl(c.pkg, t) != nil
	case *Pointer, *Array, *Map:
		return true
	case *Basic:
		return t != Nil
	}
	return false
}

// tie records the fields that a struct takes from another, which are those with the same
// name, but for the ones given apart.
func (c *checker) tie(to *Named, from Type, given map[string]bool) {
	n, ok := c.base(from).(*Named)
	if !ok || c.info == nil {
		return
	}
	a, b := c.w.decl(c.pkg, to), c.w.decl(c.pkg, n)
	if a == nil || b == nil || a.Kind != StructObj || b.Kind != StructObj || a.Same(b) {
		return
	}
	for _, f := range c.w.info(a).fields {
		for _, g := range c.w.info(b).fields {
			if f.Name == g.Name && !given[f.Name] {
				c.info.ties = append(c.info.ties, [2]*Object{f, g})
			}
		}
	}
}

// tieVariants records the fields that let m be read through a sum type: all its variants have
// one with that name.
func (c *checker) tieVariants(m *Member) {
	if m.sum == nil || c.info == nil {
		return
	}
	for _, v := range c.w.info(m.sum).variants {
		if x, f := c.find(v, m.Name, false); f == present && x.Obj != nil {
			if !x.Obj.Same(m.Obj) {
				c.info.ties = append(c.info.ties, [2]*Object{m.Obj, x.Obj})
			}
			c.tieVariants(&x)
		}
	}
}

// assignableArg is assignable for arguments, which V also passes by reference.
func (c *checker) assignableArg(to, from Type) bool {
	if c.assignable(to, from) {
		return true
	}
	p, isPtr := c.under(to).(*Pointer)
	f, both := c.under(from).(*Pointer)
	if isPtr && (!both || c.isPtr(p.Elem)) && c.assignable(p.Elem, from) {
		opt, ok := from.(*Option)
		if in := c.optionBehind(p); ok && in != nil && isAddress(c.under(opt.Elem)) && !isAddress(c.under(in)) { // ?&T for &?T
			return false
		}
		return true
	}
	if both && (!isPtr || c.isPtr(f.Elem)) && c.assignable(to, f.Elem) {
		a, b := c.under(to), c.under(f.Elem)
		return !isCount(a) || !isCount(b) || a == b
	}
	if raw, u := c.under(to), c.under(from); raw == Byteptr && (u == U8 || u == I8) || raw == Charptr && (u == U8 || u == Char) {
		return true
	}
	if c.under(from) == Voidptr {
		n, ok := c.under(to).(*Named)
		return ok && n.foreign()
	}
	if both && !isPtr && c.plain() {
		return false // V does not look for what the struct embeds
	}
	return c.embeds(from, to, true, map[*Object]bool{})
}

// embeds reports whether struct t embeds struct in, which it can stand for in a
// call. unknown is the answer for one that embeds what does not exist. done holds the
// structs looked into already, here and in the functions below: half-written code can
// make types contain each other.
func (c *checker) embeds(t, in Type, unknown bool, done map[*Object]bool) bool {
	n, ok := c.base(t).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != StructObj || done[o] {
		return false
	}
	done[o] = true
	for _, em := range c.w.info(o).embeds {
		em = subst(em, typeArgs(o.TypeParams(), n.Args))
		if b := c.base(em); b == nil && unknown || b != nil && identical(b, c.base(in)) || c.embeds(em, in, unknown, done) {
			return true
		}
	}
	return false
}

func (c *checker) assignableDepth(to, from Type, depth int) bool {
	if to == nil || from == nil || depth > 8 || identical(to, from) {
		return true
	}
	switch from.(type) {
	case *TypeParam, *typeValue, *moduleRef:
		return true
	}
	if p, ok := to.(*Pointer); ok && p.Elem == nil {
		return true
	}
	next := func(a, b Type) bool { return c.assignableDepth(a, b, depth+1) }
	switch t := to.(type) {
	case *TypeParam:
		return true
	case *Option:
		if from == None {
			return true
		}
		if f, ok := from.(*Option); ok {
			if c.dropsValue(t.Elem, f.Elem) {
				return false
			}
			if _, twice := c.under(f.Elem).(*Option); twice && next(to, f.Elem) {
				return true // ?A where A is already an option
			}
			return next(t.Elem, f.Elem) || !isVoid(t.Elem) && next(t.Elem, from) // a sum type may hold options
		}
		if isVoid(t.Elem) {
			return c.isError(from)
		}
		if n, ok := from.(*Named); ok { // another name of an option
			if f, ok := c.under(n).(*Option); ok && next(to, f) {
				return true
			}
		}
		if p, ok := from.(*Pointer); ok && !c.plainlyOrUnsafe() { // V does not tell &?T from ?&T in generic code
			if f, ok := c.under(p.Elem).(*Option); ok && next(deref(t.Elem), f.Elem) {
				return true
			}
		}
		return next(t.Elem, from)
	case *Result:
		if f, ok := from.(*Result); ok {
			return !c.dropsValue(t.Elem, f.Elem) && next(t.Elem, f.Elem)
		}
		if c.isError(from) || from == None {
			return true
		}
		if isVoid(t.Elem) {
			return false
		}
		if p, ok := from.(*Pointer); ok {
			if f, ok := c.under(p.Elem).(*Result); ok && next(deref(t.Elem), f.Elem) {
				return true
			}
		}
		return next(t.Elem, from)
	}
	tu, fu := c.under(to), c.under(from)
	if from != IntLit && from != FloatLit && c.unmixable(to, from) && c.plain() {
		return false
	}
	if tu == nil || fu == nil || identical(tu, fu) || isInline(tu) && isInline(fu) {
		return true
	}
	if from == None {
		_, ok := tu.(*Option)
		return ok || c.isIError(to)
	}
	if t, ok := tu.(*Option); ok && to != tu { // an alias of ?T
		return next(t, from)
	}
	switch fu := fu.(type) {
	case *Option, *Result:
		if p, ok := tu.(*Pointer); ok && !c.plainlyOrUnsafe() { // ?&T where &?T is expected
			if t, isOption := c.under(p.Elem).(*Option); isOption && identical(fu, &Option{&Pointer{t.Elem}}) {
				return true
			}
		}
		if n, ok := tu.(*Named); ok {
			if o := c.w.decl(c.pkg, n); o != nil && o.Kind == SumObj {
				return c.hasVariant(n, fu)
			}
		}
		return false
	}
	if n, ok := fu.(*Named); ok && n.Name == "array" && n.Pkg == c.w.Builtin.Key && isList(tu) {
		return true
	}
	if n, ok := tu.(*Named); ok {
		o := c.w.decl(c.pkg, n)
		if o == nil || n.Mod == "JS" {
			return true
		}
		if o.Pkg == c.w.Builtin { // the untyped array and map
			_, isMap := fu.(*Map)
			if n.Name == "array" && isList(fu) || n.Name == "map" && isMap {
				return true
			}
		}
		switch o.Kind {
		case InterfaceObj:
			return c.implements(n, o, from)
		case SumObj:
			if p, ok := fu.(*Pointer); ok && next(to, p.Elem) {
				return true
			}
			if fu == Nil {
				return slices.ContainsFunc(c.w.info(o).variants, func(v Type) bool { return !known(v) || isAddress(c.under(v)) })
			}
			if f, ok := fu.(*Named); ok && c.w.decl(c.pkg, f) == o && c.otherArgs(n, f) {
				args := typeArgs(o.TypeParams(), n.Args)
				return slices.ContainsFunc(c.w.info(o).variants, func(v Type) bool { return identical(subst(v, args), f) })
			}
			return c.sumHolds(n, from)
		case EnumObj:
			p, ok := fu.(*Pointer)
			return ok && identical(c.under(p.Elem), tu) || o.HasAttr("flag") && isNumber(c.under(fu))
		}
	}
	if n, ok := fu.(*Named); ok && n.foreign() && (n.Mod == "JS" || c.w.decl(c.pkg, n) == nil) {
		return true
	}
	if f, ok := fu.(*Pointer); ok { // V reads through a pointer by itself
		if a, b := c.under(tu), c.under(f.Elem); isCount(a) && isCount(b) {
			return a == b // it puts the address in any other
		}
		if _, both := tu.(*Pointer); !both && !isVoid(f.Elem) && tu != Voidptr && next(to, f.Elem) {
			return true
		}
	}
	switch t := tu.(type) {
	case *Basic:
		return c.basicAssignable(t, fu)
	case *Pointer:
		switch f := fu.(type) {
		case *Pointer:
			if isVoid(t.Elem) || isVoid(f.Elem) || c.under(f.Elem) == Voidptr {
				return true
			}
			return c.refers(t, f)
		case *Basic:
			if (f == Byteptr || f == Charptr) && known(t) && c.declares(c.under(t.Elem)) && c.plainlyOrUnsafe() {
				return c.sameAddress(f, t, inside)
			}
			return f == Nil || f == Voidptr || f == Byteptr || f == Charptr || f == IntLit
		}
		// Interfaces and sum types take references by themselves.
		return false
	case *Array:
		if f, ok := fu.(*Fixed); ok && f.Packed {
			return false
		}
		if f := elemOf(fu); f != nil {
			return c.held(t.Elem, f, inList)
		}
		return false
	case *Fixed:
		switch f := fu.(type) {
		case *Fixed:
			return t.Packed == f.Packed && c.held(t.Elem, f.Elem, inside) && (t.Len == f.Len || t.Len < 0 || f.Len < 0)
		case *Array: // V does not know it either in generic code
			return !known(t.Elem)
		}
		return false
	case *Map:
		if f, ok := fu.(*Map); ok {
			return c.held(t.Key, f.Key, inside) && c.held(t.Val, f.Val, inside)
		}
		return false
	case *Chan:
		f, ok := fu.(*Chan)
		return ok && c.held(t.Elem, f.Elem, inside)
	case *Thread:
		f, ok := fu.(*Thread)
		return ok && isVoid(t.Elem) == isVoid(f.Elem) && c.held(t.Elem, f.Elem, inside)
	case *Tuple:
		f, ok := fu.(*Tuple)
		if !ok || len(f.Elems) != len(t.Elems) {
			return false
		}
		for i := range t.Elems {
			if !next(t.Elems[i], f.Elems[i]) {
				return false
			}
		}
		return true
	case *Fn:
		f, ok := fu.(*Fn)
		if !ok {
			return fu == Nil || fu == Voidptr
		}
		if t.by != nil {
			t = t.by
		}
		return c.serves(t, f)
	case *Named:
		if f, ok := fu.(*Named); ok && t.Name == f.Name && (t.Pkg == f.Pkg || t.foreign() && f.foreign()) {
			return !c.otherArgs(t, f)
		}
		return false
	}
	return true
}

// otherArgs reports whether a and b, which are the same type, have other type arguments. V takes
// neither for the other, whatever their arguments are.
func (c *checker) otherArgs(a, b *Named) bool {
	if len(a.Args) != len(b.Args) {
		return false
	}
	for i := range a.Args {
		if s, t := c.w.unaliased(c.pkg, settle(a.Args[i])), c.w.unaliased(c.pkg, settle(b.Args[i])); known(s) && known(t) && !identical(s, t) {
			return true
		}
	}
	return false
}

func byteLike(t Type) bool { return t == U8 || t == Char || t == I8 }

func (c *checker) basicAssignable(to *Basic, from Type) bool {
	f, ok := from.(*Basic)
	if !ok {
		if to == Voidptr {
			return true
		}
		if n, isNamed := from.(*Named); isNamed {
			if o := c.w.decl(c.pkg, n); o != nil && o.Kind == EnumObj && o.Lang == "" {
				return false
			}
		}
		switch to {
		case Byteptr, Charptr:
			p, isPtr := from.(*Pointer)
			if !isPtr {
				return false
			}
			in := c.under(p.Elem)
			if _, isNamed := in.(*Named); isNamed && !c.declares(in) || !known(in) {
				return true
			}
			return isVoid(in) || isRawPointer(in) || in == U8 || in == Char || in == I8 && to == Byteptr
		}
		return false
	}
	switch to {
	case Voidptr, Byteptr, Charptr:
		return f == Nil || f == Voidptr || f == Byteptr || f == Charptr || f == IntLit || f == Usize || f == Isize ||
			f == U64 || to == Voidptr
	case Nil, None, Void:
		return true
	}
	if f == Byteptr || f == Charptr { // V reads through them
		return f == Byteptr && to == U8 || f == Charptr && to == Char
	}
	kt, _ := numeric(to)
	kf, _ := numeric(f)
	if kt == notNumber || kf == notNumber {
		return false
	}
	return kt == float || kf != float // numbers convert, except from float to integer
}

// dropsValue reports whether to is nothing and from is the type of a value.
func (c *checker) dropsValue(to, from Type) bool {
	return to != nil && isVoid(to) && known(from) && !isVoid(from) && c.plain()
}

// isCount reports whether t is one of the numbers of V, or a `char`.
func isCount(t Type) bool {
	b, ok := t.(*Basic)
	return ok && (b == Char || isNumber(b)) && b != IntLit && b != FloatLit
}

func (e *env) isIError(t Type) bool {
	n, ok := t.(*Named)
	return ok && n.Name == "IError" && n.Pkg == e.w.Builtin.Key
}

// isError reports whether t can be returned as an error.
func (c *checker) isError(t Type) bool {
	if c.isIError(t) {
		return true
	}
	n, ok := deref(t).(*Named)
	if !ok {
		return false
	}
	if c.w.decl(c.pkg, n) == nil {
		return true
	}
	m, f := c.member(n, "msg")
	return f == unsure || f == present && m.Method
}

// implements reports whether t has what interface n asks for.
func (c *checker) implements(n *Named, o *Object, t Type) bool {
	// A method such as `next() Node` asks the same again about its result. The answer
	// to the first question is then up to the rest.
	if len(c.comparing) > 100 || slices.ContainsFunc(c.comparing, func(p comparison) bool { return p.iface == o && identical(p.t, t) }) {
		return true
	}
	if len(c.comparing) == 0 {
		defer func() { c.comparing = nil }()
	}
	c.comparing = append(c.comparing, comparison{o, t})
	if c.info == nil {
		return c.missingMember(n, o, t, map[*Object]bool{}) == ""
	}
	before, asked := len(c.info.ties), len(c.comparing) == 1 && c.ruled() && len(c.tparams) == 0
	ok := c.missingMember(n, o, t, map[*Object]bool{}) == "" && !(asked && c.failing(t, n, o) != "")
	if !ok {
		c.info.ties = c.info.ties[:before]
	}
	return ok
}

// stands records that a member of a type t of another module, or of the language, is the one
// that an interface asks for, since the value is used as one here.
func (c *checker) stands(want *Object, t Type, got *Object) {
	if c.info == nil {
		return
	}
	if got == nil { // nobody declares the length of a map
		of := "chan"
		if _, ok := c.under(t).(*Map); ok {
			of = "map"
		}
		got = &Object{Kind: want.Kind, Name: want.Name, Pkg: c.w.Builtin, Owner: &Object{Name: of}, Magic: true}
	} else if got.Pkg == c.pkg || got.Unit == nil {
		return
	}
	c.info.ties = append(c.info.ties, [2]*Object{want, got})
}

// comparison is the question whether a type implements an interface.
type comparison struct {
	iface *Object
	t     Type
}

func (c *checker) missingMember(n *Named, o *Object, t Type, done map[*Object]bool) string {
	if done[o] {
		return ""
	}
	done[o] = true
	t = settle(deref(t))
	if t == Nil {
		return ""
	}
	in := c.w.info(o)
	if len(in.fields) > 0 && c.isSum(t) { // not even if all its variants have them
		return in.fields[0].Name
	}
	args := typeArgs(o.TypeParams(), n.Args)
	for _, m := range in.methods {
		got, f := c.member(t, m.Name)
		if f == unsure || f == present && got.Obj == nil {
			continue
		}
		if f == absent || !got.Method {
			return m.Name
		}
		if got.Obj.Kind == MethodObj && got.Obj.HasAttr("unsafe") && !m.HasAttr("unsafe") {
			return m.Name
		}
		want, have := subst(c.w.Signature(m), args), got.Type
		if fw, ok := want.(*Fn); ok {
			if fh, ok := have.(*Fn); ok && fh != nil {
				if len(fw.Params) != len(fh.Params) {
					return m.Name
				}
				if known(fw.Ret) && known(fh.Ret) && !c.assignable(fw.Ret, fh.Ret) && !c.assignable(fh.Ret, fw.Ret) {
					return m.Name
				}
			}
		}
		c.stands(m, t, got.Obj)
	}
	for _, f := range in.fields {
		got, found := c.find(t, f.Name, false)
		if found == absent || found == present && got.Method {
			return f.Name
		}
		if found == present {
			c.tieVariants(&got)
			c.stands(f, t, got.Obj)
		}
	}
	for _, em := range in.embeds {
		if en, ok := subst(em, args).(*Named); ok {
			if eo := c.w.decl(c.pkg, en); eo != nil && eo.Kind == InterfaceObj {
				if m := c.missingMember(en, eo, t, done); m != "" {
					return m
				}
			}
		}
	}
	return ""
}

// sumHolds reports whether a value of type t fits in sum type n.
func (c *checker) sumHolds(n *Named, t Type) bool {
	if !known(t) {
		return true
	}
	if u := c.under(t); isNumber(u) {
		return c.sumHoldsNumber(n, u, false, map[*Object]bool{})
	}
	return c.isVariant(n, t, map[*Object]bool{})
}

// heldDeeper returns the sum type that holds a value of type t and is one of those of the sum type to, if to
// has no other place for it.
func (c *checker) heldDeeper(to, t Type) (in Type) {
	n, ok := c.under(to).(*Named)
	if !ok || !c.isSum(n) || !known(t) || identical(n, c.under(t)) {
		return nil
	}
	o := c.w.decl(c.pkg, n)
	args, exact := typeArgs(o.TypeParams(), n.Args), false
	for _, v := range c.w.info(o).variants {
		v = subst(v, args)
		u, sum := c.under(v).(*Named)
		switch {
		case !known(v) || identical(c.under(v), c.under(t)):
			return nil
		case sum && c.isSum(u):
			if own := c.isVariant(u, settle(t), map[*Object]bool{}); own && !exact || in == nil && c.sumHolds(u, t) {
				in, exact = v, own
			}
		case c.assignable(v, t):
			return nil
		}
	}
	return in
}

// sumHoldsList reports whether V lets a list of type t be assigned to one of the type to, a sum
// type with a list of other numbers.
func (c *checker) sumHoldsList(to, t Type) bool {
	n, ok := c.under(to).(*Named)
	e := c.under(elemOf(c.under(t)))
	return ok && isNumber(e) && c.sumHoldsNumber(n, e, true, map[*Object]bool{})
}

// sumHoldsNumber reports whether a number of type t, or a list of them, fits in sum type n: V
// takes it for any number that n lists, not only for one of the same type.
func (c *checker) sumHoldsNumber(n *Named, t Type, list bool, done map[*Object]bool) bool {
	o := c.w.decl(c.pkg, n)
	if o == nil || done[o] {
		return o == nil
	}
	done[o] = true
	args := typeArgs(o.TypeParams(), n.Args)
	for _, v := range c.w.info(o).variants {
		if inner, wrapped := unwrap(subst(v, args)); wrapped {
			v = inner
		} else {
			v = subst(v, args)
		}
		u := c.under(v)
		if list && isNumber(c.under(elemOf(u))) {
			return true
		}
		switch u := u.(type) {
		case nil, *TypeParam:
			return true
		case *Basic:
			switch {
			case list || !isNumber(u):
			case u == Char:
				if t == U8 || t == Char {
					return true
				}
			case isFloat(u):
				if t != Char && !c.isWord(t) {
					return true
				}
			case t != Char && !isFloat(t):
				return true
			}
		case *Named:
			io := c.w.decl(c.pkg, u)
			switch {
			case io == nil || io.Kind == InterfaceObj:
				return true
			case io.Kind == SumObj && c.sumHoldsNumber(u, t, list, done),
				io.Kind == EnumObj && io.HasAttr("flag") && !list && !isFloat(t) && t != Char && !c.isWord(t):
				return true
			}
		}
	}
	return false
}

// comparable reports whether == between the two types makes sense. It answers
// yes when it cannot tell.
func (c *checker) comparable(a, b Type) bool {
	if a == nil || b == nil || identical(a, b) {
		return true
	}
	ua, ub := c.under(a), c.under(b)
	if l, ok := ua.(*Fixed); ok {
		if r, both := ub.(*Fixed); both && l.Packed != r.Packed {
			return false
		}
	}
	ba, ok1 := deref(ua).(*Basic)
	bb, ok2 := deref(ub).(*Basic)
	if !ok1 || !ok2 {
		return !waited(ua) && !waited(ub) || !known(a) || !known(b) || a == Nil || b == Nil || a == None || b == None || c.assignable(a, b) || c.assignable(b, a)
	}
	class := func(t *Basic) int {
		switch {
		case t == String:
			return 1
		case t == Bool:
			return 2
		case isNumber(t):
			return 3
		}
		return 0
	}
	ca, cb := class(ba), class(bb)
	return ca == 0 || cb == 0 || ca == cb
}

// operands reports arithmetic between types that do not mix.
func (c *checker) operands(x syntax.Node, op syntax.Kind, a, b Type) {
	if a == nil || b == nil {
		return
	}
	if o, ok := b.(*Option); ok && !isVoid(o.Elem) {
		if _, both := a.(*Option); !both {
			return
		}
	}
	ba, ok1 := c.under(a).(*Basic)
	bb, ok2 := c.under(b).(*Basic)
	if !ok1 || !ok2 {
		if (waited(c.under(a)) || waited(c.under(b))) && known(a) && known(b) {
			c.cannotApply(x, op, a, b)
		}
		return
	}
	bad := false
	switch {
	case op >= syntax.Assign && isFloat(ba) && c.tooWide(ba, bb):
		bad = true
	case bb == String && (ba == Rune || ba == Char) && op == syntax.Plus, ba == String && (bb == Rune || bb == Char) && op == syntax.PlusAssign:
		// V joins `a` + 'b' and s += `b`, but not 'a' + `b`.
	case ba == String || bb == String:
		bad = ba != bb && (isNumber(ba) || isNumber(bb) || ba == Bool || bb == Bool) || op != syntax.Plus && op != syntax.PlusAssign
	case ba == Bool || bb == Bool:
		bad = isNumber(ba) || isNumber(bb) || op != syntax.Amp && op != syntax.Pipe && op != syntax.Caret
	}
	if bad {
		c.cannotApply(x, op, a, b)
	}
}

func (c *checker) cannotApply(x syntax.Node, op syntax.Kind, a, b Type) {
	name := op.String()
	if op >= syntax.Assign {
		name = name[:len(name)-1]
	}
	c.mistake(x, "mismatch", "`"+name+"` cannot be applied to `"+c.fmt(settle(a))+"` and `"+c.fmt(settle(b))+"`")
}

// addsStruct reports a struct b that changes a number or a text a, as in `n += b`.
func (c *checker) addsStruct(x syntax.Expr, op syntax.Kind, a, b Type) {
	if u := c.under(a); (u == String || isNumber(u)) && c.isStruct(b) && len(c.tparams) == 0 {
		c.cannotApply(x, op, a, b)
	}
}

// isStruct reports whether t is a struct that is declared in V.
func (c *checker) isStruct(t Type) bool {
	n, ok := c.under(t).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	return o != nil && o.Kind == StructObj && o.Lang == "" && o.Pkg != c.w.Builtin
}

// promoted reports whether a field of owner is reached through a struct that
// embeds it. V lets those change.
func (c *checker) promoted(s *syntax.Selector, owner *Object) bool {
	info, outer := c.info, c.env.c
	c.info, c.env.c = nil, nil
	c.mute++
	t := c.expr(s.X, nil)
	c.mute--
	c.info, c.env.c = info, outer
	n, ok := c.base(t).(*Named)
	return !ok || c.w.decl(c.pkg, n) != owner
}

// unchecked reports whether V does not look at what is changed here, as in generic code.
func (c *checker) unchecked() bool {
	return c.unsafe > 0 || c.silent() || len(c.tparams) > 0 || c.fn != nil && c.fn.unsafe
}

// share keeps whose data a new `mut` variable has, if x, its value, is an immutable one.
func (c *checker) share(o *Object, x syntax.Expr) {
	id, ok := x.(*syntax.Ident)
	if !ok || c.silent() || len(c.tparams) > 0 {
		return
	}
	from, _ := c.local(Plain(id.Name))
	if from == nil || from.Mut || from.Magic || slices.Contains(c.locked, path(x)) {
		return
	}
	switch u := c.under(o.Type).(type) {
	case *Named:
		if !c.holdsLists(u) {
			return
		}
	case *Pointer, *Array, *Map:
	default:
		return
	}
	if c.shared == nil {
		c.shared = map[*Object]string{}
	}
	c.shared[o] = from.Name
}

// changesShared reports an assignment of value to a part of what a variable shares with an
// immutable one. V lets the methods of it, `<<` and `++` do so.
func (c *checker) changesShared(x, value syntax.Expr) {
	if id, ok := x.(*syntax.Ident); ok {
		o, _ := c.local(Plain(id.Name))
		delete(c.shared, o)
		return
	}
	if _, ok := value.(*syntax.Unsafe); ok || len(c.shared) == 0 || c.unsafe > 0 || c.fn != nil && c.fn.unsafe || c.silent() {
		return
	}
	// V follows the elements of a list to their variable, but not those of an element.
	ix, element := x.(*syntax.Index)
	if element {
		x = ix.X
		if _, isList := c.under(c.info.typeOf(x)).(*Array); !isList {
			if _, direct := x.(*syntax.Ident); !direct {
				return // a map in there can have been given anew
			}
		}
	}
	root := x
	for {
		if s, ok := root.(*syntax.Selector); ok {
			root = s.X
		} else if ix, ok := root.(*syntax.Index); ok && !element {
			root = ix.X
		} else {
			break
		}
	}
	id, ok := root.(*syntax.Ident)
	if !ok {
		return
	}
	o, _ := c.local(Plain(id.Name))
	if from := c.shared[o]; from != "" {
		shared, _ := c.local(from)
		if _, pointer := c.under(o.Type).(*Pointer); (pointer || element) && (shared == nil || !c.followsMut(shared)) {
			c.errorf(x, "alias", "`"+o.Name+"` shares its data with the immutable `"+from+"`: declare that one with `mut`, or clone it")
		}
	}
}

// letChange has the variable that x belongs to for a `mut` one until the scope ends.
func (c *checker) letChange(x syntax.Expr) {
	for {
		switch y := x.(type) {
		case *syntax.Selector:
			x = y.X
			continue
		case *syntax.Index:
			x = y.X
			continue
		case *syntax.Ident:
			if o, _ := c.local(Plain(y.Name)); o != nil && !o.Mut {
				o.Mut = true
				c.scope.muted = append(c.scope.muted, o)
			}
		}
		return
	}
}

// locksMap reports whether x is a field with a `shared` map, which V locks for each change to what
// it holds, whether the variable that has the field is `mut` or not.
func (c *checker) locksMap(x syntax.Expr) bool {
	for i := len(c.usesHere()) - 1; i >= 0 && c.info.uses[i].Span.Pos() >= x.Pos(); i-- {
		if u := c.info.uses[i]; u.Span.End() == x.End() && u.Obj != nil && u.Obj.Kind == FieldObj {
			if f, ok := u.Obj.Node.(*syntax.Field); ok {
				p, ok := f.Type.(*syntax.PrefixType)
				_, isMap := c.base(u.Obj.Type).(*Map)
				return isMap && ok && p.Op == syntax.KwShared
			}
		}
	}
	return false
}

// mutable reports a change to something that was not declared `mut`. action tells
// what is done to "it". V does not let a constant change in an `unsafe` block either, but in
// generic code it only looks at variables.
func (c *checker) mutable(x syntax.Expr, action string) {
	if c.silent() {
		return
	}
	free, field := c.unsafe > 0 || c.fn != nil && c.fn.unsafe, false
	for len(c.locked) == 0 || !slices.Contains(c.locked, path(x)) {
		switch t := x.(type) {
		case *syntax.Paren:
			x = t.X
		case *syntax.MutExpr:
			x = t.X
		case *syntax.Index:
			if x = t.X; c.locksMap(x) {
				return
			}
		case *syntax.Selector:
			switch c.info.typeOf(t.X).(type) {
			case *moduleRef, *typeValue:
				if id, ok := t.X.(*syntax.Ident); ok && slices.Contains(c.tparams, id.Name) {
					c.rule(t, Error, "immutable", "cannot "+strings.Replace(action, " it", " `"+c.text(t)+"`", 1)+": only the constants of a type go after its name")
				}
				c.constantOf(t, action)
				return
			}
			x, field = t.X, true
		case *syntax.Ident:
			if o, _ := c.local(Plain(t.Name)); o == nil || !free {
				c.immutable(t, action)
			}
			return
		case *syntax.If, *syntax.Match: // what its branches give
			for _, b := range blocksOf(x) {
				if s, ok := last(b).(*syntax.ExprStmt); ok && !field { // V does not look at those of a field
					c.mutable(s.X, action)
				}
			}
			return
		default:
			return
		}
	}
}

// immutable reports x if it is a constant or a variable that was not declared `mut`.
func (c *checker) immutable(x *syntax.Ident, action string) {
	name := Plain(x.Name)
	if name == "" || name == "_" {
		return
	}
	o, _ := c.local(name)
	if o == nil {
		if g := c.lookupQuiet(name); g != nil && len(c.tparams) == 0 && !c.unit.File.Translated {
			switch g.Kind {
			case ConstObj:
				c.errorf(x, "immutable", "cannot "+strings.Replace(action, " it", " constant `"+name+"`", 1))
			case FnObj:
				c.rule(x, Error, "immutable", "`"+name+"` is a function: it cannot be changed")
			}
		}
		return
	}
	if o.Mut || o.Magic || len(c.tparams) > 0 && (c.given != nil || c.raw != nil) {
		return
	}
	if v, ok := o.Node.(*syntax.Binding); ok && v.Mut && o.Kind == VarObj && !o.captured {
		c.errorf(x, "immutable", "`"+name+"` is immutable, as all that a `select` receives: copy it to a `mut` variable to "+action)
		return
	}
	if !c.followsMut(o) {
		c.errorf(x, "immutable", "`"+name+"` is immutable: declare it with `mut` to "+action)
	}
}
