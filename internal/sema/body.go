package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file checks what a generic function does with the values of its type parameters: only
// what the constraints of these let. For that the function is read once more, with T for what is
// a T also where $if T is int says that it is an int.

// reading is what the second reading of a function finds.
type reading struct {
	// limits are what the type parameters can be in each branch of a $if or $match. Nobody
	// looks at those that are not here.
	limits map[syntax.Node]map[string]*limit
	told   []Diag
	params []string          // its type parameters
	first  map[string]*limit // what they can be before any $if
	conds  []typeCond        // of all its $if
}

// constrained checks the body of the function d by what the constraints of its type parameters
// let.
func (c *checker) constrained(d *syntax.FnDecl) {
	if c.raw != nil || c.silent() || len(c.loose) > 0 || d.Body == nil || d.Comptime || d.Lang != "" || len(d.TypeParams) == 0 && len(receiverIdents(d)) == 0 {
		return
	}
	if len(d.Constraints) == 0 && !c.asks && len(c.receiverLimits(d)) == 0 {
		return
	}
	q, e := *c, *c.env
	e.c, q.env, q.imports = &q, &e, nil
	q.info = &part{in: c.info.in, span: c.info.span, stmts: c.info.stmts}
	q.raw = &reading{limits: map[syntax.Node]map[string]*limit{}}
	q.fnDecl(d)
	for _, g := range q.raw.told {
		c.tell(g)
	}
	c.asInstances(d, q.raw)
}

// tell adds g to what is reported, unless it is there.
func (c *checker) tell(g Diag) {
	if !slices.ContainsFunc(c.info.diags, func(d Diag) bool { return d.Code == g.Code && d.Span == g.Span && d.Msg == g.Msg }) {
		c.info.diags = append(c.info.diags, g)
	}
}

// bodyWalk goes through a function that has been read.
type bodyWalk struct {
	*checker
	types map[syntax.Expr]Type
	// asked are the variables whose type `if x is User` or a match tells.
	asked   []string
	callees map[*syntax.Selector]bool
	alone   map[syntax.Expr]bool // what is a statement
}

// walkBody checks what the body b, which c has just read, does with its type parameters.
func (c *checker) walkBody(b *syntax.Block) {
	w := bodyWalk{checker: c, types: make(map[syntax.Expr]Type, len(c.info.types)), callees: map[*syntax.Selector]bool{}, alone: map[syntax.Expr]bool{}}
	for _, t := range c.info.types {
		w.types[t.x] = t.t
	}
	w.walk(b)
}

func (w *bodyWalk) walk(n syntax.Node) { syntax.Walk(n, w.visit) }

func (w *bodyWalk) visit(n syntax.Node) bool {
	switch n := n.(type) {
	case *syntax.If:
		if !n.Comptime {
			w.ifs(n)
			return false
		}
		for _, b := range n.Branches {
			w.branch(b, b.Body)
		}
		return false
	case *syntax.Match:
		if !n.Comptime {
			w.match(n)
			return false
		}
		for _, b := range n.Branches {
			w.branch(b, b.Body)
		}
		return false
	case *syntax.ForIn:
		return !n.Comptime
	case *syntax.ExprStmt:
		w.alone[n.X] = true
	case *syntax.Call:
		if s, ok := n.Fn.(*syntax.Selector); ok {
			w.callees[s] = true
			w.member(s, true)
		}
	case *syntax.Selector:
		if !w.callees[n] {
			w.member(n, false)
		}
	case *syntax.Binary:
		switch n.Op {
		case syntax.KwIs, syntax.NotIs:
			w.testsType(n)
		case syntax.KwIn, syntax.NotIn, syntax.Arrow:
		default:
			w.binaryOf(n)
		}
	case *syntax.Unary:
		switch n.Op {
		case syntax.Minus, syntax.Not, syntax.Tilde:
			w.operator(syntax.Span{P: int32(n.Pos()), E: int32(n.X.Pos())}, n.X, n.Op, func(t Type) bool { return w.takesUnary(t, n.Op) })
		}
	case *syntax.Postfix:
		if n.Op == syntax.Inc || n.Op == syntax.Dec {
			w.operator(syntax.Span{P: int32(n.X.End()), E: int32(n.End())}, n.X, n.Op, w.counts)
		}
	case *syntax.AssignStmt:
		w.assignsOf(n)
	case *syntax.Index:
		w.indexOf(n)
	}
	return true
}

// branch goes through a branch of a $if or $match with what the type parameters can be there.
func (w *bodyWalk) branch(b syntax.Node, body *syntax.Block) {
	limits, ok := w.raw.limits[b]
	if !ok {
		return
	}
	old := w.limits
	w.limits = limits
	w.walk(body)
	w.limits = old
}

// telling calls f where the type of the variable x, if it is one, is what a condition tells.
func (w *bodyWalk) telling(x syntax.Expr, f func()) {
	old := w.asked
	if id, ok := x.(*syntax.Ident); ok {
		w.asked = append(slices.Clip(old), id.Name)
	}
	f()
	w.asked = old
}

func (w *bodyWalk) ifs(x *syntax.If) {
	old := w.asked
	for _, b := range x.Branches { // each one is in the else of those before
		if is, ok := b.Cond.(*syntax.Binary); ok && is.Op == syntax.KwIs {
			if id, ok := is.X.(*syntax.Ident); ok {
				w.asked = append(slices.Clip(w.asked), id.Name)
			}
		}
		if b.Cond != nil {
			w.walk(b.Cond)
		}
		w.walk(b.Body)
	}
	w.asked = old
}

func (w *bodyWalk) match(x *syntax.Match) {
	var first syntax.Expr // the first type that it asks for
	for _, b := range x.Branches {
		for _, cond := range b.Conds {
			if _, ok := w.types[cond].(*typeValue); ok && first == nil {
				first = cond
			}
		}
	}
	inside := func() { syntax.Children(x, func(n syntax.Node) { w.walk(n) }) }
	if first == nil {
		inside()
		return
	}
	w.noTest(first, "a `match` by type", x.Subject, first, "is")
	w.telling(x.Subject, inside)
}

func (w *bodyWalk) testsType(x *syntax.Binary) {
	op := "is"
	if x.Op == syntax.NotIs {
		op = "!is"
	}
	w.noTest(x, "`"+op+"`", x.X, x.Y, op)
}

// noTest reports at n that x, a value of a type parameter, cannot be asked for its type.
func (w *bodyWalk) noTest(n syntax.Node, what string, x, of syntax.Expr, op string) {
	p, ok := w.types[x].(*TypeParam)
	if !ok || w.limits[p.Name] == nil {
		return
	}
	l := w.limits[p.Name]
	why := ""
	if l.face != nil {
		why = "one that implements `" + w.fmt(l.by) + "` does not have to be one"
	}
	for _, t := range l.types {
		if o := w.below(t); o == nil || o.Kind != SumObj && o.Kind != InterfaceObj {
			if !known(t) {
				return
			}
			why = "`" + w.fmt(t) + "`" + w.allows(l, t) + " is not"
			break
		} else if why == "" && o.Kind == InterfaceObj {
			why = "one that implements `" + w.fmt(t) + "`" + w.allows(l, t) + " does not have to be one"
		}
	}
	if why == "" {
		return
	}
	name := p.Name
	if id, ok := x.(*syntax.Ident); ok {
		name = id.Name
	}
	w.limitf(n, what+" needs a sum type or an interface, and `"+p.Name+"` can be something else: "+why+". Ask with `$if "+name+" "+op+" "+w.text(of)+"`")
}

// allows says that t is one of the types that l names, if it does not name it by itself.
func (c *checker) allows(l *limit, t Type) string {
	if len(l.types) == 1 && same(l.by, t) {
		return ""
	}
	return ", which `" + c.fmt(l.by) + "` allows,"
}

func (c *checker) text(n syntax.Node) string { return c.unit.File.Src[n.Pos():n.End()] }

// limitOf returns what the value x can be if it has the type of a type parameter with a
// constraint, whose name it returns too.
func (w *bodyWalk) limitOf(x syntax.Expr, t Type) (string, *limit) {
	p, ok := t.(*TypeParam)
	if !ok {
		return "", nil
	}
	if id, ok := x.(*syntax.Ident); ok && slices.Contains(w.asked, id.Name) {
		return "", nil
	}
	return p.Name, w.limits[p.Name]
}

// member checks that x.X has what x takes from it, whichever of its types it is.
func (w *bodyWalk) member(x *syntax.Selector, call bool) {
	name := Plain(x.Sel.Name)
	p, l := w.limitOf(x.X, deref(w.types[x.X]))
	if l == nil || l.endless || name == "" {
		return
	}
	what := "`" + p + "` has no "
	if call {
		what += "method `" + name + "`: "
	} else {
		what += "field or method `" + name + "`: "
	}
	if l.face != nil {
		if !w.asksFor(l.face, name, call) {
			w.limitf(x.Sel, what+"`"+w.fmt(l.by)+"` does not ask for it")
		}
		return
	}
	for _, t := range l.types {
		if !w.gives(t, name, call) {
			why := "`" + w.fmt(t) + "`" + w.allows(l, t) + " does not have it"
			w.limitf(x.Sel, what+why)
			return
		}
	}
}

// asksFor reports whether the interface n asks for a member with that name.
func (c *checker) asksFor(n *Named, name string, call bool) bool {
	o := c.w.decl(c.pkg, n)
	return o == nil || slices.ContainsFunc(c.demands(n, o), func(m Member) bool { return m.Name == name && (m.Method || !call) })
}

// gives reports whether a value of type t has a member with that name. The answer is yes when it
// is not known.
func (w *bodyWalk) gives(t Type, name string, call bool) bool {
	if n, o := w.iface(t); o != nil {
		return w.asksFor(n, name, call)
	}
	m, f := w.find(t, name, call)
	switch f {
	case absent:
		return w.memberElsewhere(t, name)
	case present:
		return m.Method || !call
	}
	return true
}

// operand is what the other side of an operator is.
type operand uint8

const (
	anyOperand operand = iota // it is not known, or it does not matter
	sameOperand
	intOperand
	floatOperand
	stringOperand
	boolOperand
	runeOperand
)

// opClass groups the types by the operators that V takes for them.
type opClass uint8

const (
	anyClass opClass = iota // pointers, and what is not known
	intClass
	sizeClass // isize and usize, which cannot be compared with a float
	runeClass
	floatClass
	stringClass
	boolClass
	flagClass
	ownClass // only the operators that the type has, and == and != for all
)

func (c *checker) opClass(t Type) opClass {
	switch u := settle(c.under(t)).(type) {
	case *Basic:
		switch u {
		case Isize, Usize:
			return sizeClass
		case Rune:
			return runeClass
		case Char:
			return anyClass
		case String:
			return stringClass
		case Bool:
			return boolClass
		}
		switch class, _ := numeric(u); class {
		case float:
			return floatClass
		case signed, unsigned:
			return intClass
		}
	case *Named:
		o := c.w.decl(c.pkg, u)
		switch {
		case o == nil || u.Mod == "C" || u.Mod == "JS":
		case o.Kind == EnumObj && o.HasAttr("flag"):
			return flagClass
		default:
			return ownClass
		}
	case *Array, *Fixed, *Map, *Option, *Result, *Fn:
		return ownClass
	}
	return anyClass
}

// operandOf tells what x is next to a value of the type parameter p.
func (w *bodyWalk) operandOf(x syntax.Expr, p string) operand {
	t := w.types[x]
	if o, ok := t.(*TypeParam); ok {
		if o.Name == p {
			return sameOperand
		}
		return anyOperand
	}
	switch w.opClass(t) {
	case intClass, sizeClass:
		return intOperand
	case runeClass:
		return runeOperand
	case floatClass:
		return floatOperand
	case stringClass:
		return stringOperand
	case boolClass:
		return boolOperand
	}
	return anyOperand
}

// operator checks that the operator op, written at n, is good for the value x if it is of a type
// parameter: takes tells whether a type is.
func (w *bodyWalk) operator(n syntax.Node, x syntax.Expr, op syntax.Kind, takes func(Type) bool) {
	if p, l := w.limitOf(x, w.types[x]); l != nil {
		w.operates(n, "`"+op.String()+"` cannot be applied to `"+p+"`", l, takes)
	}
}

// operates reports what, that some operator cannot be applied to what l limits, unless all of its types
// have it.
func (w *bodyWalk) operates(n syntax.Node, what string, l *limit, takes func(Type) bool) {
	if l.endless {
		return
	}
	if l.face != nil {
		if !takes(l.face) {
			w.limitf(n, what+": `"+w.fmt(l.by)+"` does not ask for it")
		}
		return
	}
	for _, t := range l.types {
		if l.kin(t) {
			if !takes(noOperators) {
				w.limitf(n, what+": a struct that embeds `"+w.fmt(t)+"` does not have it")
				return
			}
		} else if !takes(t) {
			w.limitf(n, what+": `"+w.fmt(t)+"`"+w.allows(l, t)+" does not have it")
			return
		}
	}
}

// noOperators stands for a struct that has none.
var noOperators Type = &Array{}

func (w *bodyWalk) binaryOf(x *syntax.Binary) {
	left := false
	p, l := w.limitOf(x.X, w.types[x.X])
	other := x.Y
	if l == nil {
		p, l = w.limitOf(x.Y, w.types[x.Y])
		other, left = x.X, true
	}
	if l == nil {
		return
	}
	with := w.operandOf(other, p)
	if with == anyOperand {
		return
	}
	op := x.Op.String()
	at := syntax.Span{P: x.OpPos, E: x.OpPos + int32(len(op))}
	what := "`" + op + "` cannot be applied to `" + p + "`"
	if with != sameOperand {
		what += " and `" + w.fmt(settle(w.types[other])) + "`"
		if left {
			what = "`" + op + "` cannot be applied to `" + w.fmt(settle(w.types[other])) + "` and `" + p + "`"
		}
	}
	adds := x.Op == syntax.Shl && w.alone[x]
	w.operates(at, what, l, func(t Type) bool {
		if adds && t != noOperators {
			if _, ok := w.under(t).(*Array); ok { // what the list holds tells
				return true
			}
		}
		return w.takesBinary(t, x.Op, with, left)
	})
}

func (w *bodyWalk) assignsOf(s *syntax.AssignStmt) {
	if s.Op == syntax.Assign || s.Op == syntax.Define || len(s.Lhs) == 0 || len(s.Rhs) == 0 {
		return
	}
	x, y := s.Lhs[0], s.Rhs[0]
	p, l := w.limitOf(x, w.types[x])
	if l == nil {
		return
	}
	with := w.operandOf(y, p)
	if with == anyOperand {
		return
	}
	op := s.Op.String()
	what := "`" + op + "` cannot be applied to `" + p + "`"
	if with != sameOperand {
		what += " and `" + w.fmt(settle(w.types[y])) + "`"
	}
	at := syntax.Node(x)
	if i := strings.Index(w.unit.File.Src[x.End():y.Pos()], op); i >= 0 {
		at = syntax.Span{P: int32(x.End() + i), E: int32(x.End() + i + len(op))}
	}
	w.operates(at, what, l, func(t Type) bool { return w.takesAssign(t, strings.TrimSuffix(op, "="), with) })
}

func (w *bodyWalk) indexOf(x *syntax.Index) {
	if len(x.Args) == 0 || cuts(x) {
		return
	}
	p, l := w.limitOf(x.X, w.types[x.X])
	if l == nil {
		return
	}
	with := w.operandOf(x.Args[0], p)
	if with == anyOperand {
		return
	}
	at := syntax.Span{P: int32(x.X.End()), E: int32(x.End())}
	w.operates(at, "`"+p+"` cannot be indexed with `"+w.fmt(settle(w.types[x.Args[0]]))+"`", l, func(t Type) bool { return w.indexes(t, with) })
}

var (
	integerOps = []string{"+", "-", "*", "/", "%", "**", "<", ">", "<=", ">=", "==", "!=", "&", "|", "^", "<<", ">>", ">>>"}
	floatOps   = []string{"+", "-", "*", "/", "**", "<", ">", "<=", ">=", "==", "!="}
	ownOps     = []string{"+", "-", "*", "/", "%", "**"}
	stringOps  = []string{"+", "<", ">", "<=", ">=", "==", "!="}
	orderOps   = []string{"<", ">", "<=", ">="}
	equalOps   = []string{"==", "!="}
)

// takesBinary reports whether V takes the operator kind between a value of type t and another one,
// which is on the left of it if left is true.
func (c *checker) takesBinary(t Type, kind syntax.Kind, with operand, left bool) bool {
	op := kind.String()
	is := func(ops []string) bool { return slices.Contains(ops, op) }
	class := c.opClass(t)
	switch class {
	case intClass, sizeClass, runeClass:
		switch {
		case with == sameOperand || with == intOperand || with == runeOperand:
			return is(integerOps)
		case with == floatOperand && class == intClass:
			_, alias := t.(*Named)
			return is(floatOps) && (left || !alias || !c.hasOperator(t, op)) // one that has it takes only its own type
		case with == floatOperand:
			return is(floatOps) && !is(equalOps)
		}
		return class == runeClass && with == stringOperand && !left && op == "+"
	case floatClass:
		return is(floatOps) && (with == sameOperand || with == floatOperand || with == intOperand || with == runeOperand && !is(equalOps))
	case stringClass:
		return is(stringOps) && (with == sameOperand || with == stringOperand || with == runeOperand && left && op == "+")
	case boolClass:
		return (with == sameOperand || with == boolOperand) && (is(equalOps) || op == "&&" || op == "||")
	case flagClass:
		return with == sameOperand && (is(equalOps) || op == "&" || op == "|" || op == "^") || with == intOperand && is(equalOps)
	case ownClass:
		return with == sameOperand && (is(equalOps) || c.hasOperator(t, op))
	}
	return true
}

// hasOperator reports whether the type t has the operator op: with <, it has the others that order.
func (c *checker) hasOperator(t Type, op string) bool {
	if slices.Contains(orderOps, op) {
		op = "<"
	} else if !slices.Contains(ownOps, op) {
		return false
	}
	for range maxLevels {
		n, ok := t.(*Named)
		if !ok {
			return false
		}
		if _, ok := c.ownMethod(n, op); ok {
			return true
		}
		of := c.w.unaliased(c.pkg, n)
		if of == nil || same(of, t) {
			return false
		}
		t = of
	}
	return false
}

func (c *checker) takesUnary(t Type, op syntax.Kind) bool {
	switch c.opClass(t) {
	case intClass, sizeClass, runeClass:
		return op != syntax.Not
	case floatClass:
		return op == syntax.Minus
	case boolClass:
		return op == syntax.Not
	case flagClass:
		return op == syntax.Tilde
	case anyClass:
		return true
	}
	return false
}

// counts reports whether x++ is for an x of type t.
func (c *checker) counts(t Type) bool {
	switch c.opClass(t) {
	case stringClass, boolClass, flagClass, ownClass:
		return false
	}
	return true
}

// takesAssign reports whether V takes x op= y for an x of type t.
func (c *checker) takesAssign(t Type, op string, with operand) bool {
	number := with == sameOperand || with == intOperand
	switch c.opClass(t) {
	case intClass, sizeClass, runeClass:
		return (number || with == runeOperand) && slices.Contains(integerOps, op) && !slices.Contains(stringOps[1:], op)
	case floatClass:
		return (number || with == floatOperand) && slices.Contains(ownOps, op)
	case stringClass:
		if _, alias := t.(*Named); alias && with == sameOperand {
			return slices.Contains(ownOps[:5], op)
		}
		return op == "+" && (with == sameOperand || with == stringOperand || with == runeOperand)
	case boolClass:
		return false
	case flagClass:
		return number && slices.Contains(integerOps[12:], op)
	case ownClass:
		return with == sameOperand && c.hasOperator(t, op)
	}
	return true
}

// indexes reports whether V takes x[i] for an x of type t.
func (c *checker) indexes(t Type, with operand) bool {
	if t == noOperators {
		return false
	}
	isKey := func(key Type) bool {
		switch c.opClass(key) {
		case intClass, sizeClass:
			return with == intOperand
		case stringClass:
			return with == stringOperand
		case anyClass:
			return true
		}
		return false
	}
	switch u := c.under(t).(type) {
	case *Array, *Fixed:
		return with == intOperand
	case *Map:
		return isKey(u.Key)
	case *Named:
		m, ok := c.ownMethod(u, "[]")
		if n, isNamed := t.(*Named); !ok && isNamed {
			m, ok = c.ownMethod(n, "[]")
		}
		f, _ := m.Type.(*Fn)
		return ok && (f == nil || len(f.Params) == 1 && isKey(f.Params[0].Type))
	}
	switch c.opClass(t) {
	case stringClass:
		return with == intOperand
	case anyClass:
		return true
	}
	return false
}
