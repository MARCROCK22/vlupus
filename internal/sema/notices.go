package sema

import (
	"cmp"
	"math/bits"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// enclosedCond reports the parentheses around the whole condition x of an `if` or a `match`.
func (c *checker) enclosedCond(x syntax.Expr, what string) {
	p, ok := x.(*syntax.Paren)
	if !ok || p.X == nil || c.silent() || isA[*syntax.If](p.X) || isA[*syntax.Match](p.X) || isA[*syntax.BadExpr](p.X) {
		return
	}
	c.soft(func() {
		c.report(p, Warning, "parentheses", "the `()` around what the `"+what+"` asks are not needed")
	})
}

// givenTwice reports the names that s gives a value twice.
func (c *checker) givenTwice(s *syntax.AssignStmt) {
	if len(s.Lhs) < 2 || c.silent() {
		return
	}
	for i, l := range s.Lhs {
		id, ok := bare(l).(*syntax.Ident)
		if !ok || id.Name == "_" || id.Name == "" {
			continue
		}
		for _, before := range s.Lhs[:i] {
			if b, ok := bare(before).(*syntax.Ident); ok && b.Name == id.Name {
				c.rule(id, Warning, "repeated", "`"+id.Name+"` gets a value twice here, and only the last one stays")
				break
			}
		}
	}
}

// alwaysSo reports the condition x of an `if`, if it does not depend on anything.
func (c *checker) alwaysSo(x syntax.Expr) {
	if c.silent() {
		return
	}
	truth, sure := c.constantTruth(x)
	if !sure {
		return
	}
	if b, ok := bare(x).(*syntax.Binary); ok && truth && b.Op == syntax.Eq && c.sameName(b.X, b.Y) {
		c.rule(x, Warning, "constant-condition", "this compares `"+c.text(b.X)+"` with itself, which is always true")
		return
	}
	if isTestFile(c.unit.Path) { // where it is on purpose
		return
	}
	c.rule(x, Notice, "constant-condition", "this is always "+map[bool]string{true: "true", false: "false"}[truth])
}

// alwaysThis reports x, what a branch of a `match` of subject is for, if it does not depend on anything whether it is it.
func (c *checker) alwaysThis(subject, x syntax.Expr, follows bool) {
	if c.silent() {
		return
	}
	if c.sameName(subject, x) {
		if follows {
			c.rule(x, Warning, "constant-condition", "this compares `"+c.text(subject)+"` with itself: no branch after this one is ever taken")
		}
		return
	}
	a, sure := c.constantTruth(subject)
	b, too := c.constantTruth(x)
	same := a == b
	if !sure || !too {
		order, ok := compareConstants(subject, x)
		if same = order == 0; !ok {
			return
		}
	}
	if !isTestFile(c.unit.Path) {
		c.rule(x, Notice, "constant-condition", "this is "+map[bool]string{true: "always", false: "never"}[same]+" what the `match` is about")
	}
}

// constantTruth tells whether x is true, if nothing but what is written there says so.
func (c *checker) constantTruth(x syntax.Expr) (truth, sure bool) {
	switch x := bare(x).(type) {
	case *syntax.Lit:
		return x.Kind == syntax.KwTrue, x.Kind == syntax.KwTrue || x.Kind == syntax.KwFalse
	case *syntax.Binary:
		switch x.Op {
		case syntax.AndAnd, syntax.OrOr:
			a, sure := c.constantTruth(x.X)
			if !sure {
				return false, false
			}
			b, sure := c.constantTruth(x.Y)
			if x.Op == syntax.AndAnd {
				return a && b, sure
			}
			return a || b, sure
		case syntax.Eq, syntax.Ne, syntax.Lt, syntax.Le, syntax.Gt, syntax.Ge:
			order, ok := 0, c.sameName(x.X, x.Y)
			if !ok {
				order, ok = compareConstants(x.X, x.Y)
			}
			if !ok {
				return false, false
			}
			switch x.Op {
			case syntax.Eq:
				return order == 0, true
			case syntax.Ne:
				return order != 0, true
			case syntax.Lt:
				return order < 0, true
			case syntax.Le:
				return order <= 0, true
			case syntax.Gt:
				return order > 0, true
			}
			return order >= 0, true
		}
	}
	return false, false
}

// sameName reports whether a and b are the same variable or field, which is always equal to itself.
func (c *checker) sameName(a, b syntax.Expr) bool {
	p := path(bare(a))
	if p == "" || p != path(bare(b)) {
		return false
	}
	t := c.under(c.info.typeOf(bare(a)))
	return t != nil && !isFloat(t) && known(t)
}

// compareConstants compares two whole numbers, if both are written there.
func compareConstants(a, b syntax.Expr) (order int, ok bool) {
	a, b = bare(a), bare(b)
	x, ok := a.(*syntax.Lit)
	y, too := b.(*syntax.Lit)
	if !ok || !too || x.Kind != syntax.Number || y.Kind != syntax.Number || strings.ContainsAny(x.Text+y.Text, "._eExXoObB") {
		return 0, false
	}
	m, ok := writtenIn(x)
	n, too := writtenIn(y)
	return cmp.Compare(m.n, n.n), ok && too
}

// overflows reports x, an operation with constants whose left side is of type t, if what it gives does not fit in that. V
// says nothing of the value of a constant, which is there to have the number that comes out.
func (c *checker) overflows(x *syntax.Binary, t Type) {
	if c.constant || c.fn == nil || c.fn.wraps || c.typing == syntax.Expr(x) || c.typed == syntax.Expr(x) || c.overloads(t, x.Op) {
		return
	}
	if x.Op != syntax.Plus && x.Op != syntax.Minus && x.Op != syntax.Star || c.silent() || len(c.tparams) > 0 || !c.looksConstant(x.X) || !c.looksConstant(x.Y) {
		return
	}
	b, ok := c.under(t).(*Basic)
	if !ok || b.num != signed || b.bits == 0 || b.bits > 64 || b == Int || b == IntLit || b == Isize {
		return
	}
	m, ok := c.constInt(x.X)
	n, too := c.constInt(x.Y)
	if !ok || !too {
		return
	}
	over := false
	var all int64
	switch x.Op {
	case syntax.Plus:
		all = m + n
		over = (all > m) != (n > 0) && n != 0
	case syntax.Minus:
		all = m - n
		over = (all < m) != (n > 0) && n != 0
	default:
		all = m * n
		hi, lo := bits.Mul64(magnitude(m), magnitude(n))
		over = hi != 0 || lo > 1<<63 || lo == 1<<63 && (m < 0) == (n < 0)
	}
	if limit := int64(1) << (b.bits - 1); over || b.bits < 64 && (all >= limit || all < -limit) {
		c.rule(x, Notice, "overflow", "this does not fit in `"+c.fmt(t)+"`, and gives another number")
	}
}

// wraps reports whether a function with these attributes wants the numbers that do not fit to go around.
func wraps(attrs []*syntax.Attr, src string) bool {
	policy, _ := attrAfter(attrs, src, "overflow")
	return hasAttr(attrs, src, "ignore_overflow") || strings.Contains(policy, "wrap")
}

func magnitude(n int64) uint64 {
	if n < 0 {
		return -uint64(n)
	}
	return uint64(n)
}

// looksConstant reports whether x can be a constant number, for what it is written with.
func (c *checker) looksConstant(x syntax.Expr) bool {
	switch x := bare(x).(type) {
	case *syntax.Lit:
		return x.Kind == syntax.Number
	case *syntax.Ident:
		o, _ := c.local(Plain(x.Name))
		return o == nil
	case *syntax.Selector:
		return isA[*syntax.Ident](x.X)
	case *syntax.Unary:
		return x.Op == syntax.Minus && c.looksConstant(x.X)
	case *syntax.Binary:
		return c.looksConstant(x.X) && c.looksConstant(x.Y)
	case *syntax.Call:
		return syntax.Casts(x.Fn) && len(x.Args) == 1 && c.looksConstant(x.Args[0].X)
	}
	return false
}
