package sema

import (
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V says of statements that do nothing, and of those that are never reached.

// place is where the statements of a block are. V does not look at all of them.
type place struct {
	top    bool // in the body of a function, not in a block inside of it
	loop   bool // in the body of a loop: V takes any value there
	value  bool // the last one is a value, or V does not look at it
	direct bool // V only looks into their blocks: a function without a name, a branch of a select
	stays  bool // V does not look at what follows a return
	unseen bool // not even into their blocks: a $for, a $if that may not be compiled
	before bool // it is not the last one of the body of a function
	early  bool // the last one of a block that is not the last statement of a function
}

// in checks f in another place.
func (c *checker) in(p place, f func()) {
	old := c.place
	c.place = p
	f()
	c.place = old
}

// inner is where the statements of a block are that is one of the statements of p.
func (p place) inner() place {
	p.top, p.direct, p.stays, p.before, p.early = false, false, false, false, false
	return p
}

// flow follows the statements of a block, to find those that are never reached.
type flow struct {
	place
	last syntax.Stmt // before the one that comes, nil after it is told that one is not reached
	told bool
}

// step goes on with the statement s of a block, which is its last one or not.
func (c *checker) step(f *flow, s syntax.Stmt, last bool) {
	if c.place = f.place; !last {
		c.place.value, c.place.early = false, false
	}
	c.place.before = f.top && !last
	if _, empty := s.(*syntax.EmptyStmt); empty {
		return
	}
	before := f.last
	f.last = s
	if before == nil || f.told || f.direct || f.stays || f.unseen || c.given != nil || c.raw != nil {
		return
	}
	switch b := before.(type) {
	case *syntax.Return:
		if b.Bare() {
			return
		}
	case *syntax.Branch:
		if b.Kind == syntax.KwGoto {
			return
		}
	case *syntax.ExprStmt:
		if call, ok := b.X.(*syntax.Call); ok && f.top && len(c.tparams) == 0 && acts(s) && c.neverReturns(call.Fn) {
			f.told = true
			c.soft(func() {
				c.report(s, Warning, "unreachable", "this is never reached: `"+calleeName(call)+"` does not return")
			})
		}
		return
	default:
		return
	}
	switch s := s.(type) {
	case *syntax.Assert, *syntax.StructDecl, *syntax.LabelStmt, *syntax.BadStmt:
		return
	case *syntax.Branch:
		if s.Kind == syntax.KwGoto {
			return
		}
	}
	if len(c.tparams) == 0 {
		f.told = true
		c.soft(func() { c.errorf(s, "unreachable", "this is never reached") })
	}
}

// acts reports whether s is a value or a call, without blocks of its own.
func acts(s syntax.Stmt) bool {
	x, ok := s.(*syntax.ExprStmt)
	if !ok {
		return false
	}
	switch bare(x.X).(type) {
	case *syntax.If, *syntax.Match, *syntax.Unsafe, *syntax.Lock, *syntax.Select, *syntax.Sql:
		return false
	}
	return true
}

// idle reports the statement x, of type t, if it does nothing.
func (c *checker) idle(x syntax.Expr, t Type) {
	if c.given != nil || c.raw != nil || c.receiving || c.unit.File.Translated {
		return
	}
	bare := bare(x)
	if b, ok := bare.(*syntax.Binary); ok && b.Op == syntax.Shl {
		if len(c.tparams) == 0 && isNumber(c.under(t)) {
			c.soft(func() { c.errorf(x, "no-effect", "the value of this is not used: `<<` only adds to a list") })
		}
		return
	}
	if _, ok := bare.(*syntax.AsExpr); ok && len(c.tparams) > 0 {
		return // there may be something else wrong with it, which is told later
	}
	if p := c.place; p.loop || p.value || p.direct || p.unseen {
		if c.plain() && !p.unseen {
			told := c.told()
			c.notType(x, t)
			if !p.value && !c.failed(told) && isIdle(bare) && !mayAct(bare) { // V does not look at it
				c.soft(func() { c.report(x, Warning, "no-effect", "the value of this is not used") })
			}
		}
		return
	}
	switch y := bare.(type) {
	case *syntax.Call:
		c.mustUse(y)
	case *syntax.PrefixType, *syntax.FnType:
		c.notType(x, t)
	case *syntax.MutExpr:
		if id, ok := y.X.(*syntax.Ident); ok && (y.Kind == syntax.KwShared || y.Kind == syntax.KwAtomic || y.Kind == syntax.KwVolatile) && c.plain() && !c.isType(id) {
			c.soft(func() { c.errorf(x, "no-effect", "the value of `"+id.Name+"` is not used") })
		}
		return
	case *syntax.Unsafe:
		if isA[*syntax.Paren](x) && known(t) && t != Void && c.plain() { // without the parentheses V says nothing
			c.soft(func() { c.errorf(x, "no-effect", "the value of this is not used") })
		}
	}
	if b, ok := bare.(*syntax.Binary); ok && (b.Op == syntax.Shr || b.Op == syntax.UShr) && isNumber(c.under(t)) && c.plain() {
		c.soft(func() { c.report(x, Warning, "no-effect", "the value of this is not used") })
		return
	}
	if !isIdle(bare) {
		return
	}
	what := "the value of this is not used"
	if id, ok := bare.(*syntax.Ident); ok {
		what = "the value of `" + id.Name + "` is not used"
	}
	sev := Error
	switch bare.(type) {
	case *syntax.Lit, *syntax.StringLit:
		if c.place.early && startsLine(c.unit.File.Src, x.Pos()) { // V only warns
			sev = Warning
		}
	}
	if c.fn == nil { // V says nothing in a script
		sev = Warning
	}
	c.soft(func() { c.report(x, sev, "no-effect", what) })
}

// mayAct reports whether something in x may do more than giving a value.
func mayAct(x syntax.Expr) (yes bool) {
	syntax.Walk(x, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Call, *syntax.ComptimeCall, *syntax.Spawn:
			yes = true
		case *syntax.Unary:
			yes = yes || n.Op == syntax.Arrow
		}
		return !yes
	})
	return yes
}

// startsLine reports whether there is nothing before a place in its line.
func startsLine(src string, at int) bool {
	before := strings.TrimRight(src[:at], " \t\r")
	return before == "" || before[len(before)-1] == '\n'
}

// isIdle reports whether to compute x changes nothing.
func isIdle(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Ident, *syntax.Lit, *syntax.StringLit, *syntax.Unary, *syntax.AsExpr, *syntax.StructLit, *syntax.ArrayLit,
		*syntax.MapLit, *syntax.EnumVal, *syntax.Range, *syntax.ArrayType, *syntax.MapType, *syntax.ChanType:
		return true
	case *syntax.Selector:
		id, ok := x.X.(*syntax.Ident)
		return x.Sel.Name != "" && !(ok && (id.Name == "C" || id.Name == "JS"))
	case *syntax.Index:
		return true
	case *syntax.Binary:
		return x.Op != syntax.Arrow && x.Op != syntax.Shr && x.Op != syntax.UShr
	case *syntax.Builtin:
		return x.Kind != syntax.KwDump && x.Kind != syntax.KwIsRefType
	case *syntax.Call: // int(x)
		switch f := x.Fn.(type) {
		case *syntax.Ident:
			return basicType(f.Name) != nil || f.Name != "" && isCapital(f.Name[0])
		case *syntax.Selector:
			mod, ok := f.X.(*syntax.Ident)
			return ok && mod.Name != "C" && mod.Name != "JS" && f.Sel.Name != "" && isCapital(f.Sel.Name[0])
		case *syntax.PrefixType, *syntax.ArrayType, *syntax.MapType:
			return true
		}
	case *syntax.ComptimeCall:
		switch x.Name.Name {
		case "env", "embed_file", "embed_dir", "embed_files", "d":
			return true
		}
	}
	return false
}
