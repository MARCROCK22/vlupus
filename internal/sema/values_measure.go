package sema

import (
	"slices"
	"strconv"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V refuses of types where a value goes, and of lambdas where no function does. V
// says nothing of some of these, and then cannot compile what it writes for them.

// measured reports a, what x measures, a `sizeof` or an `isreftype`, if V takes what it begins with for the
// name of a type, although it is none.
func (c *checker) measured(x *syntax.Builtin, a syntax.Expr) {
	if !c.ruled() {
		return
	}
	if _, isType := c.info.typeOf(a).(*typeValue); isType {
		if l, ok := bare(a).(*syntax.ArrayType); ok && l.Len != nil && x.Kind == syntax.KwSizeOf {
			if n, ok := l.Len.(*syntax.Lit); !ok || n.Kind != syntax.Number { // it takes any number there, also 1.5
				c.size(l.Len, 0)
			}
		}
		return
	}
	size := x.Kind == syntax.KwSizeOf
	if size && c.partOf(a) {
		c.errorf(a, "unknown-type", "V does not know the size of `"+c.text(a)+"`")
		return
	}
	if sel, ok := a.(*syntax.Selector); ok && c.constantOfType(sel) != nil {
		c.errorf(a, "unknown-type", "V takes `"+c.text(a)+"` for the name of a type here: keep it in a variable first")
		return
	}
	if sel, ok := a.(*syntax.Selector); ok && size && c.named(sel) != nil {
		c.variantAsType(sel)
		return
	}
	first := leftmost(a)
	switch y := first.(type) {
	case *syntax.Ident:
		if o, _ := c.local(Plain(y.Name)); o != nil || !size || foreign(y.Name) {
			return
		}
		if o := c.lookupQuiet(Plain(y.Name)); o != nil {
			if o.Kind != FnObj {
				return
			}
		} else if _, isModule := c.info.typeOf(y).(*moduleRef); !isModule {
			return
		}
	case *syntax.StructLit:
		if y.Type == nil {
			return
		}
		if l, ok := y.Type.(*syntax.ArrayType); ok && l.Len != nil && size && first == a {
			return
		}
	case *syntax.FnLit:
	case *syntax.Paren:
		if !size || isNamed(y) && first == a {
			return
		}
	case *syntax.Unary:
		switch y.Op {
		case syntax.Amp:
			if lit, ok := leftmost(y.X).(*syntax.StructLit); !(ok && lit.Type != nil) && (!size || isNamed(y.X)) {
				return
			}
		case syntax.Not:
			if !size {
				return
			}
		default:
			return
		}
	default:
		return
	}
	name := x.Kind.String()
	c.errorf(a, "argument", "`"+name+"` takes `"+c.text(a)+"` for the name of a type here: measure its type, as in `"+name+"(int)`, or a variable that holds it")
}

// leftmost returns what x begins with.
func leftmost(x syntax.Expr) syntax.Expr {
	for {
		switch y := x.(type) {
		case *syntax.Call:
			x = y.Fn
		case *syntax.Selector:
			x = y.X
		case *syntax.Index:
			x = y.X
		case *syntax.Postfix:
			x = y.X
		case *syntax.Binary:
			x = y.X
		case *syntax.OrExpr:
			x = y.X
		default:
			return x
		}
	}
}

// dumpsPrivate reports x, of type t, which `dump` is given, if that is a private struct of another module: V only writes it if it has its own `str`.
func (c *checker) dumpsPrivate(x syntax.Expr, t Type) {
	for range maxLevels {
		inner, wrapped := unwrap(c.option(t))
		if p, ok := c.under(inner).(*Pointer); ok {
			inner, wrapped = p.Elem, true
		}
		if t = inner; !wrapped {
			break
		}
	}
	n, ok := c.under(t).(*Named)
	if !ok || !known(t) || !c.ruled() {
		return
	}
	if o := c.w.decl(c.pkg, n); o != nil && o.Kind == StructObj && o.Lang == "" && !o.inline() && !c.sees(o) && o.Pkg.method(o.Name, "str") == nil {
		c.rule(x, Error, "private", "`dump` does not write a `"+c.fmt(n)+"`, which is private and has no method `str`")
	}
}

// strayLambda reports the lambda x where something of type want goes, if that is no function.
func (c *checker) strayLambda(x *syntax.Lambda, want Type) {
	if !c.plain() || !known(want) || want == Void {
		return
	}
	inner, _ := unwrap(c.option(want))
	if !known(inner) || inner == Void || c.under(inner) == Voidptr || c.mayHoldFn(inner, 0) {
		return
	}
	c.rule(x, Error, "mismatch", "a lambda can only be given for a function, and `"+c.fmt(want)+"` is expected here")
}

// comparesUnknown reports the comparison that x, a lambda that nothing says the types of, makes of what it takes with `nil` or with an option.
func (c *checker) comparesUnknown(x *syntax.Lambda) {
	b, ok := bare(x.Body).(*syntax.Binary)
	if !ok || b.Op != syntax.Eq && b.Op != syntax.Ne || c.info == nil || !c.ruled() {
		return
	}
	id, ok := b.X.(*syntax.Ident)
	if !ok || !slices.ContainsFunc(x.Params, func(p *syntax.Binding) bool { return p.Name.Name == id.Name }) {
		return
	}
	if null(inUnsafe(b.Y)) == "nil" {
		c.rule(b, Error, "mismatch", "nothing tells what `"+id.Name+"` is, and V does not compare it with `nil`")
	} else if t := c.info.typeOf(b.Y); t != None && isOption(t) {
		c.rule(b, Error, "mismatch", "nothing tells what `"+id.Name+"` is, and V does not compare it with an option: unwrap it first")
	}
}

// mayHoldFn reports whether t is a function, or a sum type with one.
func (c *checker) mayHoldFn(t Type, depth int) bool {
	switch u := c.base(t).(type) {
	case nil, *Fn, *TypeParam:
		return true
	case *Option:
		return depth < 8 && c.mayHoldFn(u.Elem, depth+1)
	case *Named:
		o := c.w.decl(c.pkg, u)
		if o == nil {
			return true
		}
		if o.Kind == SumObj && depth < 8 {
			for _, v := range c.w.info(o).variants {
				if c.mayHoldFn(v, depth+1) {
					return true
				}
			}
		}
	}
	return false
}

// unplacedLambda reports x if it is a lambda, in a place where nothing tells what its parameters are.
func (c *checker) unplacedLambda(x syntax.Expr) bool {
	l, ok := bare(x).(*syntax.Lambda)
	if !ok || !c.ruled() {
		return false
	}
	c.rule(l, Error, "misplaced", "a lambda can only be given for a function: write `fn (...) ... {}` for a function that is a value")
	return true
}

// fitsLambda checks the lambda x, which gives got, against w, the function that is expected.
func (c *checker) fitsLambda(x *syntax.Lambda, w *Fn, got Type) {
	if !c.plain() {
		return
	}
	if n := len(x.Params); n > len(w.Params) {
		c.rule(x, Error, "count", "this lambda takes "+count(n, "value")+", and is given "+strconv.Itoa(len(w.Params)))
		return
	}
	if !known(w.Ret) || got == nil {
		return
	}
	if w.Ret == Void {
		if _, may := unwrap(c.option(got)); may && known(got) {
			c.errorf(x.Body, "unhandled", "what this can give instead of a value is lost: say what to do then, with `or { ... }`")
		}
		return
	}
	if got == Void {
		if inner, _ := unwrap(w.Ret); inner != Void {
			c.noValue(x.Body)
		}
		return
	}
	if got == None {
		if inner, wrapped := unwrap(c.option(w.Ret)); !wrapped && !c.assignable(inner, None) {
			c.errorf(x.Body, "mismatch", "the lambda has to give a `"+c.fmt(w.Ret)+"`, not `none`")
		}
		return
	}
	_, wraps := unwrap(c.option(w.Ret))
	if _, may := unwrap(c.option(got)); may && !wraps && known(got) {
		c.errorf(x.Body, "mismatch", "the lambda has to give a `"+c.fmt(w.Ret)+"`, not a `"+c.fmt(got)+"`")
		return
	}
	a, b := c.nature(w.Ret), c.natureOf(x.Body, got)
	if a != unclear && b != unclear && (a >= aString || b >= aString) && !c.assignable(w.Ret, got) {
		c.errorf(x.Body, "mismatch", "the lambda has to give a `"+c.fmt(w.Ret)+"`, not a `"+c.fmt(settle(got))+"`")
	}
}
