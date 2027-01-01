package sema

import (
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of calls: that there is something to call, and that the several values
// of one fit in another.

// cannotCall reports the call x of the function o if nobody can call it.
func (c *checker) cannotCall(x *syntax.Call, o *Object) {
	d, ok := o.Node.(*syntax.FnDecl)
	if !ok || d.Body != nil && o.Name != "main" || o.Lang != "" || o.Unsure || o.Owner != nil && o.Owner.Kind == InterfaceObj || !c.ruled() {
		return
	}
	switch {
	case d.Body != nil:
		if _, plain := x.Fn.(*syntax.Ident); plain && o.Kind == FnObj && d.Static == nil && !isTestFile(c.unit.Path) {
			c.errorf(x.Fn, "misplaced", "`main` cannot be called: it is where the program begins")
		}
	case d.Static == nil && !d.Comptime && o.Pkg != c.w.Builtin && !o.twin && !o.flagged():
		c.errorf(calleeOf(x), "body", "`"+o.Name+"` has no body, so there is nothing to call")
	}
}

// isTestFile reports whether V looks for functions to test in the file.
func isTestFile(path string) bool {
	return strings.HasSuffix(path, "_test.v") || strings.HasSuffix(path, "_test.c.v")
}

// passesOn reports what is wrong with x, which gives the values of t to f, in the call of it, from
// the parameter pos on.
func (c *checker) passesOn(call *syntax.Call, x syntax.Expr, t *Tuple, f *Fn, name string, pos int) {
	if f.Variadic {
		c.severalValues(x, t)
		return
	}
	if len(c.tparams) > 0 || !c.ruled() {
		return
	}
	if _, plain := x.(*syntax.Call); !plain {
		c.errorf(c.sameLine(call, x), "count", "only a call gives its values to another: take them first, as in `a, b := f()`")
		return
	}
	for i, e := range t.Elems {
		if pos+i == len(f.Params) {
			return
		}
		if p := &f.Params[pos+i]; known(p.Type) && known(e) && !c.assignableArg(p.Type, e) {
			c.misfit(x, p.Type, e, name, p, pos+i+1)
			return
		}
	}
}

// noText reports `x.str()`, where x is an interface of type t that does not ask for that method. What
// V holds by reference, as a parameter that is `mut`, has one.
func (c *checker) noText(x *syntax.Selector, t Type) {
	n, ok := c.under(t).(*Named)
	if !ok || len(c.tparams) > 0 || !c.ruled() {
		return
	}
	if o := c.w.decl(c.pkg, n); o == nil || o.Kind != InterfaceObj || o.Unsure || o.Pkg == c.w.Builtin {
		return
	}
	src := c.unit.File.Src
	if o := c.variable(x.X); o != nil && o.Mut && !o.Magic {
		if _, own := o.Node.(*syntax.Binding); !own || o.ref {
			return
		}
	}
	c.errorf(x.Sel, "no-member", "`"+c.fmt(t)+"` does not ask for a method `str`: add it to the interface, or use `'${"+src[x.X.Pos():x.X.End()]+"}'`")
}

// ofInterface reports the method m of an interface that is called on x, where a smart cast says what
// it holds: that type has no such method.
func (c *checker) ofInterface(x *syntax.Selector, t Type, m *Member) {
	if m.Method && m.Obj != nil && len(c.tparams) == 0 && c.ruled() && c.isInterface(c.whole(x.X)) {
		c.errorf(x.Sel, "no-member", "`"+c.fmt(deref(t))+"` has no method `"+m.Name+"`, and that is what `"+c.unit.File.Src[x.X.Pos():x.X.End()]+"` is here")
	}
}

// saysMut reports the last test of x, a condition, if it tells what there is in an interface where x
// is truth, and that is in a variable which can change: V asks for `mut` in the test then.
func (c *checker) saysMut(x syntax.Expr, truth bool) {
	switch y := x.(type) {
	case *syntax.Paren:
		c.saysMut(y.X, truth)
	case *syntax.Builtin:
		if (y.Kind == syntax.KwLikely || y.Kind == syntax.KwUnlikely) && len(y.Args) == 1 {
			c.saysMut(y.Args[0], truth)
		}
	case *syntax.Unary:
		if y.Op == syntax.Not {
			c.saysMut(y.X, !truth)
		}
	case *syntax.Binary:
		switch y.Op {
		case syntax.AndAnd:
			if truth && !hasMut(y.X) {
				c.saysMut(y.Y, true)
			}
		case syntax.OrOr:
			if !truth {
				c.saysMut(y.Y, false)
			}
		case syntax.KwIs, syntax.NotIs:
			if (y.Op == syntax.KwIs) != truth || len(c.tparams) > 0 || !c.castsByMut(y.X) || !c.ruled() {
				return
			}
			if _, known := c.castOf(path(y.X)); known || !c.saidMut(y.X) {
				return
			}
			if t := c.typeWritten(y.Y); known(t) && !c.isInterface(t) {
				src := c.unit.File.Src
				c.errorf(y.X, "mut", "`"+src[y.X.Pos():y.X.End()]+"` can change, so the test has to say it: `mut "+src[y.Pos():y.End()]+"`")
			}
		}
	}
}

// hasMut reports whether a test of x, a condition, says `mut`.
func hasMut(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Paren:
		return hasMut(x.X)
	case *syntax.Binary:
		switch x.Op {
		case syntax.AndAnd:
			return hasMut(x.X) || hasMut(x.Y)
		case syntax.KwIs:
			_, is := x.X.(*syntax.MutExpr)
			return is
		}
	}
	return false
}

// saidMut reports whether the variable at the root of x is declared with `mut`. Others that can change
// are not so for V, as what a select receives.
func (c *checker) saidMut(x syntax.Expr) bool {
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
		case *syntax.Selector:
			x = y.X
		case *syntax.Index:
			x = y.X
		case *syntax.Ident:
			o, _ := c.local(Plain(y.Name))
			if o == nil || o.received {
				return false
			}
			b, ok := o.Node.(*syntax.Binding)
			return !ok || b.Mut
		default:
			return false
		}
	}
}

// testFn reports a function to test that is not like V calls it. gives tells that it returns
// something.
func (c *checker) testFn(d *syntax.FnDecl, gives bool) {
	if !isTest(d.Name.Name) || !isTestFile(c.unit.Path) {
		return
	}
	if len(d.Params) > 0 {
		c.rule(d.Name, Error, "signature", "V calls `"+d.Name.Name+"` without arguments: it cannot have parameters")
	}
	if p, ok := d.Ret.(*syntax.PrefixType); gives && !(ok && p.X == nil) {
		c.rule(d.Name, Error, "signature", "`"+d.Name.Name+"` can only return nothing, or an error with `!`")
	}
}

// isTest reports whether V calls the functions with this name in the files for tests.
func isTest(name string) bool {
	switch name {
	case "before_each", "after_each", "before_all", "after_all":
		return true
	}
	return strings.HasPrefix(name, "test_") || strings.HasPrefix(name, "testsuite_")
}

// untested calls f for a file for tests that has none.
func (in *Info) untested(again []*Info, f func(*Unit, Diag)) {
	if !isTestFile(filepath.Base(in.Unit.Path)) {
		return
	}
	var at *syntax.Ident
	for _, d := range in.Unit.File.Decls {
		switch d := d.(type) {
		case *syntax.ComptimeIfDecl:
			return // it may have them
		case *syntax.FnDecl:
			if slices.ContainsFunc(again, func(a *Info) bool { return a.was == d }) {
				return // what it is called now is not known
			}
			if d.Receiver == nil && d.Static == nil && isTest(d.Name.Name) {
				return
			}
			if at == nil && d.Lang == "" {
				at = d.Name
			}
		}
	}
	if at != nil {
		f(in.Unit, Diag{Span: at.Span, Severity: Error, Code: "test", Msg: "this file has nothing to test: a function for it has a name that begins with `test_`"})
	}
}

// unfinished reports a list whose elements are of a generic struct with a parameter that nobody has
// declared, as `[]Box[T]{}` outside of generic functions.
func (c *checker) unfinished(x syntax.Expr) {
	var at syntax.Node
	syntax.Walk(x, func(n syntax.Node) bool {
		ix, ok := n.(*syntax.Index)
		if !ok || at != nil {
			return at == nil
		}
		for _, a := range ix.Args {
			syntax.Walk(a, func(n syntax.Node) bool {
				if id, ok := n.(*syntax.Ident); ok && at == nil && looksGeneric(id.Name) {
					if _, unknown := c.typeWritten(id).(*TypeParam); unknown {
						at = id
					}
				}
				return at == nil
			})
		}
		return at == nil
	})
	if at != nil {
		c.rule(at, Error, "unknown-type", "unknown type `"+at.(*syntax.Ident).Name+"`: only a function that declares it, as `fn name["+at.(*syntax.Ident).Name+"]()`, can use it")
	}
}
