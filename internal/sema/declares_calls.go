package sema

import (
	"path/filepath"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of calls: that there is something to call, and that the several values
// of one fit in another.

// cannotCall reports the call x of the function o if nobody can call it.
func (c *checker) cannotCall(x *syntax.Call, o *Object) {
	d, ok := o.Node.(*syntax.FnDecl)
	if id, near := x.Fn.(*syntax.Ident); near && o.Lang == "C" && o.Kind == FnObj && !foreign(id.Name) && c.ruled() {
		for _, a := range x.Args { // V takes it then for one of its own strings
			if s, ok := bare(a.X).(*syntax.StringLit); ok && s.Prefix == 'c' {
				c.errorf(id, "undefined", "`"+id.Name+"` is a function of C: write `C."+id.Name+"`")
				return
			}
		}
	}
	if !ok || d.Body != nil && o.Name != "main" || o.Lang != "" || o.Unsure || o.Owner != nil && o.Owner.Kind == InterfaceObj || !c.ruled() {
		return
	}
	switch {
	case d.Body != nil:
		if _, plain := x.Fn.(*syntax.Ident); plain && o.Kind == FnObj && d.Static == nil && !isTestFile(c.unit.Path) {
			c.errorf(x.Fn, "misplaced", "`main` cannot be called: it is where the program begins")
		}
	case c.bodiless(o):
		c.errorf(calleeOf(x), "body", "`"+o.Name+"` has no body, so there is nothing to call")
	}
}

// bodiless reports whether the function o is declared without a body, and nothing says that it may be elsewhere.
func (c *checker) bodiless(o *Object) bool {
	d, ok := o.Node.(*syntax.FnDecl)
	return ok && d.Body == nil && !d.Comptime && o.Lang == "" && !o.Unsure && !(o.Owner != nil && o.Owner.Kind == InterfaceObj) && o.Pkg != c.w.Builtin && !o.twin && !o.flagged()
}

// hasNoBody reports x, the function or method o that is a value, if it has no body.
func (c *checker) hasNoBody(x syntax.Node, o *Object) {
	if o != nil && (o.Kind == FnObj || o.Kind == MethodObj) && c.ruled() && c.bodiless(o) {
		c.errorf(x, "body", "`"+o.Name+"` has no body, so there is nothing to call")
	}
}

// callsNothing reports x, a value of type t, if what is done with it calls a method that has no body: the
// `str` of what is printed, or what the interface to asks for, if that is not nil. V reports only the calls
// that are written.
func (c *checker) callsNothing(x syntax.Node, t, to Type) {
	if c.silent() || !c.ruled() {
		return
	}
	var o *Object
	if to == nil {
		o = c.emptyStr(t, 0)
	} else if in := c.interfaceOf(to); in != nil {
		if n, ok := deref(c.under(t)).(*Named); ok && c.interfaceOf(n) == nil {
			if p := c.at(n.Pkg); p != nil {
				for _, m := range c.w.Demands(c.pkg, in) {
					if has := p.method(n.Name, m.Name); m.Method && has != nil && c.bodiless(has) {
						o = has
						break
					}
				}
			}
		}
	}
	if o != nil {
		c.errorf(x, "body", "this calls `"+o.Name+"` of `"+receiverOf(o)+"`, which has no body")
	}
}

// emptyStr returns the method `str` without a body that gives the text of a t, or of something in it.
func (c *checker) emptyStr(t Type, depth int) *Object {
	if depth > 4 {
		return nil
	}
	switch u := c.under(t).(type) {
	case *Pointer:
		return c.emptyStr(u.Elem, depth+1)
	case *Option:
		return c.emptyStr(u.Elem, depth+1)
	case *Array:
		return c.emptyStr(u.Elem, depth+1)
	case *Fixed:
		return c.emptyStr(u.Elem, depth+1)
	case *Map:
		if o := c.emptyStr(u.Key, depth+1); o != nil {
			return o
		}
		return c.emptyStr(u.Val, depth+1)
	case *Named:
		p := c.at(u.Pkg)
		if p == nil {
			return nil
		}
		if o := p.method(u.Name, "str"); o != nil {
			if c.bodiless(o) {
				return o
			}
			return nil
		}
		if o := c.w.decl(c.pkg, u); o != nil && o.Kind == StructObj && o.Lang == "" && len(u.Args) == 0 {
			for _, f := range c.w.info(o).fields {
				if inner := c.emptyStr(f.Type, depth+1); inner != nil {
					return inner
				}
			}
		}
	}
	return nil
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
			if t := c.typeWritten(y.Y); known(t) && t != None && !c.isInterface(t) {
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
func (in *Info) untested(f func(*Unit, Diag)) {
	if !isTestFile(filepath.Base(in.Unit.Path)) {
		return
	}
	var at *syntax.Ident
	if m := in.Unit.File.Module; m != nil {
		at = m.Name
	}
	named := false // at is a function
	for _, d := range in.Unit.File.Decls {
		switch d := d.(type) {
		case *syntax.ComptimeIfDecl:
			return // it may have them
		case *syntax.FnDecl:
			if d.Receiver == nil && d.Static == nil && isTest(d.Name.Name) {
				return
			}
			if !named && d.Lang == "" {
				at, named = d.Name, true
			}
		}
	}
	if at != nil {
		f(in.Unit, Diag{Span: at.Span, Severity: Error, Code: "test", Msg: "this file has nothing to test: a function for it has a name that begins with `test_`"})
	}
}
