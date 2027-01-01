package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has a method `str` that asks for the text of its own value, which never ends.

// itself returns the receiver of d if its method is `str` and cannot change it: what changes may
// come to an end.
func (c *checker) itself(d *syntax.FnDecl) *syntax.Param {
	r := d.Receiver
	if r == nil || d.Name.Name != "str" || d.Mut || r.Mut || r.Name == nil || len(c.tparams) > 0 || !c.ruled() {
		return nil
	}
	body := c.unit.File.Src[d.Body.Pos():d.Body.End()]
	if _, refers := r.Type.(*syntax.PrefixType); refers && strings.Contains(body, "unsafe") {
		return nil
	}
	return r
}

// again reports x if it is the value whose text is being made.
func (c *checker) again(x syntax.Expr) {
	if !c.isSelf(x) {
		return
	}
	for i, before := range c.fn.body {
		if before.End() <= x.Pos() && c.terminates(c.fn.body[:i+1]) {
			return // this is never reached
		}
	}
	if !c.unasked(x) {
		c.rule(x, Error, "recursive-str", "this calls the method `str` that it is in, and never ends: use the fields of `"+c.fn.self.Name.Name+"`")
	}
}

// isSelf reports whether x is the receiver of the method `str` being read, a variable that only
// holds that, or a list with it.
func (c *checker) isSelf(x syntax.Expr) bool {
	switch y := x.(type) {
	case *syntax.Paren:
		return c.isSelf(y.X)
	case *syntax.Unary:
		return (y.Op == syntax.Amp || y.Op == syntax.Star) && c.isSelf(y.X)
	case *syntax.Builtin:
		return y.Kind == syntax.KwDump && len(y.Args) == 1 && c.isSelf(y.Args[0])
	case *syntax.Unsafe:
		if len(y.Body.Stmts) == 1 {
			s, ok := y.Body.Stmts[0].(*syntax.ExprStmt)
			return ok && c.isSelf(s.X)
		}
	case *syntax.ArrayLit:
		return slices.ContainsFunc(y.Elems, c.isSelf)
	case *syntax.Call: // a cast to the same type, or to an interface, which calls the same method
		if len(y.Args) != 1 || !c.isTypeExpr(y.Fn) || !c.isSelf(y.Args[0].X) {
			return false
		}
		t := c.info.typeOf(y)
		return c.isInterface(t) || identical(t, c.info.typeOf(y.Args[0].X))
	case *syntax.Ident:
		o := c.variable(y)
		if o == nil || o.Node != syntax.Node(c.fn.self) && !slices.Contains(c.fn.selves, o) {
			return false
		}
		_, cast := c.castOf(path(y))
		return !cast
	}
	return false
}

// printsAgain reports the calls that do.
func (c *checker) printsAgain(x *syntax.Call, o *Object) {
	switch fn := x.Fn.(type) {
	case *syntax.Selector:
		if fn.Sel.Name == "str" {
			c.again(fn.X)
		}
	case *syntax.Ident:
		if o == nil || o.Pkg != c.w.Builtin || len(x.Args) != 1 {
			return
		}
		switch fn.Name {
		case "print", "println", "eprint", "eprintln":
			c.again(x.Args[0].X)
		}
	}
}

// unasked reports whether x is in an `if` whose condition has no names, as `if false`, which V
// does not read.
func (c *checker) unasked(x syntax.Expr) bool {
	found := false
	for _, s := range c.fn.body {
		if s.Pos() > x.Pos() || x.End() > s.End() {
			continue
		}
		syntax.Walk(s, func(n syntax.Node) bool {
			if f, ok := n.(*syntax.If); ok && f.Pos() <= x.Pos() && x.End() <= f.End() {
				for _, b := range f.Branches {
					found = found || b.Cond != nil && !f.Comptime && !asksNames(b.Cond)
				}
			}
			return !found
		})
	}
	return found
}

func asksNames(x syntax.Expr) bool {
	found := false
	syntax.Walk(x, func(n syntax.Node) bool {
		_, is := n.(*syntax.Ident)
		found = found || is
		return !found
	})
	return found
}
