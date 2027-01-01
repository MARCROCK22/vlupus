package sema

import (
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
func (c *checker) again(x syntax.Expr) bool {
	at := x
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
			continue
		case *syntax.Unary:
			if y.Op == syntax.Amp || y.Op == syntax.Star {
				x = y.X
				continue
			}
		case *syntax.Ident:
			o := c.variable(y)
			if o == nil || o.Node != syntax.Node(c.fn.self) {
				return false
			}
			if _, cast := c.castOf(path(y)); cast {
				return false
			}
			for i, before := range c.fn.body {
				if before.End() <= at.Pos() && c.terminates(c.fn.body[:i+1]) {
					return false // this is never reached
				}
			}
			if c.unasked(at) {
				return false
			}
			c.rule(at, Error, "recursive-str", "this calls the method `str` that it is in, and never ends: use the fields of `"+y.Name+"`")
			return true
		}
		return false
	}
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
