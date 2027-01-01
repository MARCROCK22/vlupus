package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// addressed reports x, a reference to a value of type t, if what it refers to has no place of its
// own, or can move or go away while it is there.
func (c *checker) addressed(x *syntax.Unary, t Type) {
	if t == nil || c.info == nil || !c.plainly() {
		return
	}
	at := bare(x.X)
	switch v := at.(type) {
	case *syntax.Ident:
		if c.unsafe == 0 {
			c.fixedAddress(x, v, t)
		}
		return
	case *syntax.StructLit, *syntax.ArrayLit, *syntax.MapLit, *syntax.AsExpr, *syntax.BadExpr:
		return
	case *syntax.Call:
		if x.X != at && c.mayConvert(v) { // &(int(x)) is not &int(x)
			break
		}
		if c.mayConvert(v) {
			return
		}
	case *syntax.Index:
		if c.unsafe == 0 && c.elementAddress(x, v) || cuts(v) || c.inMap(v) {
			return
		}
	case *syntax.Selector:
		if _, ok := bare(v.X).(*syntax.StructLit); ok {
			c.rule(x, Error, "address", "`"+c.text(v)+"` makes a value only to read a field of it: write what the field has")
			return
		}
		if c.inMap(v) {
			c.mapAddress(x)
			return
		}
	case *syntax.OrExpr:
		if c.inMap(v) {
			c.mapAddress(x)
			return
		}
	case *syntax.Postfix:
		if v.Op != syntax.Inc && v.Op != syntax.Dec {
			return
		}
	case *syntax.Lit:
		if v.Kind == syntax.KwNil {
			c.rule(x, Error, "address", "`nil` has no address")
			return
		}
	}
	if c.inC() {
		switch at.(type) {
		case *syntax.Selector, *syntax.Index:
			return
		}
	}
	if c.hasPlace(at) || !known(t) {
		return
	}
	if c.isStruct(t) && strings.IndexByte(c.text(at), '{') >= 0 { // V moves the ones that are made there to the heap
		return
	}
	c.rule(x, Error, "address", "`"+c.text(at)+"` has no address: keep it in a variable first")
}

// mayConvert reports whether x is a conversion, or can be one.
func (c *checker) mayConvert(x *syntax.Call) bool {
	if syntax.Casts(x.Fn) {
		return true
	}
	if s, ok := x.Fn.(*syntax.Selector); ok {
		id, ok := s.X.(*syntax.Ident)
		if ok && id.Name == "C" {
			return true
		}
	}
	return c.isType(x.Fn)
}

// isType reports whether x, which was read before, is a type.
func (c *checker) isType(x syntax.Expr) bool {
	_, ok := c.info.typeOf(x).(*typeValue)
	return ok
}

// hasPlace reports whether x is kept somewhere, so that there can be a reference to it.
func (c *checker) hasPlace(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Ident:
		return true
	case *syntax.ArrayLit:
		return !x.Fixed
	case *syntax.Paren:
		return c.hasPlace(x.X)
	case *syntax.Index:
		if cuts(x) {
			return false
		}
		t := c.under(c.info.typeOf(x.X))
		if _, isMap := c.base(t).(*Map); isMap {
			return false
		}
		if t == nil || isAddress(t) {
			return true
		}
		return c.hasPlace(x.X)
	case *syntax.Selector:
		of := c.info.typeOf(x.X)
		switch of := of.(type) {
		case nil:
			return true
		case *moduleRef:
			return true
		case *typeValue:
			return false
		default:
			if _, isFn := c.info.typeOf(x).(*Fn); isFn {
				if u := c.lastUse(x); u != nil && u.Obj != nil && u.Obj.Kind == MethodObj {
					return false
				}
			}
			return isAddress(c.under(of)) || c.hasPlace(x.X)
		}
	case *syntax.Unary:
		return x.Op == syntax.Star || x.Op == syntax.Power
	case *syntax.Postfix:
		return x.Op != syntax.Inc && x.Op != syntax.Dec && c.hasPlace(x.X)
	case *syntax.Unsafe:
		if n := len(x.Body.Stmts); n > 0 {
			s, ok := x.Body.Stmts[n-1].(*syntax.ExprStmt)
			return !ok || c.hasPlace(s.X)
		}
	case *syntax.StructLit, *syntax.AsExpr, *syntax.BadExpr, *syntax.ComptimeSelector, *syntax.MutExpr:
		return true
	case *syntax.ComptimeCall:
		return true
	}
	return false
}

// inMap reports whether x is a value of a map, or a part of one.
func (c *checker) inMap(x syntax.Expr) bool {
	for {
		switch v := x.(type) {
		case *syntax.Paren:
			x = v.X
		case *syntax.Selector:
			x = v.X
		case *syntax.OrExpr:
			x = v.X
		case *syntax.Index:
			if _, ok := c.base(c.info.typeOf(v.X)).(*Map); ok {
				return true
			}
			x = v.X
		default:
			return false
		}
	}
}

func (c *checker) mapAddress(x *syntax.Unary) {
	if c.unsafe == 0 {
		c.rule(x, Error, "unsafe", "a map moves its values when it grows: a reference to one needs an `unsafe` block")
	}
}

// elementAddress reports x, a reference to the element at, if its list can move.
func (c *checker) elementAddress(x *syntax.Unary, at *syntax.Index) bool {
	if c.inMap(at) {
		c.mapAddress(x)
		return true
	}
	if root := fixedRoot(at); root != nil && c.fixedAddress(x, root, c.info.typeOf(root)) {
		return true
	}
	id, ok := at.X.(*syntax.Ident)
	if !ok {
		return false
	}
	raw := c.info.typeOf(id)
	p, far := raw.(*Pointer)
	if far {
		raw = p.Elem
	}
	list, ok := raw.(*Array)
	if !ok {
		return false
	}
	if _, refs := c.under(list.Elem).(*Pointer); refs || list.Elem == nil {
		return false
	}
	if !far {
		o, _ := c.local(Plain(id.Name))
		if o == nil || !o.Mut && !slices.Contains(c.locked, path(id)) {
			return false
		}
	}
	c.rule(x, Error, "unsafe", "`"+id.Name+"` can grow and move its elements: a reference to one needs an `unsafe` block")
	return true
}

// fixedRoot returns the variable of which x is an element, if it is one.
func fixedRoot(x syntax.Expr) *syntax.Ident {
	for {
		switch v := x.(type) {
		case *syntax.Paren:
			x = v.X
		case *syntax.Index:
			x = v.X
		case *syntax.Ident:
			return v
		default:
			return nil
		}
	}
}

// fixedAddress reports x, a reference to the variable id, of type t, or to a part of it, if that is
// an array which goes away with the function, and x can stay.
func (c *checker) fixedAddress(x *syntax.Unary, id *syntax.Ident, t Type) bool {
	if p, ok := t.(*Pointer); ok {
		t = p.Elem
	}
	if _, ok := c.under(t).(*Fixed); !ok || c.inC() {
		return false
	}
	if o, _ := c.local(Plain(id.Name)); o == nil || c.lent(x) {
		return false
	}
	c.rule(x, Error, "unsafe", "`"+id.Name+"` goes away with the function: a reference to it that stays needs an `unsafe` block")
	return true
}

// lent reports whether x is only for the call that it is an argument of.
func (c *checker) lent(x *syntax.Unary) bool {
	way := c.unit.File.PathTo(x.Pos())
	i := len(way) - 1
	for i >= 0 && way[i] != syntax.Node(x) {
		i--
	}
	for i--; i >= 0; i-- {
		switch p := way[i].(type) {
		case *syntax.Paren, *syntax.IfBranch, *syntax.If, *syntax.MatchBranch, *syntax.Match, *syntax.Block, *syntax.ExprStmt, *syntax.Arg:
		case *syntax.Call:
			if !syntax.Casts(p.Fn) && !c.isType(p.Fn) {
				return true
			}
		case *syntax.Binary:
			if (p.Op < syntax.Eq || p.Op > syntax.Ge) && p.Op != syntax.Plus && p.Op != syntax.Minus {
				return false
			}
		default:
			return false
		}
	}
	return false
}
