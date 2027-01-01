package sema

import (
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V only warns about.

// readsUnion reports x, a field m of a value of type t that is read, if that is a union: what it holds can be of
// another field.
func (c *checker) readsUnion(x *syntax.Selector, m *Member, t Type) {
	if m == nil || m.Obj == nil || m.Obj.Kind != FieldObj || c.sure == x || !m.Obj.Owner.union() || !c.safely() {
		return
	}
	if n, ok := c.under(deref(t)).(*Named); !ok || !c.w.decl(c.pkg, n).union() { // not that of one that is embedded
		return
	}
	c.rule(x.Sel, Warning, "unsafe", "a union can hold the value of another field: read `"+x.Sel.Name+"` in an `unsafe` block")
}

// goesUnsafely reports a `goto` that is not in an `unsafe` block.
func (c *checker) goesUnsafely(s *syntax.Branch) {
	if c.unsafe == c.fn.within && !c.unit.File.Translated && !c.unseen() {
		c.rule(s, Warning, "unsafe", "`goto` needs an `unsafe` block: a loop with a label can often take its place")
	}
}

// asserts reports what the condition x of an assert changes, since a program built with `-prod` has no asserts.
func (c *checker) asserts(x syntax.Expr) {
	if !c.plainlyOrUnsafe() {
		return
	}
	var at syntax.Node
	what := ""
	syntax.Walk(x, func(n syntax.Node) bool {
		if at != nil {
			return false
		}
		switch y := n.(type) {
		case *syntax.FnLit, *syntax.Lambda:
			return false
		case *syntax.Builtin:
			return y.Kind != syntax.KwTypeOf && y.Kind != syntax.KwSizeOf && y.Kind != syntax.KwOffsetOf
		case *syntax.Unary:
			if y.Op == syntax.Arrow {
				at, what = y, "receives from a channel"
			}
		case *syntax.Postfix:
			if y.Op == syntax.Inc || y.Op == syntax.Dec {
				at, what = y, "changes a variable"
			}
		case *syntax.AssignStmt:
			at, what = y, "changes a variable"
		case *syntax.Call:
			if s, ok := y.Fn.(*syntax.Selector); ok && s.Sel.Name == "wait" {
				at, what = y, "waits for a thread"
			}
		}
		return at == nil
	})
	if at != nil {
		c.rule(at, Warning, "assert", "this "+what+", and a program built with `-prod` has no asserts: do it before, and check the result")
	}
}

// castsPointer reports the cast x of a pointer of type from to a reference of type to, if V wants it in an `unsafe`
// block.
func (c *checker) castsPointer(x *syntax.Call, to, from Type) {
	p, ok := c.under(to).(*Pointer)
	if !ok || !c.safely() {
		return
	}
	_, o := c.declOf(c.under(p.Elem))
	if from == Voidptr {
		value := bare(x.Args[0].X)
		if _, ok := value.(*syntax.Unsafe); ok && o != nil && o.Kind == StructObj && !isNull(value) {
			c.rule(x, Warning, "unsafe", "nothing tells what a `voidptr` refers to: the whole `"+c.fmt(to)+"(...)` goes in the `unsafe` block")
			return
		} else if ok || !isPrefixed(x.Fn) {
			return
		}
		if o != nil && o.Kind == SumObj {
			c.rule(x, Error, "unsafe", "only an `unsafe` block can make a `"+c.fmt(to)+"` of a `voidptr`")
			return
		}
		if o != nil && (o.Kind == StructObj || o.Kind == InterfaceObj) || !known(p.Elem) {
			return
		}
		if n, ok := p.Elem.(*Named); ok && o == nil && n.foreign() { // nobody declares what it is
			return
		}
		if _, ok := c.under(p.Elem).(*Map); ok {
			return
		}
		switch y := value.(type) {
		case *syntax.Ident:
		case *syntax.Call:
			if !syntax.Casts(y.Fn) {
				return
			}
		default:
			return
		}
		c.rule(x, Warning, "unsafe", "nothing tells what a `voidptr` refers to: cast it to `"+c.fmt(to)+"` in an `unsafe` block")
		return
	}
	u := c.under(from)
	if !isAddress(u) {
		if c.isPlaceOf(x.Args[0].X) {
			from = &Pointer{from}
			u = from
		}
	}
	if !isAddress(u) || from == Nil || o == nil || o.Kind != StructObj || identical(from, to) || !known(u) {
		return
	}
	if q, ok := u.(*Pointer); ok && identical(q.Elem, p.Elem) {
		return
	}
	c.rule(x, Warning, "unsafe", "a `"+c.fmt(from)+"` is not a `"+c.fmt(to)+"`: cast it in an `unsafe` block")
}

// isPlaceOf reports whether x is the name of a value that V takes for a reference to it: what an interface has, or an element of a
// list that a `for mut` goes through.
func (c *checker) isPlaceOf(x syntax.Expr) bool {
	x = bare(x)
	if c.fromInterface(x) {
		return true
	}
	id, ok := x.(*syntax.Ident)
	if !ok {
		return false
	}
	v, _ := c.local(Plain(id.Name))
	return v != nil && v.Kind == VarObj && (v.inner || v.boxed || v.turns && v.ref)
}

// waitsLonger reports the `>` before the time that the branch b of a select waits.
func (c *checker) waitsLonger(b *syntax.SelectBranch) {
	if c.unit.File.Src[b.Pos()] == '>' && !c.silent() {
		c.rule(syntax.Span{P: int32(b.Pos()), E: int32(b.Pos()) + 1}, Warning, "deprecated", "`>` is no longer needed: write only how long to wait")
	}
}

// uncaptured reports what the closure x captures, which is list, and does not use.
func (c *checker) uncaptured(x *syntax.FnLit, list []*Object) {
	if c.silent() || c.unseen() || project.IsTest(filepath.Base(c.unit.Path)) {
		return
	}
	for i, o := range list {
		if o == nil || o.used || o.Magic || o.Name == "" || o.Name[0] == '_' {
			continue
		}
		named := false // where the checker does not look, as in what a $if leaves out
		syntax.Walk(x.Body, func(n syntax.Node) bool {
			id, ok := n.(*syntax.Ident)
			named = named || ok && Plain(id.Name) == o.Name
			return !named
		})
		if !named {
			c.soft(func() {
				c.report(x.Captures[i].Name, Warning, "unused-variable", "the closure captures `"+o.Name+"` and does not use it")
			})
		}
	}
}

// fixedLocal returns the local that x stands for, if it cannot change.
func (c *checker) fixedLocal(x syntax.Expr) *Object {
	id, ok := x.(*syntax.Ident)
	if !ok {
		return nil
	}
	if o, _ := c.local(Plain(id.Name)); o != nil && !o.Mut && !o.ref && !o.Magic && !c.followsMut(o) {
		return o
	}
	return nil
}

// sharesChange reports x, the value of a variable that can change, if it is a list, or a reference, that cannot:
// both would be of the same values. direct tells that x
// is no branch of it.
func (c *checker) sharesChange(x syntax.Expr, direct bool) {
	switch y := x.(type) {
	case *syntax.If:
		for _, b := range y.Branches {
			c.sharesLast(b.Body)
		}
	case *syntax.Match:
		for _, b := range y.Branches {
			c.sharesLast(b.Body)
		}
	case *syntax.Ident:
		var t Type
		if o := c.fixedLocal(y); o != nil {
			t = o.Type
		} else if g := c.lookupQuiet(Plain(y.Name)); g != nil && g.Kind == ConstObj {
			t = c.info.typeOf(y)
		} else {
			return
		}
		u := c.under(t)
		if _, ok := u.(*Pointer); ok || u == Voidptr {
			if o := c.fixedLocal(y); o != nil && direct {
				c.rule(x, Warning, "immutable", "`"+y.Name+"` is immutable, and the new variable could change what it refers to: declare it with `mut`")
			}
			return
		}
		switch f := u.(type) {
		case *Array:
		case *Map:
			if direct && c.unsafe == 0 { // an error
				return
			}
		case *Fixed:
			if !c.sharesElements(f.Elem, 0) {
				return
			}
		default:
			return
		}
		c.rule(x, Warning, "copy", "`"+y.Name+"` is immutable, and its elements would be shared: use `"+y.Name+".clone()`, or declare it with `mut`")
	}
}

// sharesElements reports whether a copy of a value of type t has lists, maps or references in common with it.
func (c *checker) sharesElements(t Type, depth int) bool {
	switch u := c.under(t).(type) {
	case *Array, *Map, *Pointer, *Chan, *Fn:
		return true
	case *Option:
		return depth < 8 && c.sharesElements(u.Elem, depth+1)
	case *Fixed:
		return depth < 8 && c.sharesElements(u.Elem, depth+1)
	case *Named:
		o := c.w.decl(c.pkg, u)
		if o == nil || depth > 8 {
			return false
		}
		switch o.Kind {
		case InterfaceObj, SumObj:
			return true
		case StructObj:
			for _, f := range c.w.info(o).fields {
				if c.sharesElements(f.Type, depth+1) {
					return true
				}
			}
		}
	}
	return false
}

func (c *checker) sharesLast(b *syntax.Block) {
	if b == nil || len(b.Stmts) == 0 {
		return
	}
	if s, ok := b.Stmts[len(b.Stmts)-1].(*syntax.ExprStmt); ok {
		c.sharesChange(s.X, false)
	}
}

// keepsFixed reports the references to what cannot change in x, the list that a variable that can change is given.
func (c *checker) keepsFixed(x syntax.Expr) {
	list, ok := x.(*syntax.ArrayLit)
	if !ok || list.Fixed || !c.safely() {
		return
	}
	for _, e := range list.Elems {
		if u, ok := e.(*syntax.Unary); ok && u.Op == syntax.Amp && c.fixedLocal(u.X) != nil {
			c.rule(e, Warning, "immutable", "`"+c.text(u.X)+"` is immutable, and the list lets others change it: declare it with `mut`")
		}
	}
}

// clonesSlice reports x if it is a part of a list that V copies, which it does when the new one, or the list, can
// change.
func (c *checker) clonesSlice(x syntax.Expr, t Type, mut bool) {
	y, ok := x.(*syntax.Index)
	if !ok || len(y.Args) != 1 || !c.safely() {
		return
	}
	if _, ok := y.Args[0].(*syntax.Range); !ok {
		return
	}
	if _, ok := c.under(t).(*Array); !ok {
		return
	}
	if !mut {
		id, ok := partOf(y.X).(*syntax.Ident)
		if !ok {
			return
		}
		if o, _ := c.local(Plain(id.Name)); o == nil || !o.Mut {
			return
		}
	}
	c.rule(x, Warning, "copy", "V copies this part of the list: add `.clone()` to say so, or use an `unsafe` block to share it")
}

// numberForPointer reports x, a number that is given to a field or to what has the type to, a voidptr.
func (c *checker) numberForPointer(x syntax.Expr, to, got Type) {
	if to == Voidptr && isWhole(c.under(got)) && c.plainlyOrUnsafe() {
		c.rule(x, Warning, "unsafe", "`"+c.text(x)+"` is a number, and the field a `voidptr`: use `unsafe { voidptr("+c.text(x)+") }`")
	}
}

// lateMut reports a `mut` of p that comes after its name.
func (c *checker) lateMut(p *syntax.Param) {
	if p.Name == nil || !p.Mut || p.Kind != 0 || c.unit.File.Translated {
		return
	}
	src := c.unit.File.Src
	if between := src[p.Name.End():p.Type.Pos()]; strings.Contains(between, "mut") {
		c.rule(p, Warning, "mut", "`mut` comes before the name: write `mut "+p.Name.Name+" "+src[p.Type.Pos():p.Type.End()]+"`")
	}
}

// elementsLack reports a list x of structs o that are made without the references in them.
func (c *checker) elementsLack(x *syntax.StructLit, o *Object) {
	if names := c.w.bare(o, nil, "", nil); len(names) > 0 {
		c.rule(x.Type, Warning, "reference-field", "each `"+o.Name+"` would lack `"+strings.Join(names[:min(len(names), 5)], "`, `")+"`: a reference has no value of its own")
	}
}

// bare adds to out the references of the struct o, and of those in it, that have no value by themselves.
func (w *World) bare(o *Object, inside []*Object, prefix string, out []string) []string {
	if o == nil || o.Kind != StructObj || o.Lang != "" || o.union() || slices.Contains(inside, o) || len(inside) > 15 {
		return out
	}
	inside = append(slices.Clip(inside), o)
	for _, f := range w.info(o).fields {
		d, ok := f.Node.(*syntax.Field)
		if !ok || d.Default != nil || f.HasAttr("required") || isShared(d.Type) {
			continue
		}
		switch t := w.Under(o.Pkg, f.Type).(type) {
		case *Pointer:
			out = append(out, prefix+f.Name)
		case *Named:
			out = w.bare(w.decl(o.Pkg, t), inside, prefix+f.Name+".", out)
		default:
			if t == Voidptr {
				out = append(out, prefix+f.Name)
			}
		}
	}
	return out
}
