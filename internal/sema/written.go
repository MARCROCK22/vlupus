package sema

import (
	"slices"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// In a branch of `$if T is Shape` the members of T are those of Shape, but T is still any type
// that has them, and T is what is written. So the types to show are those of another check of
// the declaration, that does not listen to what the $if tells. Hardly any declaration needs it.

// told is what a declaration has if some branch of a $if tells what a type parameter is.
type told struct {
	names []string // the type parameters
	types []Type   // what they are
	once  sync.Once
	plain *Info // the declaration without what is told
}

// tells takes down that a branch tells what a type parameter is.
func (p *part) tells(name string, t Type) {
	if p.told == nil {
		p.told = &told{}
	}
	p.told.names = append(p.told.names, name)
	p.told.types = append(p.told.types, t)
}

// written returns what is known of the declaration at off to show it, nil if it is nothing else
// than what in has.
func (in *Info) written(off int) (t *told) {
	in.around(off, func(p *part) bool {
		if t = p.told; t != nil {
			t.once.Do(func() {
				t.plain = &Info{World: in.World, Pkg: in.Pkg, Unit: in.Unit, scope: &Scope{Span: in.scope.Span}, mute: in.mute, was: in.was, base: in.base}
				t.plain.parts = []*part{{in: t.plain, only: p.only, span: p.span, stmts: p.stmts, plain: true}}
			})
		}
		return t == nil
	})
	return t
}

// hides reports whether x, a type that is known, has what a branch tells where plain has the type
// parameter. This can be that of a function that is called too, which may have the same name.
func (t *told) hides(x, plain Type) bool {
	return has(plain, func(x Type) bool {
		p, ok := x.(*TypeParam)
		return ok && slices.Contains(t.names, p.Name)
	}) && (x == nil || has(x, func(x Type) bool {
		return known(x) && slices.ContainsFunc(t.types, func(t Type) bool { return identical(x, t) })
	}))
}

// Written returns u with the type to show.
func (in *Info) Written(u *Use) *Use {
	if t := in.written(u.Span.Pos()); t != nil && u.Obj != nil {
		w := t.plain.UseAt(u.Span.Pos())
		if w != nil && w.Obj != nil && (t.hides(u.Type, w.Type) || w.Type == nil && w.Obj.Pkg == nil && t.hides(u.Obj.Type, w.Obj.Type)) {
			return w
		}
	}
	return u
}

// WrittenType returns the type to show of an expression, nil if it is what TypeOf tells.
func (in *Info) WrittenType(x syntax.Expr) Type {
	if t := in.written(x.Pos()); t != nil {
		if w := t.plain.TypeOf(x); t.hides(in.TypeOf(x), w) {
			return w
		}
	}
	return nil
}

// WrittenCall is CallAt with the types to show.
func (in *Info) WrittenCall(off int) *CallInfo {
	c, t := in.CallAt(off), in.written(off)
	if c == nil || c.Fn == nil || t == nil {
		return c
	}
	w := t.plain.CallAt(off)
	if w == nil || w.Fn == nil || len(w.Fn.Params) != len(c.Fn.Params) {
		return c
	}
	f := *c.Fn
	f.Params = slices.Clone(f.Params)
	for i, p := range w.Fn.Params {
		if t.hides(f.Params[i].Type, p.Type) {
			f.Params[i].Type = p.Type
		}
	}
	if t.hides(f.Ret, w.Fn.Ret) {
		f.Ret = w.Fn.Ret
	}
	return &CallInfo{c.Call, c.Obj, c.Name, &f}
}

// WrittenLocals returns the types to show of what Scope.Visible tells around off, by where it is
// declared, if they are others.
func (in *Info) WrittenLocals(off int) map[syntax.Span]Type {
	t := in.written(off)
	if t == nil {
		return nil
	}
	out, known := map[syntax.Span]Type{}, map[syntax.Span]Type{}
	in.ScopeAt(off).Visible(off, func(o *Object, x Type) bool { known[o.Span] = x; return true })
	t.plain.ScopeAt(off).Visible(off, func(o *Object, w Type) bool {
		if t.hides(known[o.Span], w) {
			out[o.Span] = w
		}
		return true
	})
	return out
}
