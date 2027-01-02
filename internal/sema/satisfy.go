package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file tells which types implement an interface. The check of a program lets pass
// what it is not certain of, see assignable. Here a type has to have all that the
// interface asks for, with the types that V wants.

// proof is an attempt to show that a type implements an interface.
type proof struct {
	*env
	open  []comparison    // what is being shown: V does not count on it on the way
	bound map[string]Type // what the type parameters of both stand for
	depth int             // how far down the types that are being compared are
}

// Implements reports whether type t, seen from pkg, can be used as the interface
// iface.
func (w *World) Implements(pkg *Package, t, iface *Object) bool {
	generic := func(o *Object, mark string) *Named {
		var args []Type
		for _, name := range o.TypeParams() {
			args = append(args, &TypeParam{name + mark})
		}
		return named(o, args)
	}
	p := &proof{env: &env{w: w, pkg: pkg, unit: t.Unit}, bound: map[string]Type{}}
	return p.implements(generic(t, " of the type"), generic(iface, ""), iface)
}

// Demands lists what an interface asks for, by itself or through those it embeds.
func (w *World) Demands(pkg *Package, iface *Object) []Member {
	return (&env{w: w, pkg: pkg, unit: iface.Unit}).demands(named(iface, nil), iface)
}

func (e *env) demands(n *Named, o *Object) (out []Member) {
	done := map[*Object]bool{}
	var walk func(n *Named, o *Object)
	walk = func(n *Named, o *Object) {
		if done[o] {
			return
		}
		done[o] = true
		in, args := e.w.info(o), typeArgs(o.TypeParams(), n.Args)
		for _, m := range slices.Concat(in.methods, in.fields) {
			x := e.memberOf(m, args)
			if !slices.ContainsFunc(out, func(y Member) bool { return y.Name == x.Name && y.Method == x.Method }) {
				out = append(out, x)
			}
		}
		for _, em := range in.embeds {
			if en, ok := e.w.Under(e.pkg, subst(em, args)).(*Named); ok {
				if eo := e.w.decl(e.pkg, en); eo != nil && eo.Kind == InterfaceObj {
					walk(en, eo)
				}
			}
		}
	}
	walk(n, o)
	return out
}

// memberOf returns a field or method written in the declaration of a type.
func (e *env) memberOf(o *Object, args map[string]Type) Member {
	m := Member{Obj: o, Name: o.Name, Mut: o.Mut}
	if d, ok := o.Node.(*syntax.FnDecl); ok {
		m.Method, m.Mut = true, d.Mut
	}
	m.Type = subst(e.w.TypeOf(o), args)
	return m
}

// Gives returns the field or method of type t, seen from pkg, that stands for the member m
// of an interface. It is nil if there is none that is written.
func (w *World) Gives(pkg *Package, t, m *Object) *Object {
	got, _ := (&env{w: w, pkg: pkg, unit: t.Unit}).gives(named(t, nil), m.Name, m.Kind == MethodObj, map[*Object]bool{})
	return got.Obj
}

// gives finds the method of a type, or its field, that an interface can use. Unlike
// x.name, it does not take one for the other.
func (e *env) gives(t Type, name string, method bool, done map[*Object]bool) (Member, bool) {
	n, ok := deref(t).(*Named)
	if !ok {
		if !method {
			return Member{}, false
		}
		m, f := e.memberDepth(t, name, true, 0)
		if f != present || !m.Method || m.Obj == nil {
			return Member{}, false
		}
		if m.Obj == e.w.Builtin.method("array", name) || m.Obj == e.w.Builtin.method("map", name) {
			// It counts as it is written, whatever the list holds, and only for a list.
			_, fixed := deref(t).(*Fixed)
			m.Type = e.w.Signature(m.Obj)
			return m, !fixed
		}
		return m, true
	}
	o := e.w.decl(e.pkg, n)
	if o == nil || done[o] {
		return Member{}, false
	}
	done[o] = true
	if method {
		if m, ok := e.ownMethod(n, name); ok {
			return m, true
		}
	}
	in, args := e.w.info(o), typeArgs(o.TypeParams(), n.Args)
	inside := in.embeds
	switch o.Kind {
	case StructObj, InterfaceObj:
		list := in.fields
		if method {
			list = in.methods
		}
		for _, m := range list {
			if m.Name == name {
				return e.memberOf(m, args), true
			}
		}
	case AliasObj:
		inside = in.variants
	}
	for _, x := range inside {
		m, ok := e.gives(subst(x, args), name, method, done)
		if !ok {
			continue
		}
		if f, _ := m.Type.(*Fn); f != nil && o.Kind == StructObj {
			// In a struct with a Holder[int], what the methods of Holder return is still a T for
			// V, which is nothing that an interface wants.
			if w := e.w.Signature(m.Obj); w != nil && !known(w.Ret) {
				m.Type = &Fn{Params: f.Params, Variadic: f.Variadic, Ret: &Tuple{}}
			}
		}
		return m, true
	}
	return Member{}, false
}

// collection reports whether t is a list or a map. For V they implement no interface that
// asks for a method. An alias of one can.
func (e *env) collection(t Type) bool {
	switch t := t.(type) {
	case *Array, *Map:
		return true
	case *Named:
		return t.Pkg == e.w.Builtin.Key && (t.Name == "array" || t.Name == "map")
	}
	return false
}

// printable reports whether V gives t a method str by itself.
func (e *env) printable(t Type) bool {
	switch u := e.w.Under(e.pkg, t).(type) {
	case *Named:
		o := e.w.decl(e.pkg, u)
		return o != nil && (o.Kind == StructObj || o.Kind == EnumObj)
	case *Basic:
		return u != Char
	case *Pointer, *Array, *Fixed, *Map:
		return true
	}
	return false
}

// iface returns the interface that t is, nil if it is something else.
func (e *env) iface(t Type) (*Named, *Object) {
	if n, ok := e.w.Under(e.pkg, t).(*Named); ok {
		if o := e.w.decl(e.pkg, n); o != nil && o.Kind == InterfaceObj {
			return n, o
		}
	}
	return nil, nil
}

func (p *proof) implements(t Type, n *Named, o *Object) bool {
	t = deref(t)
	_, from := p.iface(t)
	if o.Same(from) {
		return true
	}
	if len(p.open) > 20 || slices.ContainsFunc(p.open, func(c comparison) bool { return c.iface.Same(o) && identical(c.t, t) }) {
		return false
	}
	p.open = append(p.open, comparison{o, t})
	defer func() { p.open = p.open[:len(p.open)-1] }()
	for _, want := range p.demands(n, o) {
		if want.Method && p.collection(t) {
			return false
		}
		got, ok := p.gives(t, want.Name, want.Method, map[*Object]bool{})
		if !ok {
			if f, _ := want.Type.(*Fn); from == nil && want.Name == "str" && f != nil && len(f.Params) == 0 && f.Ret == String && p.printable(t) {
				continue
			}
			return false
		}
		if want.Method {
			// A value that can change has all its methods, but not what a method returns.
			if got.Mut && !want.Mut && len(p.open) > 1 {
				return false
			}
			w, _ := want.Type.(*Fn)
			g, _ := got.Type.(*Fn)
			if !p.signature(w, g) || from == nil && got.Obj != nil && got.Obj.HasAttr("unsafe") && !want.Obj.HasAttr("unsafe") {
				return false
			}
		} else if want.Mut && !got.Mut && from == nil {
			return false
		} else if w, g := p.settled(want.Type, got.Type); !p.interchangeable(w, g) {
			return false
		}
	}
	return true
}

// nothing is what no type is.
var nothing = &Basic{Name: "nothing"}

// settled replaces the type parameters of two types by what they stand for in each other.
// They cannot stand for what is not a value by itself.
func (p *proof) settled(a, b Type) (Type, Type) {
	unify(a, b, p.bound)
	unify(b, a, p.bound)
	for name, t := range p.bound {
		switch t.(type) {
		case *Tuple, *Result:
			p.bound[name] = nothing
		}
		if isVoid(t) {
			p.bound[name] = nothing
		}
	}
	return subst(a, p.bound), subst(b, p.bound)
}

// passed returns the type of a parameter as V compares it.
func (e *env) passed(f *Fn, i int) Type {
	x := f.Params[i]
	if f.Variadic && i == len(f.Params)-1 {
		return &Array{x.Type}
	}
	if _, ok := x.Type.(*Pointer); x.Mut && !ok {
		return &Pointer{x.Type}
	}
	return x.Type
}

// signature reports whether a method like got can be called as one like want.
func (p *proof) signature(want, got *Fn) bool {
	if want == nil || got == nil {
		return true
	}
	if len(want.Params) != len(got.Params) {
		return false
	}
	for i := range want.Params {
		w, g := p.settled(p.passed(want, i), p.passed(got, i))
		if p.pointers(w) != p.pointers(g) {
			return false
		}
		if wn, wo := p.iface(deref(w)); wo != nil {
			if _, o := p.iface(deref(g)); o == nil || !p.implements(g, wn, wo) {
				return false
			}
		} else if !p.interchangeable(w, g) {
			return false
		}
	}
	return p.result(p.settled(want.Ret, got.Ret))
}

// pointers counts the levels of a pointer.
func (e *env) pointers(t Type) (n int) {
	for range maxLevels {
		switch x := e.w.Under(e.pkg, t).(type) {
		case *Pointer:
			n++
			t = x.Elem
			continue
		case *Basic:
			if x == Voidptr || x == Byteptr || x == Charptr {
				n++
			}
		}
		return n
	}
	return n
}

// result reports whether what a method returns can stand for what an interface wants.
func (p *proof) result(want, got Type) bool {
	if p.depth++; p.depth > maxLevels {
		return false
	}
	defer func() { p.depth-- }()
	w, g := p.w.Under(p.pkg, want), p.w.Under(p.pkg, got)
	if identical(w, g) {
		return true
	}
	if _, several := g.(*Tuple); isVoid(w) != isVoid(g) || several && g != Type(w) {
		if _, both := w.(*Tuple); !both {
			return false
		}
	}
	switch w := w.(type) {
	case *Tuple:
		g, ok := g.(*Tuple)
		if !ok || len(w.Elems) != len(g.Elems) {
			return false
		}
		for i := range w.Elems {
			if !p.result(w.Elems[i], g.Elems[i]) {
				return false
			}
		}
		return true
	case *Option:
		g, ok := g.(*Option)
		return ok && p.held(w.Elem, g.Elem)
	case *Result:
		g, ok := g.(*Result)
		return ok && p.held(w.Elem, g.Elem)
	case *Fn:
		g, ok := g.(*Fn)
		return ok && p.signature(w, g)
	}
	n, o := p.iface(w)
	return o != nil && p.implements(g, n, o)
}

// held is result for what an option or a result holds.
func (p *proof) held(want, got Type) bool {
	want, got = p.w.Under(p.pkg, want), p.w.Under(p.pkg, got)
	switch want.(type) {
	case *Tuple:
		return p.result(want, got)
	case *Fn:
		return identical(want, got)
	}
	n, o := p.iface(want)
	return o != nil && p.implements(got, n, o)
}

// interchangeable reports whether V takes a value of either type for the other.
func (p *proof) interchangeable(a, b Type) bool {
	if p.depth++; p.depth > maxLevels {
		return false // types that name themselves: type A = []A
	}
	defer func() { p.depth-- }()
	a, b = p.w.Under(p.pkg, a), p.w.Under(p.pkg, b)
	if identical(a, b) {
		return true
	}
	an, ao := p.iface(a)
	bn, bo := p.iface(b)
	if ao != nil || bo != nil {
		return ao != nil && bo != nil && p.implements(a, bn, bo) && p.implements(b, an, ao)
	}
	switch a := a.(type) {
	case *Basic:
		switch b := b.(type) {
		case *Basic:
			if p.pointers(a) > 0 && p.pointers(b) > 0 {
				return a == Voidptr || b == Voidptr
			}
			return isNumber(a) && isNumber(b) && a != Char && b != Char && isFloat(a) == isFloat(b)
		case *Pointer:
			return p.interchangeable(b, a)
		}
	case *Pointer:
		switch b := b.(type) {
		case *Basic:
			return b == Voidptr || b == Byteptr && p.w.Under(p.pkg, a.Elem) == U8 || b == Charptr && p.w.Under(p.pkg, a.Elem) == Char
		case *Pointer:
			return isVoid(a.Elem) || isVoid(b.Elem) || p.stored(a.Elem, b.Elem)
		}
	case *Option:
		b, ok := b.(*Option)
		return ok && p.interchangeable(a.Elem, b.Elem)
	case *Result:
		b, ok := b.(*Result)
		return ok && p.interchangeable(a.Elem, b.Elem)
	case *Array:
		b, ok := b.(*Array)
		return ok && p.stored(a.Elem, b.Elem)
	case *Fixed:
		b, ok := b.(*Fixed)
		return ok && (a.Len == b.Len || a.Len < 0 || b.Len < 0) && p.stored(a.Elem, b.Elem)
	case *Map:
		b, ok := b.(*Map)
		return ok && p.stored(a.Key, b.Key) && p.stored(a.Val, b.Val)
	case *Chan:
		b, ok := b.(*Chan)
		return ok && p.stored(a.Elem, b.Elem)
	case *Fn:
		b, ok := b.(*Fn)
		if !ok || len(a.Params) != len(b.Params) {
			return false
		}
		for i := range a.Params {
			if !p.stored(p.passed(a, i), p.passed(b, i)) {
				return false
			}
		}
		return p.stored(a.Ret, b.Ret)
	}
	return false
}

// stored is interchangeable for what is used in place, where a number is not converted.
func (p *proof) stored(a, b Type) bool {
	return p.interchangeable(a, b) && (!isNumber(p.w.Under(p.pkg, a)) || identical(p.w.Under(p.pkg, a), p.w.Under(p.pkg, b)))
}
