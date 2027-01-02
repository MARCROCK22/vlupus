package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Needs lists the fields that V asks for in a literal of type t that sets those in given: the
// required ones, the references, which have no value by themselves, and those of a struct that
// needs something too. What an embedded struct needs is there under its own name.
func (w *World) Needs(pkg *Package, t Type, given map[string]bool) []Member {
	n, _ := w.Under(pkg, t).(*Named)
	return w.needs(pkg, n, given, n != nil && len(n.Args) == 0, nil)
}

// needs is Needs for a struct that is inside of others. V does not ask for the references of a
// generic one.
func (w *World) needs(pkg *Package, n *Named, given map[string]bool, references bool, inside []*Object) (out []Member) {
	if n == nil {
		return nil
	}
	o := w.decl(pkg, n)
	if o == nil || o.Kind != StructObj || slices.Contains(inside, o) || len(inside) > 15 {
		return nil
	}
	inside = append(slices.Clip(inside), o)
	references = references && o.Lang == ""
	add := func(m Member) {
		if !slices.ContainsFunc(out, func(x Member) bool { return x.Name == m.Name }) {
			out = append(out, m)
		}
	}
	for _, m := range w.Fields(pkg, n) {
		if given[m.Name] {
			continue
		}
		var f *syntax.Field // nil for what is embedded
		if m.Obj != nil {
			f, _ = m.Obj.Node.(*syntax.Field)
		}
		if f != nil && m.Obj.HasAttr("required") {
			add(m)
		}
		if f != nil && f.Default != nil {
			continue
		}
		switch u := w.Under(pkg, m.Type).(type) {
		case *Pointer:
			if references && w.Under(pkg, u.Elem) != Void && !(f != nil && isShared(f.Type)) && !(f == nil && w.givesAny(pkg, u.Elem, given)) {
				add(m)
			}
		case *Named:
			if f != nil {
				if len(w.needs(pkg, u, nil, references, inside)) > 0 {
					add(m)
				}
				continue
			}
			for _, x := range w.needs(pkg, u, given, references, inside) {
				add(x)
			}
		}
	}
	return out
}

// givesAny reports whether one of the fields of t is given.
func (w *World) givesAny(pkg *Package, t Type, given map[string]bool) bool {
	return slices.ContainsFunc(w.Fields(pkg, t), func(m Member) bool { return given[m.Name] })
}

func isShared(t syntax.Expr) bool {
	p, ok := t.(*syntax.PrefixType)
	return ok && p.Op == syntax.KwShared
}

// Fits reports whether V surely takes a value of type from where one of type to is given. Of a
// number it asks for the same type, although V converts some.
func (w *World) Fits(pkg *Package, to, from Type) bool {
	if r, ok := to.(*Result); ok {
		to = r.Elem
	}
	tu, fu := w.Under(pkg, to), w.Under(pkg, settle(from))
	if Same(tu, fu) {
		return true
	}
	if opt, ok := tu.(*Option); ok {
		if _, ref := fu.(*Pointer); ref { // V does not put one in an option of what can hold it
			_, ref = w.Under(pkg, opt.Elem).(*Pointer)
			return ref && w.Fits(pkg, opt.Elem, from)
		}
		return !isOption(w.Under(pkg, opt.Elem)) && w.Fits(pkg, opt.Elem, from)
	}
	n, ok := tu.(*Named)
	if !ok || !known(n) || !known(from) || fu == Void {
		return false
	}
	o := w.decl(pkg, n)
	if o == nil {
		return false
	}
	switch o.Kind {
	case InterfaceObj:
		f, ok := deref(fu).(*Named)
		if !ok {
			return false
		}
		s, e := w.decl(pkg, f), &env{w: w, pkg: pkg, unit: o.Unit}
		return s != nil && s.Kind == StructObj && s.Lang == "" && !e.isIError(to) && (&proof{env: e, bound: map[string]Type{}}).implements(from, n, o)
	case SumObj:
		in := w.info(o)
		return len(n.Args) == 0 && len(in.names) == 0 && slices.ContainsFunc(in.variants, func(v Type) bool { return Same(v, from) })
	}
	return false
}

// Same reports whether a and b are the same type, with nothing left open.
func Same(a, b Type) bool {
	a, b = settle(a), settle(b)
	if a == nil || b == nil || a == Void || !identical(a, b) {
		return false
	}
	switch x := a.(type) { // where identical is not that strict
	case *Named:
		if y, ok := b.(*Named); !ok || x.Name != y.Name {
			return false
		}
	case *Chan:
		if y, ok := b.(*Chan); !ok || x.Mut != y.Mut {
			return false
		}
	}
	ka, okA := KeyOf(a)
	kb, okB := KeyOf(b)
	if okA && okB {
		return ka == kb
	}
	return known(a) && known(b)
}

// NameOf returns the name at the end of a type, which is how whoever declares something with it
// writes it: Foo for []&mod.Foo. It is "" when the type has no name.
func NameOf(t Type) string {
	for {
		switch x := t.(type) {
		case *Named:
			return x.Name
		case *Basic:
			return x.Name
		case *Pointer:
			t = x.Elem
		case *Option:
			t = x.Elem
		case *Result:
			t = x.Elem
		case *Array:
			t = x.Elem
		case *Fixed:
			t = x.Elem
		case *Map:
			t = x.Val
		case *Chan:
			t = x.Elem
		default:
			return ""
		}
	}
}
