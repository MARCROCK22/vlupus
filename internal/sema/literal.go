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
			if references && w.Under(pkg, u.Elem) != Void && !(f != nil && isShared(f)) && !(f == nil && w.givesAny(pkg, u.Elem, given)) {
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

func isShared(f *syntax.Field) bool {
	t, ok := f.Type.(*syntax.PrefixType)
	return ok && t.Op == syntax.KwShared
}
