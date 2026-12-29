package ide

import (
	"context"
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

// typeIn is a type declaration with the package it is seen from.
type typeIn struct {
	w   *sema.World
	pkg *sema.Package
	obj *sema.Object
}

func (t typeIn) isInterface() bool { return t.obj.Kind == sema.InterfaceObj }

// gives returns what t has for the member m of an interface. Nobody wrote the `str` that V
// gives every type, nor that of an alias of a type like int.
func (t typeIn) gives(m *sema.Object) *sema.Object {
	x := t.w.Gives(t.pkg, t.obj, m)
	if x != nil && x.Name == "str" && x.Pkg == t.w.Builtin && t.obj.Kind == sema.AliasObj {
		return nil
	}
	return x
}

// implements reports whether t implements the interface i. It has to have some of what i
// asks for.
func (t typeIn) implements(i typeIn) bool {
	return slices.ContainsFunc(i.w.Demands(i.pkg, i.obj), func(m sema.Member) bool { return t.gives(m.Obj) != nil }) &&
		t.w.Implements(t.pkg, t.obj, i.obj)
}

// typesOf lists the types declared in some files, and those that have a method called
// name there.
func typesOf(ctx context.Context, s *cache.Snapshot, files []string, name string) []typeIn {
	found := make([][]typeIn, len(files))
	cache.Parallel(len(files), func(i int) {
		if ctx.Err() != nil {
			return
		}
		w, p, u := s.PackageOf(files[i])
		if p == nil {
			return
		}
		p.Types(func(o *sema.Object) {
			if o.Unit == u && o.Lang == "" {
				found[i] = append(found[i], typeIn{w, p, o})
			}
		})
		for _, o := range p.Receivers(u, name) {
			if o.Unit != u {
				found[i] = append(found[i], typeIn{w, p, o})
			}
		}
	})
	return slices.Concat(found...)
}

// foreignTypes lists the types of the modules that the files import, and those of
// builtin. The files are those under roots, whose own types are left out.
func foreignTypes(s *cache.Snapshot, roots, files []string) []typeIn {
	w := s.World(s.Config.Target)
	type key struct{ dir, path string }
	seen := map[key]bool{}
	pkgs := map[*sema.Package]bool{}
	for _, p := range always(s) {
		if !inside(roots, p.Dir) {
			pkgs[p] = true
		}
	}
	for _, path := range files {
		for _, im := range s.Imports(path) {
			if k := (key{filepath.Dir(path), im}); !seen[k] {
				seen[k] = true
				if p := w.Package(s.Import(path, im)); p != nil && !inside(roots, p.Dir) {
					pkgs[p] = true
				}
			}
		}
	}
	var out []typeIn
	for p := range pkgs {
		p.Types(func(o *sema.Object) {
			if o.Lang == "" {
				out = append(out, typeIn{w, p, o})
			}
		})
	}
	return out
}

// containing keeps the files whose text has one of the words. Most of them are below roots.
func containing(ctx context.Context, s *cache.Snapshot, roots, files []string, words ...string) []string {
	named := s.Naming(ctx, roots, files, words...)
	return slices.DeleteFunc(slices.Clone(files), func(f string) bool {
		_, ok := slices.BinarySearch(named, f)
		return !ok
	})
}

// having lists the types that have a member called name, by themselves or through
// what they embed.
func having(ctx context.Context, s *cache.Snapshot, roots, files []string, name string) []typeIn {
	var out []typeIn
	done := map[string]bool{}
	for words := []string{name}; len(words) > 0; {
		next := containing(ctx, s, roots, slices.DeleteFunc(slices.Clone(files), func(f string) bool { return done[f] }), words...)
		words = nil
		for _, t := range typesOf(ctx, s, next, name) {
			if t.w.MemberOf(t.pkg, t.obj, name) != nil {
				out = append(out, t)
				words = append(words, t.obj.Name) // something may embed it
			}
		}
		for _, f := range next {
			done[f] = true
		}
	}
	return out
}

// link is a member of an interface with what stands for it in a type.
type link struct{ iface, impl *sema.Object }

// links pairs the members called name of the interfaces with those of the types
// that implement them, in some files under roots.
func links(ctx context.Context, s *cache.Snapshot, roots, files []string, name string) []link {
	types := having(ctx, s, roots, files, name)
	member := func(iface *sema.Object, w *sema.World) *sema.Object {
		for _, m := range w.MembersOf(iface) {
			if m.Name == name {
				return m
			}
		}
		return nil
	}
	var out []link
	for _, i := range append(foreignTypes(s, roots, files), types...) {
		if !i.isInterface() {
			continue
		}
		m := member(i.obj, i.w)
		if m == nil {
			continue
		}
		for _, t := range types {
			if ctx.Err() != nil || t.obj.Same(i.obj) {
				continue
			}
			if x := t.gives(m); x != nil && !x.Same(m) && t.w.Implements(t.pkg, t.obj, i.obj) {
				out = append(out, link{m, x})
			}
		}
	}
	return out
}

// shared pairs the fields called name of the variants of each sum type that lets
// them be read without knowing the variant.
func shared(ctx context.Context, s *cache.Snapshot, roots, files []string, name string) []link {
	var out []link
	for _, t := range having(ctx, s, roots, files, name) {
		if t.obj.Kind != sema.SumObj {
			continue
		}
		first := t.w.MemberOf(t.pkg, t.obj, name)
		for _, v := range t.w.VariantsOf(t.pkg, t.obj) {
			if m := t.w.MemberOf(t.pkg, v, name); m != nil && first != nil && !m.Same(first) {
				out = append(out, link{first, m})
			}
		}
	}
	return out
}

// family returns o with what must keep the same name: what other platforms have in
// its place, and the members that let types implement the interfaces they do. With
// sums, also the fields that are read through a sum type.
func family(ctx context.Context, s *cache.Snapshot, roots []string, o *sema.Object, sums bool) []*sema.Object {
	var all []link
	if o.Kind == sema.MethodObj || o.Kind == sema.FieldObj {
		files := related(s, roots, o)
		all = links(ctx, s, roots, files, o.Name)
		if sums {
			all = append(all, shared(ctx, s, roots, files, o.Name)...)
		}
	}
	out := []*sema.Object{o}
	add := func(x *sema.Object) {
		if !slices.ContainsFunc(out, x.Same) {
			out = append(out, x)
		}
	}
	for i := 0; i < len(out); i++ {
		for _, x := range withTwins(s, out[i]) {
			add(x)
		}
		for _, l := range all {
			if l.iface.Same(out[i]) {
				add(l.impl)
			} else if l.impl.Same(out[i]) {
				add(l.iface)
			}
		}
	}
	return out
}

func ownerName(o *sema.Object) string {
	if o.Owner != nil {
		return o.Pkg.Name + "." + o.Owner.Name
	}
	return o.Pkg.Name
}

// Implementations returns the types that implement the interface at off, or the
// interfaces that the type there implements, with the variants that it has. For a method
// it returns methods.
func Implementations(ctx context.Context, s *cache.Snapshot, roots []string, path string, off int) []Location {
	s = s.Exact()
	v := open(s, path)
	if v == nil {
		return nil
	}
	u := v.in.UseAt(off)
	if u == nil || u.Obj == nil || u.Obj.Unit == nil {
		return nil
	}
	var found []*sema.Object
	o := u.Obj
	switch {
	case o.Kind == sema.MethodObj || o.Kind == sema.FieldObj:
		files := related(s, roots, o)
		for _, l := range links(ctx, s, roots, files, o.Name) {
			if l.iface.Same(o) {
				found = append(found, l.impl)
			} else if l.impl.Same(o) {
				found = append(found, l.iface)
			}
		}
		if o.Owner != nil && o.Owner.Kind == sema.InterfaceObj {
			i := typeIn{v.in.World, o.Pkg, o.Owner}
			for _, t := range foreignTypes(s, roots, files) { // which nothing can rename, so they are no links
				if x := t.gives(o); x != nil && !t.isInterface() && t.implements(i) {
					found = append(found, x)
				}
			}
		}
	case o.Kind == sema.InterfaceObj:
		i := typeIn{v.in.World, o.Pkg, o}
		members := i.w.Demands(i.pkg, i.obj)
		if len(members) == 0 {
			return nil
		}
		// One that is not `str`, which V gives to types that do not write it.
		name := members[max(0, slices.IndexFunc(members, func(m sema.Member) bool { return m.Name != "str" }))].Name
		files := related(s, roots, o)
		for _, t := range append(foreignTypes(s, roots, files), having(ctx, s, roots, files, name)...) {
			if !t.isInterface() && t.implements(i) {
				found = append(found, t.obj)
			}
		}
	case o.Kind.IsType():
		files := related(s, roots, o)
		w, pkg, _ := s.PackageOf(o.Unit.Path)
		t := typeIn{w, pkg, o}
		if o.Kind == sema.SumObj {
			found = w.VariantsOf(pkg, o)
		}
		for _, i := range append(foreignTypes(s, roots, files), typesOf(ctx, s, containing(ctx, s, roots, files, "interface"), "")...) {
			if i.isInterface() && t.implements(i) {
				found = append(found, i.obj)
			}
		}
	}
	var out []Location
	for _, x := range found {
		if x.Same(o) { // a sum type can hold a reference to one of its own
			continue
		}
		if l, ok := locate(s, x); ok && !slices.Contains(out, l) {
			out = append(out, l)
		}
	}
	slices.SortFunc(out, func(a, b Location) int {
		if c := strings.Compare(a.File.Path, b.File.Path); c != 0 {
			return c
		}
		return int(a.Span.P - b.Span.P)
	})
	return out
}
