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

// member returns what is called name in the declaration of an interface.
func (t typeIn) member(name string) *sema.Object {
	for _, m := range t.w.MembersOf(t.obj) {
		if m.Name == name {
			return m
		}
	}
	return nil
}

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
	type view struct { // each platform can give it other methods
		pkg *sema.Package
		declared
	}
	seen := map[view]bool{}
	done := map[string]bool{}
	for words := []string{name}; len(words) > 0; {
		next := containing(ctx, s, roots, slices.DeleteFunc(slices.Clone(files), func(f string) bool { return done[f] }), words...)
		words = nil
		for _, t := range typesOf(ctx, s, next, name) {
			at := view{t.pkg, declared{t.obj.Unit.Path, t.obj.Span.P}}
			if !seen[at] && t.w.MemberOf(t.pkg, t.obj, name) != nil {
				seen[at] = true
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
type link struct {
	iface, impl *sema.Object
	// apart says that the type is of builtin, or of a module that nothing can change, and
	// the interface is not. It has a method `clone`, but not because of the interfaces of others.
	apart bool
}

// links pairs the members called name of the interfaces with those of the types
// that implement them, in some files under roots.
func links(ctx context.Context, s *cache.Snapshot, roots, files []string, name string) []link {
	return linked(ctx, s, roots, files, having(ctx, s, roots, files, name), name)
}

// linked is links for the types of the files that have the member.
func linked(ctx context.Context, s *cache.Snapshot, roots, files []string, own []typeIn, name string) []link {
	types := foreignTypes(s, roots, files)
	foreign := len(types)
	types = append(types, own...)
	var out []link
	for n, i := range types {
		if !i.isInterface() {
			continue
		}
		m := i.member(name)
		if m == nil {
			continue
		}
		for k, t := range types {
			if ctx.Err() != nil || t.obj.Same(i.obj) || n < foreign && k < foreign {
				continue
			}
			// What a type has from C or JS goes on having its name.
			if x := t.gives(m); x != nil && !x.Same(m) && language(x) == "" && t.w.Implements(t.pkg, t.obj, i.obj) {
				out = append(out, link{m, x, k < foreign || everywhere(s, t.obj) && !everywhere(s, i.obj)})
			}
		}
	}
	return out
}

// tied lists the members called name that go with each other because of what some files do,
// such as to use a value of a type as an interface.
func tied(ctx context.Context, s *cache.Snapshot, files []string, name string) [][2]*sema.Object {
	if len(files) > Many {
		s = s.Aside()
	}
	found := make([][][2]*sema.Object, len(files))
	cache.Parallel(len(files), func(i int) {
		if ctx.Err() != nil {
			return
		}
		if in := s.Check(files[i]); in != nil {
			in.Ties(name, func(a, b *sema.Object) { found[i] = append(found[i], [2]*sema.Object{a, b}) })
		}
	})
	return slices.Concat(found...)
}

// elsewhere pairs the member called name of each alias with those of the types that are in
// its place for other platforms, which may be of other modules. The files for all of them use
// it by one name.
func elsewhere(s *cache.Snapshot, types []typeIn, name string) (out []link) {
	for _, t := range types {
		if t.obj.Kind != sema.AliasObj {
			continue
		}
		for _, twin := range t.w.Twins(t.obj) {
			w, p, _ := s.PackageOf(twin.Unit.Path)
			if p == nil || p.Lookup(twin.Name) == nil {
				continue
			}
			m, x := t.w.MemberOf(t.pkg, t.obj, name), w.MemberOf(p, p.Lookup(twin.Name), name)
			if m != nil && x != nil && !m.Same(x) {
				out = append(out, link{iface: m, impl: x})
			}
		}
	}
	return out
}

// shared pairs the fields called name of the variants of each sum type that lets
// them be read without knowing the variant.
func shared(types []typeIn, name string) []link {
	var out []link
	for _, t := range types {
		if t.obj.Kind != sema.SumObj {
			continue
		}
		first := t.w.FieldOf(t.pkg, t.obj, name)
		for _, v := range t.w.VariantsOf(t.pkg, t.obj) {
			if m := t.w.FieldOf(t.pkg, v, name); m != nil && first != nil && !m.Same(first) {
				out = append(out, link{iface: first, impl: m})
			}
		}
	}
	return out
}

// sizes are the fields of the maps and channels, which no code declares.
var sizes = []string{"len", "cap", "closed"}

// family returns objs with what must keep the same name: what other platforms have in
// their place, the members that let types implement the interfaces they do, and the type
// parameters of a type in its methods. With sums, also the fields that are read through
// a sum type.
func family(ctx context.Context, s *cache.Snapshot, roots []string, objs []*sema.Object, sums bool) []*sema.Object {
	known := map[string][]link{} // by module: each takes part in other programs
	used := map[string][][2]*sema.Object{}
	usedAs := func(m *sema.Object) [][2]*sema.Object {
		at := m.Pkg.Key
		if _, ok := used[at]; !ok {
			used[at] = tied(ctx, s, related(s, roots, m), m.Name)
		}
		return used[at]
	}
	out := slices.Clone(objs)
	add := func(x *sema.Object) {
		if !slices.ContainsFunc(out, x.Same) {
			out = append(out, x)
		}
	}
	for i := 0; i < len(out); i++ {
		x := out[i]
		if x.Magic {
			continue
		}
		for _, twin := range withTwins(s, x) {
			add(twin)
		}
		for _, other := range s.World(s.Config.Target).Overloads(x) {
			add(other)
		}
		if x.Kind == sema.TypeParamObj {
			if w, p, _ := s.PackageOf(x.Unit.Path); p != nil {
				for _, o := range w.SameParams(p, x) {
					add(o)
				}
			}
		}
		if x.Kind != sema.MethodObj && x.Kind != sema.FieldObj || i > 0 && !inside(roots, x.Unit.Path) {
			continue
		}
		all, ok := known[x.Pkg.Key]
		if !ok {
			files := related(s, roots, x)
			types := having(ctx, s, roots, files, x.Name)
			all = append(linked(ctx, s, roots, files, types, x.Name), elsewhere(s, types, x.Name)...)
			if sums {
				all = append(all, shared(types, x.Name)...)
			}
			known[x.Pkg.Key] = all
		}
		for _, l := range all {
			if !l.iface.Same(x) && !l.impl.Same(x) {
				continue
			}
			if l.apart && !slices.ContainsFunc(usedAs(l.iface), func(t [2]*sema.Object) bool { return l.iface.Same(t[0]) && l.impl.Same(t[1]) }) {
				continue
			}
			add(l.iface)
			add(l.impl)
		}
		if x.Owner != nil && x.Owner.Kind == sema.InterfaceObj && slices.Contains(sizes, x.Name) {
			for _, t := range usedAs(x) {
				if x.Same(t[0]) && t[1].Magic {
					add(t[1])
				}
			}
		}
	}
	return out
}

func ownerName(o *sema.Object) string {
	if o.Owner != nil {
		return o.Pkg.Name + "." + o.Owner.Name
	}
	if o.Pkg == nil {
		return o.Unit.Module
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
