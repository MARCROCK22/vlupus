package ide

import (
	"context"
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// isLocal reports whether o can only be named in the file that declares it.
func isLocal(o *sema.Object) bool {
	switch o.Kind {
	case sema.VarObj, sema.ParamObj, sema.TypeParamObj, sema.ModuleObj, sema.LabelObj:
		return true
	}
	return false
}

// Many is how many files have to be looked at for the result not to be kept. It only
// changes in programs that are going to ask about everything.
var Many = 200

// candidates lists the files that may name o, among those with one of some words.
func candidates(ctx context.Context, s *cache.Snapshot, roots []string, path string, o *sema.Object, words ...string) []string {
	if isLocal(o) {
		if o.Unit != nil {
			path = o.Unit.Path
		}
		return []string{path}
	}
	own := []string{path} // and those of its module
	if o.Unit != nil {
		_, dirs := s.Spread(filepath.Dir(o.Unit.Path))
		for _, dir := range dirs {
			for _, n := range s.List(dir) {
				if ext := filepath.Ext(n); ext == ".v" || ext == ".vsh" {
					own = append(own, filepath.Join(dir, n))
				}
			}
		}
	}
	files := s.Naming(ctx, roots, own, words...)
	if !o.Pub && o.Lang == "" && (o.Kind == sema.FnObj || o.Kind == sema.ConstObj || o.Kind == sema.GlobalObj) {
		// V lets the tests of any module use these, and so do the folders of builtin. Types
		// and methods that are private can be used from other modules too.
		b, common := s.World(s.Config.Target).Builtin, everywhere(s, o)
		files = slices.DeleteFunc(files, func(f string) bool {
			return !project.IsTest(filepath.Base(f)) && !slices.Contains(own, f) && !(common && project.Within(f, b.Dir))
		})
	}
	return seeing(s, files, o)
}

// withTwins returns o and what is declared in its place for other platforms.
func withTwins(s *cache.Snapshot, o *sema.Object) []*sema.Object {
	out := []*sema.Object{o}
	if !isLocal(o) {
		out = append(out, s.World(s.Config.Target).Twins(o)...)
	}
	return out
}

// uses finds every place that names one of objs, which share their name. With
// doubts it also returns the places with that name whose meaning is not known, for which
// nothing can be apart in s, and those that have one of the names in C.
func uses(ctx context.Context, s *cache.Snapshot, files []string, objs []*sema.Object, doubts bool, asC ...string) (refs []Reference, unsure []Location) {
	o := objs[0]
	found := make([][]Reference, len(files))
	maybe := make([][]Location, len(files))
	cache.Parallel(len(files), func(i int) {
		if ctx.Err() != nil {
			return
		}
		f := s.File(files[i])
		last := syntax.Span{P: -1, E: -1}
		s.Uses(files[i], o.Name, func(n *cache.Names) {
			for j := range n.Uses {
				u := &n.Uses[j]
				at := syntax.Span{P: u.Span.P + n.By, E: u.Span.E + n.By}
				var with []*sema.Object
				if u.Obj == nil {
					if with = several(s, f, u, at, o.Name); !slices.ContainsFunc(with, func(x *sema.Object) bool { return slices.ContainsFunc(objs, x.Same) }) {
						continue
					}
				} else if u.Obj.Name != o.Name || !slices.ContainsFunc(objs, u.Obj.Same) {
					continue
				}
				if at != last {
					last = at
					found[i] = append(found[i], Reference{Location{f, at}, u.Def, with})
				}
			}
		})
		if !doubts {
			return
		}
		in := s.Check(files[i])
		if in == nil {
			return
		}
		for _, d := range in.Unit.File.Decls {
			if fn, ok := d.(*syntax.FnDecl); ok && isLocal(o) && o.Kind != sema.ModuleObj && !fn.Span.Contains(o.Span.Pos()) {
				continue
			}
			if text := f.Text()[d.Pos():d.End()]; !strings.Contains(text, o.Name) && !hasTemplate(text) {
				continue
			}
			for _, m := range foreign(s, f, d, o.Name) {
				if m.File == f && in.UseAt(m.Span.Pos()) != nil {
					continue // it is V after all
				}
				if !isLocal(o) || o.Kind == sema.ModuleObj || o.Kind == sema.LabelObj || slices.ContainsFunc(reach(in, o), func(sp syntax.Span) bool { return sp.Contains(m.from.Pos()) }) {
					maybe[i] = append(maybe[i], m.Location)
				}
			}
			if !isLocal(o) { // the uses of a local are all known
				maybe[i] = append(maybe[i], unknown(in, f, d, o, asC)...)
			}
		}
	})
	refs, unsure = slices.Concat(found...), slices.Concat(maybe...)
	for _, o := range objs {
		// The branch of a $if that is not for this platform is not analyzed.
		if l, ok := locate(s, o); ok && slices.Contains(files, l.File.Path) && !slices.ContainsFunc(refs, func(r Reference) bool { return r.Location == l }) {
			refs = append(refs, Reference{l, true, nil})
			unsure = slices.DeleteFunc(unsure, func(x Location) bool { return x == l })
		}
	}
	return refs, unsure
}

// several returns the members that a use can mean, if it is one of a name that a branch for
// several types uses, since each of them has it.
func several(s *cache.Snapshot, f *cache.File, u *sema.Use, at syntax.Span, name string) []*sema.Object {
	if u.Role != sema.Field && u.Role != sema.Method || sema.Plain(at.Text(f.Text())) != name {
		return nil
	}
	in, off := s.Look(f.Path, at.Pos())
	return in.SharedAt(off)
}

// unknown lists the places of a declaration that have the name of o and could mean it, for
// nothing tells what they mean. It is the end of its name in C, one of asC.
func unknown(in *sema.Info, f *cache.File, d syntax.Stmt, o *sema.Object, asC []string) (out []Location) {
	members := map[*syntax.Ident]bool{} // the names that follow a dot or precede a colon
	// In generic code V takes f() for a method of the receiver when there is no function f.
	var called *syntax.Ident
	fn, own := d.(*syntax.FnDecl)
	own = own && fn.Receiver != nil && o.Kind == sema.MethodObj
	syntax.Walk(d, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.ModuleDecl, *syntax.ImportDecl:
			return false
		case *syntax.Selector:
			members[n.Sel] = true
		case *syntax.Arg:
			members[n.Name] = true
		case *syntax.EnumVal:
			members[n.Name] = true
		case *syntax.Call:
			called, _ = n.Fn.(*syntax.Ident)
		case *syntax.Ident:
			if sema.Plain(n.Name) == o.Name && (members[n] == isMember(o) || o.Kind == sema.StructObj || own && n == called) {
				if u := in.UseAt(n.Pos()); u == nil || u.Obj == nil && (u.Role == sema.Field || u.Role == sema.Method) && in.SharedAt(n.Pos()) == nil {
					out = append(out, Location{f, n.Span})
				}
			} else if strings.HasSuffix(n.Name, o.Name) && slices.Contains(asC, n.Name) {
				out = append(out, Location{f, syntax.Span{P: n.Span.E - int32(len(o.Name)), E: n.Span.E}})
			}
		}
		return true
	})
	return out
}

// Reference is a place that names something.
type Reference struct {
	Location
	Def  bool
	with []*sema.Object // all that the name means there, if that is several members
}

// named returns what the name at off means: several members where a branch for several types
// uses what each of them has.
func (v *view) named(off int) []*sema.Object {
	if u := v.in.UseAt(off); u != nil && u.Obj != nil {
		return []*sema.Object{u.Obj}
	}
	return v.in.SharedAt(off)
}

// References lists the places in the files under roots that name what is at off.
func References(ctx context.Context, s *cache.Snapshot, roots []string, path string, off int) []Reference {
	v, at := look(s, path, off)
	if v == nil {
		return nil
	}
	objs := v.named(at)
	if len(objs) == 0 || objs[0].Magic {
		return nil
	}
	var files []string
	for _, o := range objs {
		files = append(files, candidates(ctx, s, roots, path, o, o.Name)...)
	}
	slices.Sort(files)
	files = slices.Compact(files)
	if len(files) > Many {
		s = s.Aside()
		if objs = open(s, path).named(off); len(objs) == 0 {
			return nil
		}
	}
	var all []*sema.Object
	for _, o := range objs {
		all = append(all, withTwins(s, o)...)
	}
	refs, _ := uses(ctx, s, files, all, false)
	return refs
}

// Highlight lists the places in the same file that name what is at off.
func Highlight(s *cache.Snapshot, path string, off int) []Reference {
	v, off := look(s, path, off)
	if v == nil {
		return nil
	}
	objs := v.named(off)
	if len(objs) == 0 {
		return nil
	}
	name := objs[0].Name
	one := func(x *sema.Object) bool {
		return x.Name == name && slices.ContainsFunc(objs, func(o *sema.Object) bool {
			// `it` and `err` have no declaration to compare, and a closure has a copy of them.
			return x == o || o.Magic && o.Node != nil && x.Node == o.Node || !o.Magic && o.Same(x)
		})
	}
	var refs []Reference
	last := syntax.Span{P: -1, E: -1}
	s.Uses(path, name, func(n *cache.Names) {
		for i := range n.Uses {
			x := &n.Uses[i]
			at := syntax.Span{P: x.Span.P + n.By, E: x.Span.E + n.By}
			if at == last || x.Obj != nil && !one(x.Obj) {
				continue
			}
			if x.Obj == nil && !slices.ContainsFunc(several(s, v.file, x, at, name), one) {
				continue
			}
			last = at
			refs = append(refs, Reference{Location{v.file, at}, x.Def && !x.Obj.Magic, nil})
		}
	})
	for _, o := range objs {
		// The branch of a $if that is not for this platform is not analyzed.
		if l, ok := locate(s, o); ok && l.File == v.file && !slices.ContainsFunc(refs, func(r Reference) bool { return r.Location == l }) {
			refs = append(refs, Reference{l, true, nil})
		}
	}
	return refs
}
