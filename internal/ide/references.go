package ide

import (
	"context"
	"path/filepath"
	"slices"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// isLocal reports whether o can only be named in the file that declares it.
func isLocal(o *sema.Object) bool {
	switch o.Kind {
	case sema.VarObj, sema.ParamObj, sema.TypeParamObj, sema.ModuleObj:
		return true
	}
	return false
}

// many is how many files have to be looked at for the result not to be kept.
const many = 200

// candidates lists the files that may name o, among those with one of some words.
func candidates(ctx context.Context, s *cache.Snapshot, roots []string, path string, o *sema.Object, words ...string) []string {
	if isLocal(o) {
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
	if !(o.Pub || o.Kind == sema.FieldObj || o.Kind == sema.EnumValueObj || o.Kind == sema.VariantObj || o.Owner != nil) {
		// V lets the tests of any module use private functions and constants.
		files = slices.DeleteFunc(files, func(f string) bool { return !project.IsTest(filepath.Base(f)) && !slices.Contains(own, f) })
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
// doubts it also returns the places with that name whose meaning is not known.
func uses(ctx context.Context, s *cache.Snapshot, files []string, objs []*sema.Object, doubts bool) (refs []Reference, unsure []Location) {
	o := objs[0]
	check := s.Check
	if len(files) > many && !doubts {
		check = s.CheckOnce
	}
	found := make([][]Reference, len(files))
	maybe := make([][]Location, len(files))
	cache.Parallel(len(files), func(i int) {
		if ctx.Err() != nil {
			return
		}
		in := check(files[i])
		if in == nil {
			return
		}
		f := s.File(files[i])
		last := syntax.Span{P: -1, E: -1}
		for _, u := range in.Mentions(o.Name) {
			if u.Span != last && slices.ContainsFunc(objs, u.Obj.Same) {
				last = u.Span
				found[i] = append(found[i], Reference{Location{f, u.Span}, u.Def})
			}
		}
		if !doubts {
			return
		}
		for _, d := range in.Unit.File.Decls {
			for _, m := range foreign(s, f, d, o.Name) {
				if !isLocal(o) || slices.ContainsFunc(reach(in, o), func(sp syntax.Span) bool { return sp.Contains(m.from.Pos()) }) {
					maybe[i] = append(maybe[i], m.Location)
				}
			}
			if isLocal(o) {
				continue // its uses are all known
			}
			members := map[*syntax.Ident]bool{} // the names that follow a dot or precede a colon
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
				case *syntax.Ident:
					if sema.Plain(n.Name) == o.Name && members[n] == isMember(o) && in.UseAt(n.Pos()) == nil {
						maybe[i] = append(maybe[i], Location{f, n.Span})
					}
				}
				return true
			})
		}
	})
	refs, unsure = slices.Concat(found...), slices.Concat(maybe...)
	for _, o := range objs {
		// The branch of a $if that is not for this platform is not analyzed.
		if l, ok := locate(s, o); ok && slices.Contains(files, l.File.Path) && !slices.ContainsFunc(refs, func(r Reference) bool { return r.Location == l }) {
			refs = append(refs, Reference{l, true})
			unsure = slices.DeleteFunc(unsure, func(x Location) bool { return x == l })
		}
	}
	return refs, unsure
}

// Reference is a place that names something.
type Reference struct {
	Location
	Def bool
}

// References lists the places in the files under roots that name what is at off.
func References(ctx context.Context, s *cache.Snapshot, roots []string, path string, off int) []Reference {
	v := open(s, path)
	if v == nil {
		return nil
	}
	u := v.in.UseAt(off)
	if u == nil || u.Obj == nil || u.Obj.Magic {
		return nil
	}
	files := candidates(ctx, s, roots, path, u.Obj, u.Obj.Name)
	if len(files) > many {
		s = s.Aside()
	}
	refs, _ := uses(ctx, s, files, withTwins(s, u.Obj), false)
	return refs
}

// Highlight lists the places in the same file that name what is at off.
func Highlight(s *cache.Snapshot, path string, off int) []Reference {
	v := open(s, path)
	if v == nil {
		return nil
	}
	u := v.in.UseAt(off)
	if u == nil || u.Obj == nil {
		return nil
	}
	if u.Obj.Magic { // `it` and `err` have no declaration to compare
		var refs []Reference
		for _, x := range v.in.Uses {
			if x.Obj == u.Obj {
				refs = append(refs, Reference{Location{v.file, x.Span}, false})
			}
		}
		return refs
	}
	refs, _ := uses(context.Background(), s, []string{path}, []*sema.Object{u.Obj}, false)
	return refs
}
