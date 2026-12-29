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
	case sema.VarObj, sema.ParamObj, sema.TypeParamObj, sema.ModuleObj, sema.LabelObj:
		return true
	}
	return false
}

// Many is how many files have to be looked at for the result not to be kept.
const Many = 200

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
	// Every file that has the module sees the names of C, and all files those of builtin.
	if !(o.Pub || o.Lang != "" || everywhere(s, o) || o.Kind == sema.FieldObj || o.Kind == sema.EnumValueObj || o.Kind == sema.VariantObj || o.Owner != nil) {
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

// spelled returns the names that o is written with. In SQL a field can be written as its column.
func spelled(o *sema.Object) []string {
	if o.Kind == sema.FieldObj {
		if column := o.Column(); column != "" && column != o.Name {
			return []string{o.Name, column}
		}
	}
	return []string{o.Name}
}

// named calls yield for what a file has with the names of o.
func named(s *cache.Snapshot, path string, o *sema.Object, yield func(*cache.Names)) {
	for _, name := range spelled(o) {
		s.Uses(path, name, yield)
	}
}

// tidy puts in order the places found with several names, which can have come with each.
func tidy(refs []Reference, o *sema.Object) []Reference {
	if len(spelled(o)) == 1 {
		return refs
	}
	slices.SortFunc(refs, func(a, b Reference) int { return int(a.Span.P - b.Span.P) })
	return slices.Compact(refs)
}

// uses finds every place that names one of objs, which share their name. With
// doubts it also returns the places with that name whose meaning is not known, for which
// nothing can be apart in s.
func uses(ctx context.Context, s *cache.Snapshot, files []string, objs []*sema.Object, doubts bool) (refs []Reference, unsure []Location) {
	o := objs[0]
	found := make([][]Reference, len(files))
	maybe := make([][]Location, len(files))
	cache.Parallel(len(files), func(i int) {
		if ctx.Err() != nil {
			return
		}
		f := s.File(files[i])
		last := syntax.Span{P: -1, E: -1}
		named(s, files[i], o, func(n *cache.Names) {
			for j := range n.Uses {
				u := &n.Uses[j]
				if u.Obj == nil || u.Obj.Name != o.Name || !slices.ContainsFunc(objs, u.Obj.Same) {
					continue
				}
				if at := (syntax.Span{P: u.Span.P + n.By, E: u.Span.E + n.By}); at != last {
					last = at
					found[i] = append(found[i], Reference{Location{f, at}, u.Def})
				}
			}
		})
		found[i] = tidy(found[i], o)
		if !doubts {
			return
		}
		in := s.Check(files[i])
		if in == nil {
			return
		}
		for _, d := range in.Unit.File.Decls {
			for _, m := range foreign(s, f, d, o.Name) {
				if m.File == f && in.UseAt(m.Span.Pos()) != nil {
					continue // it is V after all
				}
				if !isLocal(o) || o.Kind == sema.ModuleObj || o.Kind == sema.LabelObj || slices.ContainsFunc(reach(in, o), func(sp syntax.Span) bool { return sp.Contains(m.from.Pos()) }) {
					maybe[i] = append(maybe[i], m.Location)
				}
			}
			if isLocal(o) {
				continue // its uses are all known
			}
			members := map[*syntax.Ident]bool{} // the names that follow a dot or precede a colon, and the columns
			column := func(x syntax.Expr) {
				if id, ok := x.(*syntax.Ident); ok {
					members[id] = true
				}
			}
			compared := func(b *syntax.Binary) { column(b.X) }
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
				case *syntax.SqlStmt:
					for _, x := range slices.Concat(n.Columns, n.By) {
						column(x)
					}
					for _, b := range slices.Concat(n.Sets, n.Tests) {
						compared(b)
					}
				case *syntax.MapLit:
					for i := 0; n.Orm && i < len(n.Keys); i++ {
						syntax.Terms(n.Keys[i], nil, compared)
					}
				case *syntax.Ident:
					if sema.Plain(n.Name) != o.Name || members[n] != isMember(o) {
						return true
					}
					if u := in.UseAt(n.Pos()); u == nil || u.Obj == nil && (u.Role == sema.Field || u.Role == sema.Method) {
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
	v, at := look(s, path, off)
	if v == nil {
		return nil
	}
	u := v.in.UseAt(at)
	if u == nil || u.Obj == nil || u.Obj.Magic {
		return nil
	}
	files := candidates(ctx, s, roots, path, u.Obj, spelled(u.Obj)...)
	if len(files) > Many {
		s = s.Aside()
		if u = open(s, path).in.UseAt(off); u == nil || u.Obj == nil {
			return nil
		}
	}
	refs, _ := uses(ctx, s, files, withTwins(s, u.Obj), false)
	return refs
}

// again reports whether what a file calls by a name may have other declarations: one in the
// code for some platforms, or one that a file for C replaces. It costs less than to look
// for them.
func again(s *cache.Snapshot, u *sema.Unit, name string) (found bool) {
	s.Uses(u.Path, name, func(n *cache.Names) {
		found = found || slices.ContainsFunc(n.Uses, func(x sema.Use) bool { return x.Obj != nil && x.Obj.Name == name && x.Obj.Replaces() })
	})
	return found || slices.ContainsFunc(u.File.Decls, func(d syntax.Stmt) bool {
		_, ok := d.(*syntax.ComptimeIfDecl)
		return ok && mentions(u.File.Src[d.Pos():d.End()], name)
	})
}

// Highlight lists the places in the same file that name what is at off.
func Highlight(s *cache.Snapshot, path string, off int) []Reference {
	v, off := look(s, path, off)
	if v == nil {
		return nil
	}
	objs := v.in.SharedAt(off)
	if u := v.in.UseAt(off); u != nil && u.Obj != nil {
		if objs = []*sema.Object{u.Obj}; again(s, v.in.Unit, u.Obj.Name) {
			objs = withTwins(s, u.Obj)
		}
	}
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
	named(s, path, objs[0], func(n *cache.Names) {
		for i := range n.Uses {
			x := &n.Uses[i]
			at := syntax.Span{P: x.Span.P + n.By, E: x.Span.E + n.By}
			if at == last || x.Obj != nil && !one(x.Obj) {
				continue
			}
			if x.Obj == nil {
				if x.Role != sema.Field && x.Role != sema.Method {
					continue
				}
				if in, off := s.Look(path, at.Pos()); !slices.ContainsFunc(in.SharedAt(off), one) {
					continue
				}
			}
			last = at
			refs = append(refs, Reference{Location{v.file, at}, x.Def && !x.Obj.Magic})
		}
	})
	refs = tidy(refs, objs[0])
	for _, o := range objs {
		// The branch of a $if that is not for this platform is not analyzed.
		if l, ok := locate(s, o); ok && l.File == v.file && !slices.ContainsFunc(refs, func(r Reference) bool { return r.Location == l }) {
			refs = append(refs, Reference{l, true})
		}
	}
	return refs
}
