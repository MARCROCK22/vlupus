package ide

import (
	"context"
	"path/filepath"
	"regexp"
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
		return append([]string{path}, naming(ctx, s, roots, path, o)...)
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
	if !o.Pub && o.Lang == "" && o.Of() == "" && !everywhere(s, o) && (o.Kind == sema.FnObj || o.Kind == sema.ConstObj || o.Kind == sema.GlobalObj) {
		// V lets the tests of any module use these. Types and methods that are private can be
		// used from other modules too, every file that has the module sees the names of C, and
		// all files those of builtin.
		files = slices.DeleteFunc(files, func(f string) bool { return !project.IsTest(filepath.Base(f)) && !slices.Contains(own, f) })
	}
	return seeing(s, files, o)
}

// naming lists the other files with a call that gives an argument for the parameter o by its name.
func naming(ctx context.Context, s *cache.Snapshot, roots []string, path string, o *sema.Object) []string {
	if o.Kind != sema.ParamObj || o.Unit == nil {
		return nil
	}
	p, _ := o.Node.(*syntax.Param)
	for _, d := range o.Unit.File.Decls {
		fn, ok := d.(*syntax.FnDecl)
		if !ok || !slices.Contains(fn.Params, p) || fn.Static != nil || fn.Name == nil {
			continue
		}
		label := regexp.MustCompile(`\b` + regexp.QuoteMeta(o.Name) + `\s*:`)
		files := s.Naming(ctx, roots, nil, fn.Name.Name)
		return slices.DeleteFunc(files, func(f string) bool {
			if f == path {
				return true
			}
			file := s.File(f)
			return file == nil || !strings.Contains(file.Text(), o.Name) || !label.MatchString(file.Text())
		})
	}
	return nil
}

// withTwins returns some objects and what is declared in their place for other platforms.
func withTwins(s *cache.Snapshot, objs ...*sema.Object) (out []*sema.Object) {
	for _, o := range objs {
		out = append(out, o)
		if !isLocal(o) {
			out = append(out, s.World(s.Config.Target).Twins(o)...)
		}
	}
	return out
}

// spelled returns the names that some objects, which share theirs, are written with. In SQL a
// field can be written as its column.
func spelled(objs ...*sema.Object) []string {
	names := []string{objs[0].Name}
	for _, o := range objs {
		if o.Kind != sema.FieldObj {
			break
		}
		if column := o.Column(); column != "" && !slices.Contains(names, column) {
			names = append(names, column)
		}
	}
	return names
}

// tidy puts in order the places found with several names, which can have come with each.
func tidy(refs []Reference, names []string) []Reference {
	if len(names) == 1 {
		return refs
	}
	slices.SortFunc(refs, func(a, b Reference) int { return int(a.Span.P - b.Span.P) })
	return slices.Compact(refs)
}

// uses finds every place that names one of objs, which share their name. With
// doubts it also returns the places with that name whose meaning is not known, for which
// nothing can be apart in s, and those that have one of the names in C.
func uses(ctx context.Context, s *cache.Snapshot, files []string, objs []*sema.Object, doubts bool, asC ...string) (refs []Reference, unsure []Location) {
	o, names := objs[0], spelled(objs...)
	found := make([][]Reference, len(files))
	maybe := make([][]Location, len(files))
	cache.Parallel(len(files), func(i int) {
		if ctx.Err() != nil {
			return
		}
		f := s.File(files[i])
		last := syntax.Span{P: -1, E: -1}
		find := func(n *cache.Names) {
			for j := range n.Uses {
				u := &n.Uses[j]
				at := syntax.Span{P: u.Span.P + n.By, E: u.Span.E + n.By}
				if u.Obj == nil {
					if !slices.ContainsFunc(several(s, f, u, at, o.Name), func(x *sema.Object) bool { return slices.ContainsFunc(objs, x.Same) }) {
						continue
					}
				} else if u.Obj.Name != o.Name || !slices.ContainsFunc(objs, u.Obj.Same) {
					continue
				}
				if at != last {
					last = at
					found[i] = append(found[i], Reference{Location{f, at}, u.Def, u.Obj == nil})
				}
			}
		}
		for _, name := range names {
			s.Uses(files[i], name, find)
		}
		found[i] = tidy(found[i], names)
		if !doubts || isLocal(o) && o.Kind != sema.ModuleObj && o.Unit != nil && o.Unit.Path != files[i] {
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
			for _, m := range foreign(s, in, f, d, o) {
				if m.File == f && !m.column && in.UseAt(m.Span.Pos()) != nil {
					continue // it is V after all
				}
				if !isLocal(o) || o.Kind == sema.ModuleObj || o.Kind == sema.LabelObj || slices.ContainsFunc(reach(in, o), func(sp syntax.Span) bool { return sp.Contains(m.from.Pos()) }) {
					maybe[i] = append(maybe[i], m.Location)
				}
			}
			if !isLocal(o) { // the uses of a local are all known
				maybe[i] = append(maybe[i], unknown(in, f, d, objs, asC)...)
			}
		}
	})
	refs, unsure = slices.Concat(found...), slices.Concat(maybe...)
	for _, o := range objs {
		// The branch of a $if that is not for this platform is not analyzed.
		if l, ok := locate(s, o); ok && slices.Contains(files, l.File.Path) && !slices.ContainsFunc(refs, func(r Reference) bool { return r.Location == l }) {
			refs = append(refs, Reference{l, true, false})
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

// static reports whether o is a function or a constant of a type, as Point.new() and Point.max are.
func static(o *sema.Object) bool {
	fn, ok := o.Node.(*syntax.FnDecl)
	return ok && fn.Static != nil || o.Of() != ""
}

// unknown lists the places of a declaration that have the name of some objects and could mean
// them, for nothing tells what they mean. It is the end of their name in C, one of asC.
func unknown(in *sema.Info, f *cache.File, d syntax.Stmt, objs []*sema.Object, asC []string) (out []Location) {
	o := objs[0]
	inLists := !isMember(o) || slices.ContainsFunc(objs, func(o *sema.Object) bool { return ofLists(in.World, o) })
	members := map[*syntax.Ident]bool{} // the names that follow a dot or precede a colon, and the columns
	column := func(x syntax.Expr) {
		if id, ok := x.(*syntax.Ident); ok {
			members[id] = true
		}
	}
	compared := func(b *syntax.Binary) { column(b.X) }
	of := func(x syntax.Expr) bool { // x.f is a function: x is its module, or it can be its type
		if id, ok := x.(*syntax.Ident); ok {
			if u := in.UseAt(id.Pos()); u != nil && u.Obj != nil {
				return u.Obj.Kind == sema.ModuleObj && u.Obj.Import == o.Pkg.Dir || u.Obj.Kind == sema.TypeParamObj && static(o)
			}
		}
		return false
	}
	// In generic code V takes f() for a method of the receiver when there is no function f.
	var called *syntax.Ident
	fn, own := d.(*syntax.FnDecl)
	own = own && fn.Receiver != nil && o.Kind == sema.MethodObj && !slices.Contains(sema.BasicNames(), o.Name) // or it is bool(x)
	syntax.Walk(d, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.ModuleDecl, *syntax.ImportDecl:
			return false
		case *syntax.Selector:
			members[n.Sel] = !of(n.X) && (inLists || sema.Plain(n.Sel.Name) != o.Name || !isList(in, d, n.X))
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

// ofLists reports whether a list or a map can have a member: one of builtin, or one of an alias.
func ofLists(w *sema.World, o *sema.Object) bool {
	n, ok := w.OwnerOf(o).(*sema.Named)
	if !ok || o.Pkg == w.Builtin {
		return true
	}
	of := o.Pkg.Lookup(n.Name)
	return of == nil || of.Kind == sema.AliasObj
}

// isList reports whether x, of the type of a parameter, is in code only for lists and maps:
// a branch such as `$if T.unaliased_typ is $map`.
func isList(in *sema.Info, d syntax.Stmt, x syntax.Expr) (is bool) {
	id, ok := x.(*syntax.Ident)
	if !ok {
		return false
	}
	u := in.UseAt(id.Pos())
	if u == nil || u.Obj == nil {
		return false
	}
	t := u.Obj.Type
	for p, ok := t.(*sema.Pointer); ok; p, ok = t.(*sema.Pointer) {
		t = p.Elem
	}
	p, ok := t.(*sema.TypeParam)
	if !ok {
		return false
	}
	syntax.Walk(d, func(n syntax.Node) bool {
		if n.Pos() > x.Pos() || n.End() < x.End() {
			return false
		}
		if n, ok := n.(*syntax.If); ok && n.Comptime {
			is = is || slices.ContainsFunc(n.Branches, func(b *syntax.IfBranch) bool {
				return b.Cond != nil && b.Body != nil && b.Body.Pos() <= x.Pos() && x.End() <= b.Body.End() && asksList(b.Cond, p.Name)
			})
		}
		return !is
	})
	return is
}

// asksList reports whether a condition is only true if a type parameter is a list or a map.
func asksList(cond syntax.Expr, param string) bool {
	switch c := cond.(type) {
	case *syntax.Paren:
		return asksList(c.X, param)
	case *syntax.Binary:
		switch c.Op {
		case syntax.OrOr:
			return asksList(c.X, param) && asksList(c.Y, param)
		case syntax.AndAnd:
			return asksList(c.X, param) || asksList(c.Y, param)
		case syntax.KwIs:
			x := c.X
			if s, ok := x.(*syntax.Selector); ok && s.Sel.Name == "unaliased_typ" {
				x = s.X
			}
			id, named := x.(*syntax.Ident)
			kind, ok := c.Y.(*syntax.ComptimeType)
			return ok && named && id.Name == param && slices.Contains([]string{"array", "array_dynamic", "array_fixed", "map"}, kind.Name.Name)
		}
	}
	return false
}

// Reference is a place that names something.
type Reference struct {
	Location
	Def    bool
	shared bool // the name means several members there, as SharedAt tells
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
		files = append(files, candidates(ctx, s, roots, path, o, spelled(o)...)...)
	}
	slices.Sort(files)
	files = slices.Compact(files)
	if len(files) > Many {
		s = s.Aside()
		if objs = open(s, path).named(off); len(objs) == 0 {
			return nil
		}
	}
	refs, _ := uses(ctx, s, files, withTwins(s, objs...), false)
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
	objs := v.named(off)
	if len(objs) == 0 {
		return nil
	}
	if again(s, v.in.Unit, objs[0].Name) {
		objs = withTwins(s, objs...)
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
	find := func(n *cache.Names) {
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
			refs = append(refs, Reference{Location{v.file, at}, x.Def && !x.Obj.Magic, false})
		}
	}
	names := spelled(objs...)
	for _, name := range names {
		s.Uses(path, name, find)
	}
	refs = tidy(refs, names)
	for _, o := range objs {
		// The branch of a $if that is not for this platform is not analyzed.
		if l, ok := locate(s, o); ok && l.File == v.file && !slices.ContainsFunc(refs, func(r Reference) bool { return r.Location == l }) {
			refs = append(refs, Reference{l, true, false})
		}
	}
	return refs
}
