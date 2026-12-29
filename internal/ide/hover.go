package ide

import (
	"cmp"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Info is what a hover shows.
type Info struct {
	Span syntax.Span
	Code string // V code
	Doc  string // Markdown
}

// Hover describes the name at off, nil if there is nothing certain to say.
func Hover(s *cache.Snapshot, path string, off int) *Info {
	v, at := lookAsBuilt(s, path, off)
	if v == nil {
		return nil
	}
	out := v.hover(at)
	if out != nil {
		out.Span = v.here(out.Span)
	}
	return out
}

// foreign returns the view of the platform that has the code at off, if it is not that of v.
func (v *view) foreign(off int) *view {
	if t, ok := v.in.Foreign(off); ok {
		if in := v.s.CheckFor(v.file.Path, t); in != nil {
			s := v.s.Exact()
			return &view{s, s.File(v.file.Path), in}
		}
	}
	return nil
}

func (v *view) hover(off int) *Info {
	u := v.in.UseAt(off)
	if u != nil && u.Obj != nil {
		return v.info(u)
	}
	// Members that the compiler provides have no declaration.
	nodes := v.in.Unit.File.PathTo(off)
	if name, at := basic(nodes, off); name != "" {
		return &Info{Span: at, Code: "type " + name}
	}
	for i := len(nodes) - 1; i > 0; i-- {
		id, ok := nodes[i].(*syntax.Ident)
		if !ok {
			continue
		}
		if atName(id) {
			if t := v.in.TypeOf(id); t != nil {
				return &Info{Span: id.Span, Code: id.Name + " " + v.fmt(t)}
			}
			return nil
		}
		switch p := nodes[i-1].(type) {
		case *syntax.Selector:
			if p.Sel != id {
				return nil
			}
			t := cmp.Or(v.in.WrittenType(p), v.in.TypeOf(p))
			if call, ok := nodes[max(i-2, 0)].(*syntax.Call); t == nil && (!ok || call.Fn != p) {
				t = v.in.Macro(p)
			}
			if t == nil && u != nil { // of several types, where what they are given is not known
				t = u.Type
			}
			if t != nil {
				if f, isFn := t.(*sema.Fn); isFn && f != nil {
					return &Info{Span: id.Span, Code: "fn " + id.Name + strings.TrimPrefix(v.fmt(f), "fn ")}
				}
				if _, isType := sema.AsType(t); !isType {
					return &Info{Span: id.Span, Code: id.Name + " " + v.fmt(sema.Settled(t))}
				}
			}
		}
		return nil
	}
	return nil
}

// atName reports whether id is one of the names that the compiler gives a value, such as @FILE.
func atName(id *syntax.Ident) bool {
	return strings.HasPrefix(id.Name, "@") && sema.Plain(id.Name) == id.Name
}

// basic returns the type of the language that is written at off, and where. nodes are those
// that contain it.
func basic(nodes []syntax.Node, off int) (name string, at syntax.Span) {
	for i := len(nodes) - 1; i > 0; i-- {
		switch n := nodes[i].(type) {
		case *syntax.Ident:
			if s, ok := nodes[i-1].(*syntax.Selector); ok && s.Sel == n {
				return "", at
			}
			if a, ok := nodes[i-1].(*syntax.Arg); ok && a.Name == n {
				return "", at
			}
			if slices.Contains(sema.BasicNames(), n.Name) {
				return n.Name, n.Span
			}
			return "", at
		case *syntax.MapType:
			if at := (syntax.Span{P: n.P, E: n.P + int32(len("map"))}); at.Contains(off) {
				return "map", at
			}
			return "", at
		}
	}
	return "", at
}

func (v *view) info(u *sema.Use) *Info {
	u = v.in.Written(u)
	o := u.Obj
	t := u.Type
	if o.Kind == sema.VarObj && u.Def {
		t = v.in.World.Shown(v.in.Pkg, u)
	}
	out := &Info{Span: u.Span, Code: v.describe(o, t), Doc: docOf(o)}
	if o.Kind == sema.ModuleObj {
		out.Doc = moduleDoc(v.in.World.Package(o.Import))
	} else if o.Pkg != nil && o.Pkg.Name != "main" && o.Pkg.Name != "" && o.Kind != sema.FieldObj && o.Kind != sema.EnumValueObj {
		out.Code = "module " + o.Pkg.Name + "\n\n" + out.Code
	}
	return out
}

// Definition returns where the name at off is declared.
func Definition(s *cache.Snapshot, path string, off int) (all []Location) {
	v, at := look(s, path, off)
	if v == nil {
		return nil
	}
	u := v.in.UseAt(at)
	if u == nil || u.Obj == nil { // only the platform that has the code may declare it
		if there := v.foreign(at); there != nil {
			v, s, at = there, there.s, off
			u = v.in.UseAt(at)
		}
	}
	off = at
	if u == nil || u.Obj == nil {
		if name, _ := basic(v.in.Unit.File.PathTo(off), off); name != "" { // string and map are structs of V
			if l, ok := locate(s, v.in.World.Builtin.Lookup(name)); ok {
				return []Location{l}
			}
		}
		for _, o := range v.in.SharedAt(off) {
			if l, ok := locate(s, o); ok && !slices.Contains(all, l) {
				all = append(all, l)
			}
		}
		return all
	}
	if u.Obj.Kind == sema.ModuleObj {
		if l, ok := v.moduleFile(u.Obj.Import); ok {
			return []Location{l}
		}
	}
	if o := u.Obj; o.Magic && o.Node != nil { // `it` or `err`: what brings it
		at := int32(o.Node.Pos())
		return []Location{{v.file, v.here(syntax.Span{P: at, E: at + 1})}}
	}
	if u.Obj.Kind.IsType() {
		if l, ok := locate(s, v.embed(off, u.Obj)); ok {
			return []Location{l}
		}
	}
	if l, ok := locate(s, u.Obj); ok {
		return []Location{l}
	}
	return nil
}

// embed returns the line that embeds the struct o where its name at off is a field of
// something, and not the type.
func (v *view) embed(off int, o *sema.Object) *sema.Object {
	nodes := v.in.Unit.File.PathTo(off)
	for i := len(nodes) - 1; i > 1; i-- {
		id, ok := nodes[i].(*syntax.Ident)
		if !ok {
			continue
		}
		var of syntax.Node
		switch p := nodes[i-1].(type) {
		case *syntax.Selector:
			if p.Sel == id {
				of = p.X
			}
		case *syntax.Arg:
			if p.Name == id {
				of = nodes[i-2]
			}
		}
		if x, ok := of.(syntax.Expr); ok {
			return v.in.World.Embed(v.in.Pkg, v.in.TypeOf(x), o)
		}
		break
	}
	return nil
}

// moduleFile picks the file that opens for a module: the one named after it, or
// the first.
func (v *view) moduleFile(key string) (Location, bool) {
	p := v.in.World.Package(key)
	if p == nil || len(p.Units) == 0 {
		return Location{}, false
	}
	u := p.Units[0]
	for _, x := range p.Units {
		if strings.HasSuffix(x.Path, "\\"+p.Name+".v") || strings.HasSuffix(x.Path, "/"+p.Name+".v") {
			u = x
		}
	}
	at := syntax.Span{}
	if m := u.File.Module; m != nil && m.Name != nil {
		at = m.Name.Span
	}
	f, at, ok := v.s.Here(u, at)
	return Location{f, at}, ok
}

// TypeDefinition returns where the type of the name at off is declared. It can be one of
// several where a branch of a match has them.
func TypeDefinition(s *cache.Snapshot, path string, off int) (all []Location) {
	v, off := lookAsBuilt(s, path, off)
	if v == nil {
		return nil
	}
	lead := func(o *sema.Object) {
		if l, ok := locate(v.s, o); ok && !slices.Contains(all, l) {
			all = append(all, l)
		}
	}
	of := func(t sema.Type) { // for a function, what it returns in the end
		for f, ok := sema.Core(t).(*sema.Fn); ok && f != nil; f, ok = sema.Core(t).(*sema.Fn) {
			t = f.Ret
		}
		lead(v.in.World.DeclOf(v.in.Pkg, t))
	}
	if u := v.in.UseAt(off); u != nil && u.Obj != nil {
		u = v.in.Written(u)
		switch {
		case u.Obj.Kind.IsType():
			lead(u.Obj)
		case u.Obj.Kind == sema.VariantObj:
			lead(u.Obj.Owner)
		case u.Type != nil:
			of(u.Type)
		default:
			of(v.in.World.TypeOf(u.Obj))
		}
		return all
	}
	if name, _ := basic(v.in.Unit.File.PathTo(off), off); name != "" { // string and map
		lead(v.in.World.Builtin.Lookup(name))
		return all
	}
	for _, o := range v.in.SharedAt(off) {
		of(v.in.World.TypeOf(o))
	}
	if all == nil {
		of(v.provided(off))
	}
	return all
}

// provided returns the type of the name at off, if it is one of those that the compiler
// provides, such as @FILE and some members: they have no declaration.
func (v *view) provided(off int) sema.Type {
	nodes := v.in.Unit.File.PathTo(off)
	for i := len(nodes) - 1; i > 0; i-- {
		if id, ok := nodes[i].(*syntax.Ident); ok {
			if atName(id) {
				return v.in.TypeOf(id)
			}
			if x, ok := nodes[i-1].(*syntax.Selector); ok && x.Sel == id {
				return cmp.Or(v.in.WrittenType(x), v.in.TypeOf(x))
			}
			break
		}
	}
	return nil
}
