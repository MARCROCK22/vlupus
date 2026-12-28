package ide

import (
	"path/filepath"
	"slices"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Prepare makes what the first completions in a file are likely to offer, and gives each
// item to f: the names known everywhere in it, the members of the types that it declares
// methods of, and the modules that it can import. To make them takes longer than to answer.
func Prepare(s *cache.Snapshot, path string, f func(*Item)) {
	v, _ := look(s, path, 0)
	if v == nil {
		return
	}
	in, m := v.in, maker{v.in.World, v.in.Pkg.Key}
	fill := func(sh *shelf, keep func(*sema.Object) bool) {
		for i, o := range sh.objs {
			if keep == nil || keep(o) {
				f(sh.item(i))
			}
		}
	}
	fill(m.names(in.Pkg), nil)
	fill(m.names(in.World.Builtin), public)
	fill(basicTypes, nil)
	fill(bodyWords, nil)
	var done []*membership
	for _, d := range in.Unit.File.Decls {
		fn, ok := d.(*syntax.FnDecl)
		if !ok || fn.Receiver == nil || fn.Receiver.Name == nil {
			continue
		}
		u := in.UseAt(fn.Receiver.Name.Pos())
		if u == nil || u.Obj == nil || u.Obj.Type == nil {
			continue
		}
		if ms := m.members(in.Pkg, in.Unit, u.Obj.Type, false); !slices.Contains(done, ms) {
			done = append(done, ms)
			fill(ms.declared, nil)
			fill(ms.provided, nil)
		}
	}
	s.Modules(filepath.Dir(path))
}
