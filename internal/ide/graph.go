package ide

import (
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

// everywhere reports whether every file can use what o declares without importing
// anything: it is of builtin, or of the one that JavaScript has in its place.
func everywhere(s *cache.Snapshot, o *sema.Object) bool {
	if o.Pkg == nil {
		return true
	}
	dir, ok := strings.CutPrefix(o.Pkg.Dir, s.Config.VRoot)
	return ok && s.Config.VRoot != "" && (dir == builtin || dir == builtinJS) && !project.IsTest(filepath.Base(o.Pkg.Key))
}

var builtin, builtinJS = filepath.FromSlash("/vlib/builtin"), filepath.FromSlash("/vlib/builtin/js")

// always lists the modules that every program has: builtin and all that it uses.
func always(s *cache.Snapshot) (pkgs []*sema.Package) {
	w := s.World(s.Config.Target)
	for todo := []*sema.Package{w.Builtin}; len(todo) > 0; {
		p := todo[0]
		todo = todo[1:]
		if p == nil || slices.Contains(pkgs, p) {
			continue
		}
		pkgs = append(pkgs, p)
		for _, u := range p.Units {
			for _, im := range u.Imports {
				todo = append(todo, w.Package(w.Resolve(u, im.Path)))
			}
		}
	}
	return pkgs
}

// seeing keeps the files that can come across what o declares. The others are of
// programs without its module.
func seeing(s *cache.Snapshot, files []string, o *sema.Object) []string {
	if everywhere(s, o) {
		return files
	}
	dir := importable(s, o)
	if dir == "" {
		return slices.DeleteFunc(files, func(f string) bool { return f != o.Pkg.Key })
	}
	return s.Users(files, dir)
}

// importable returns the directory of the module that has o, "" for a program or a test,
// that nothing imports.
func importable(s *cache.Snapshot, o *sema.Object) string {
	key := o.Pkg.Key
	if !cache.IsSource(key) {
		return o.Pkg.Dir
	}
	if o.Unit == nil || o.Unit.Module == "" || o.Unit.Module == "main" && (o.Unit.Program || filepath.Ext(key) != ".v") || project.IsTest(filepath.Base(key)) {
		return ""
	}
	home, _ := s.Spread(filepath.Dir(key)) // it is a file beside those that use it
	return home
}

// related lists the files under roots of the programs that the module of o takes part
// in.
func related(s *cache.Snapshot, roots []string, o *sema.Object) []string {
	files := s.Sources(roots)
	if everywhere(s, o) {
		return files
	}
	keep, dirs, home := map[string]bool{}, map[string]bool{}, importable(s, o)
	for _, p := range always(s) {
		if p.Dir == home {
			return files
		}
		for _, u := range p.Units {
			dirs[filepath.Dir(u.Path)] = true
		}
	}
	var own []string
	if home != "" {
		own = s.Programs(files, home)
	} else {
		own = s.Parts(files, o.Pkg.Key)
	}
	for _, f := range own {
		keep[f] = true
	}
	files = slices.DeleteFunc(files, func(f string) bool {
		return !keep[f] && (!dirs[filepath.Dir(f)] || project.IsTest(filepath.Base(f)))
	})
	if o.Unit != nil && !slices.Contains(files, o.Unit.Path) {
		files = append(files, o.Unit.Path)
	}
	return files
}

// mentions reports whether a name appears in a text as a whole word.
func mentions(src, name string) bool { return cache.Mentions(src, name) }
