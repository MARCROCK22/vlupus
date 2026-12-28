package ide

import (
	"path/filepath"
	"slices"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

// everywhere reports whether every file can use what o declares without importing
// anything.
func everywhere(s *cache.Snapshot, o *sema.Object) bool {
	b := s.World(s.Config.Target).Builtin
	return o.Pkg == nil || b != nil && o.Pkg.Dir == b.Dir && !cache.IsSource(o.Pkg.Key) // not a test next to it
}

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
	if cache.IsSource(o.Pkg.Key) { // a program or a test, that nothing imports
		return slices.DeleteFunc(files, func(f string) bool { return f != o.Pkg.Key })
	}
	return s.Users(files, o.Pkg.Dir)
}

// related lists the files under roots of the programs that the module of o takes part
// in.
func related(s *cache.Snapshot, roots []string, o *sema.Object) []string {
	files := s.Sources(roots)
	if everywhere(s, o) {
		return files
	}
	keep, dirs := map[string]bool{}, map[string]bool{}
	for _, p := range always(s) {
		if p.Dir == o.Pkg.Dir && !cache.IsSource(o.Pkg.Key) {
			return files
		}
		for _, u := range p.Units {
			dirs[filepath.Dir(u.Path)] = true
		}
	}
	var own []string
	if cache.IsSource(o.Pkg.Key) {
		own = s.Parts(files, o.Pkg.Key)
	} else {
		own = s.Programs(files, o.Pkg.Dir)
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
