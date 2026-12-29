package ide

import (
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

// everywhere reports whether every file can use what o declares without importing
// anything: it is of builtin, or of the one that JavaScript has in its place.
func everywhere(s *cache.Snapshot, o *sema.Object) bool {
	if o.Pkg == nil {
		return true
	}
	dir, ok := strings.CutPrefix(o.Pkg.Dir, s.Config.VRoot)
	return ok && s.Config.VRoot != "" && (dir == builtin || dir == builtinJS)
}

var builtin, builtinJS = filepath.FromSlash("/vlib/builtin"), filepath.FromSlash("/vlib/builtin/js")

// seeing keeps the files that can come across what o declares. The others are of
// programs without its module.
func seeing(s *cache.Snapshot, files []string, o *sema.Object) []string {
	if everywhere(s, o) {
		return files
	}
	if key := o.Pkg.Key; cache.IsSource(key) { // a program or a test, or a module of one file, for those beside it
		return slices.DeleteFunc(files, func(f string) bool {
			return f != key && (filepath.Dir(f) != o.Pkg.Dir || !slices.ContainsFunc(s.Imports(f), func(im string) bool { return s.Import(f, im) == key }))
		})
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
	if cache.IsSource(o.Pkg.Key) {
		files = s.Parts(files, o.Pkg.Key)
	} else {
		files = s.Programs(files, o.Pkg.Dir)
	}
	if o.Unit != nil && !slices.Contains(files, o.Unit.Path) {
		files = append(files, o.Unit.Path)
	}
	return files
}

// mentions reports whether a name appears in a text as a whole word.
func mentions(src, name string) bool { return cache.Mentions(src, name) }
