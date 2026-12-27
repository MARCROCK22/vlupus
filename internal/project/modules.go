package project

import (
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

// Module is a module that can be imported.
type Module struct {
	Path string // as written after import
	Dir  string
}

// Modules lists the modules that a file in importerDir can import, those of its
// own project first. It walks the disk, so its result is worth keeping.
func (r *Resolver) Modules(importerDir string) []Module {
	var out []Module
	seen := map[string]bool{}
	// installed is how many levels of a folder of installed modules may hold links.
	var walk func(dir, path string, installed int)
	walk = func(dir, path string, installed int) {
		if path != "" {
			if home, _ := Spread(r.FS, dir); home != dir { // a part of the module above
				return
			}
			if slices.Contains(r.FS.List(dir), "v.mod") {
				m, _ := readManifest(r.FS, dir)
				dir = m.sourceRoot(r.FS, dir)
			}
			if !seen[path] && r.hasSources(dir) && !r.onlyPrograms(dir) {
				seen[path] = true
				out = append(out, Module{path, dir})
			}
			path += "."
		}
		enter := func(name, dir string, installed int) {
			if !SkipDir(name) && name != "tests" && name != "examples" && moduleName(name) {
				walk(dir, path+name, installed)
			}
		}
		for _, name := range r.FS.Dirs(dir) {
			enter(name, filepath.Join(dir, name), installed-1)
		}
		if installed > 0 {
			for _, name := range links(dir) {
				enter(name, Real(filepath.Join(dir, name)), 0)
			}
		}
	}
	if root := Root(r.FS, importerDir); root != "" {
		walk(root, "", 0)
	}
	if r.VRoot != "" {
		walk(filepath.Join(r.VRoot, "vlib"), "", 0)
	}
	for _, dir := range r.VModules {
		walk(Real(dir), "", 2) // module and author.module
	}
	return out
}

// links returns the names of the links to directories in a directory. `v link` makes
// one for a module that is being worked on.
func links(dir string) (names []string) {
	entries, _ := os.ReadDir(dir)
	for _, e := range entries {
		if e.Type()&(fs.ModeSymlink|fs.ModeIrregular) != 0 {
			if st, err := os.Stat(filepath.Join(dir, e.Name())); err == nil && st.IsDir() {
				names = append(names, e.Name())
			}
		}
	}
	return names
}

func moduleName(s string) bool {
	for i := range len(s) {
		c := s[i]
		if !(c == '_' || c >= 'a' && c <= 'z' || c >= '0' && c <= '9' && i > 0) {
			return false
		}
	}
	return s != ""
}

// SkipDir reports whether a directory never holds source code of the project.
func SkipDir(name string) bool {
	return strings.HasPrefix(name, ".") && len(name) > 1 || name == "node_modules" || name == "testdata"
}

// Sources lists the V files below the given directories.
func Sources(roots []string) []string {
	var out []string
	for _, root := range roots {
		filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
			if err != nil {
				return nil
			}
			if d.IsDir() {
				if p != root && SkipDir(d.Name()) {
					return filepath.SkipDir
				}
				return nil
			}
			if ext := filepath.Ext(p); ext == ".v" || ext == ".vsh" {
				out = append(out, p)
			}
			return nil
		})
	}
	slices.Sort(out)
	return slices.Compact(out)
}
