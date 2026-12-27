package project

import (
	"io/fs"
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
	add := func(base string) {
		if base == "" {
			return
		}
		filepath.WalkDir(base, func(p string, d fs.DirEntry, err error) error {
			if err != nil {
				return nil
			}
			if !d.IsDir() {
				return nil
			}
			if name := d.Name(); p != base && (SkipDir(name) || name == "tests" || name == "examples" || !moduleName(name)) {
				return filepath.SkipDir
			}
			rel, err := filepath.Rel(base, p)
			if err != nil || rel == "." || len(r.Target.Sources(r.FS.List(p))) == 0 || r.onlyPrograms(p) {
				return nil
			}
			path := strings.ReplaceAll(rel, string(filepath.Separator), ".")
			if !seen[path] {
				seen[path] = true
				out = append(out, Module{path, p})
			}
			return nil
		})
	}
	add(Root(r.FS, importerDir))
	if r.VRoot != "" {
		add(filepath.Join(r.VRoot, "vlib"))
	}
	for _, dir := range r.VModules {
		add(dir)
	}
	return out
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
