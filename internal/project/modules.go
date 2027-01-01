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

// Name returns what the module is called in the code that imports it.
func (m Module) Name() string { return m.Path[strings.LastIndexByte(m.Path, '.')+1:] }

// Modules lists the modules that a file in importerDir can import, those of its
// own project first. It walks the disk, so its result is worth keeping.
func (r *Resolver) Modules(importerDir string) []Module {
	var out []Module
	seen := map[string]bool{}
	importable := map[string]bool{} // by directory: the code of V has two names for its modules
	// spread tells that the v.mod that rules a directory has subdirs, which takes long to
	// follow and is rare. installed is how many levels of a folder of installed modules
	// may hold links.
	var walk func(dir, path string, spread bool, installed int)
	walk = func(dir, path string, spread bool, installed int) {
		if path != "" {
			own := slices.Contains(r.FS.List(dir), "v.mod")
			if own {
				spread = r.spreads(dir)
			}
			if spread {
				if home, _ := Spread(r.FS, dir); home != dir { // a part of the module above
					return
				}
			}
			if own {
				m, _ := readManifest(r.FS, dir)
				dir = m.sourceRoot(r.FS, dir)
				spread = r.spreads(dir)
			}
			if !seen[path] {
				ok, known := importable[dir]
				if !known {
					ok = r.importable(dir, path, spread)
					importable[dir] = ok
				}
				if ok {
					seen[path] = true
					out = append(out, Module{path, dir})
				}
			}
			path += "."
		}
		enter := func(name, dir string, spread bool, installed int) {
			if !SkipDir(name) && name != "tests" && name != "testdata" && name != "examples" && moduleName(name) {
				walk(dir, path+name, spread, installed)
			}
		}
		for _, name := range r.FS.Dirs(dir) {
			enter(name, filepath.Join(dir, name), spread, installed-1)
		}
		if installed > 0 {
			for _, name := range links(dir) {
				to := Real(filepath.Join(dir, name))
				enter(name, to, r.spreads(to), 0)
			}
		}
	}
	from := func(dir string, installed int) { walk(dir, "", r.spreads(dir), installed) }
	if root := Root(r.FS, importerDir); root != "" {
		from(root, 0)
	}
	if r.VRoot != "" {
		from(filepath.Join(r.VRoot, "vlib"), 0)
	}
	for _, dir := range r.VModules {
		from(Real(dir), 2) // module and author.module
	}
	return out
}

// Folders lists the folders with V files that can come after parent in an import of a file
// in importerDir: "" or a path up to a dot. They are where Resolve looks. Modules leaves
// some out, like those of tests, and those that only the files next to them can name.
func (r *Resolver) Folders(importerDir, parent string) (out []Module) {
	root := Root(r.FS, importerDir)
	var bases []string
	for dir := importerDir; ; dir = filepath.Dir(dir) {
		bases = append(bases, dir)
		if parent == "" && (root == "" || dir == root) || filepath.Dir(dir) == dir || slices.Contains(r.FS.List(dir), ".v.mod.stop") {
			break
		}
	}
	if root != "" {
		for _, sub := range []string{"modules", "src", "src/modules"} {
			bases = append(bases, filepath.Join(root, filepath.FromSlash(sub)))
		}
		if name := filepath.Base(root); parent == "" && moduleName(name) {
			out = append(out, Module{name, root})
		}
	}
	if parent != "" {
		if r.VRoot != "" {
			bases = append(bases, filepath.Join(r.VRoot, "vlib"))
		}
		bases = append(bases, r.VModules...)
	}
	sources := func(dir string) bool {
		return slices.ContainsFunc(r.FS.List(dir), func(name string) bool { return strings.HasSuffix(name, ".v") && !IsTest(name) && r.Target.speaks(name) })
	}
	for _, base := range bases {
		base = filepath.Join(base, strings.ReplaceAll(parent, ".", string(filepath.Separator)))
		for _, name := range r.FS.Dirs(base) {
			dir := filepath.Join(base, name)
			if moduleName(name) && name != "node_modules" && !r.moduleIn(dir).Gone && (sources(dir) ||
				slices.ContainsFunc(r.FS.Dirs(dir), func(sub string) bool { return moduleName(sub) && sources(filepath.Join(dir, sub)) })) {
				out = append(out, Module{parent + name, dir})
			}
		}
	}
	return out
}

// spreads reports whether the v.mod that rules a directory has subdirs.
func (r *Resolver) spreads(dir string) bool {
	root := Root(r.FS, dir)
	if root == "" {
		return false
	}
	m, _ := readManifest(r.FS, root)
	return len(m.Subdirs) > 0
}

// importable reports whether a directory holds the module of that path, and not only programs
// or a part of another module, like those that builtin has for each platform.
func (r *Resolver) importable(dir, path string, spread bool) bool {
	if spread || filepath.Base(dir) == "main" {
		return r.hasSources(dir) && !r.onlyPrograms(dir)
	}
	return r.moduleIn(dir) == Head{Module: Module{Path: path}.Name()}
}

// Hidden reports whether V finds only programs, or a part of another module, where m would be
// next to a file in importerDir, and does not look further.
func (r *Resolver) Hidden(importerDir string, m Module) bool {
	first, _, _ := strings.Cut(m.Path, ".")
	if !slices.Contains(r.FS.Dirs(importerDir), first) {
		return false
	}
	near := filepath.Join(importerDir, strings.ReplaceAll(m.Path, ".", string(filepath.Separator)))
	return near != m.Dir && r.Target.Builds(r.FS.List(near)) && r.moduleIn(near).Module != m.Name()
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
	return strings.HasPrefix(name, ".") && len(name) > 1 || name == "node_modules"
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
