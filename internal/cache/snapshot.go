// Package cache holds immutable snapshots of the source code.
//
// A Snapshot never changes. An edit makes a new one that shares with the old
// everything the edit does not touch, so a request keeps a consistent view for as
// long as it runs, and nothing it learned has to be recomputed for the next one.
package cache

import (
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"slices"
	"strings"
	"sync"
	"sync/atomic"

	"vpls/internal/project"
	"vpls/internal/sema"
	"vpls/internal/syntax"
	"vpls/internal/text"
)

// File is one version of the contents of a file.
type File struct {
	Path    string
	Src     string
	Version int32
	Open    bool // the editor owns it

	parse   sync.Once
	unit    atomic.Pointer[sema.Unit]
	index   sync.Once
	lines   *text.Lines
	outline sync.Once
	decls   any
}

// Unit returns the parsed file.
func (f *File) Unit() *sema.Unit {
	f.parse.Do(func() { f.unit.Store(sema.NewUnit(f.Path, syntax.Parse(f.Src))) })
	return f.unit.Load()
}

// Outline returns what make extracts from the parsed file. Only the result is
// kept: the trees of all the files of a big project take a lot of memory.
func (f *File) Outline(make func(*sema.Unit) any) any {
	f.outline.Do(func() {
		u := f.unit.Load()
		if u == nil {
			u = sema.NewUnit(f.Path, syntax.Parse(f.Src))
		}
		f.decls = make(u)
	})
	return f.decls
}

// Lines returns the line index of the file.
func (f *File) Lines() *text.Lines {
	f.index.Do(func() { f.lines = text.NewLines(f.Src) })
	return f.lines
}

type pkgKey struct {
	key    string
	target project.Target
}

type importKey struct {
	dir, path string
	target    project.Target
}

// listing remembers what is on the disk. Snapshots share it until files appear or
// disappear.
type listing struct {
	mu      sync.Mutex
	modules map[string][]project.Module // by project root
	sources map[string][]string         // by the directories asked for
}

func newListing() *listing {
	return &listing{modules: map[string][]project.Module{}, sources: map[string][]string{}}
}

type lazy[T any] struct {
	once sync.Once
	v    T
	done atomic.Bool
}

// get returns the value, which make computes the first time.
func (l *lazy[T]) get(make func() T) T {
	l.once.Do(func() {
		l.v = make()
		l.done.Store(true)
	})
	return l.v
}

// Snapshot is the state of all files at one moment. It is safe for concurrent
// use; what it caches is derived from that state.
type Snapshot struct {
	ID     uint64
	Config project.Config

	disk    *listing
	mu      sync.Mutex
	files   map[string]*File // nil for a file that does not exist
	dirs    map[string][]string
	pkgs    map[pkgKey]*lazy[*sema.Package]
	imports map[importKey]string
	// spellings has directories by any of their capitalizations.
	spellings *sync.Map
	worlds    map[project.Target]*lazy[*sema.World]
	infos     map[string]*lazy[*sema.Info]
}

// New returns a snapshot with no open files.
func New(cfg project.Config) *Snapshot {
	return &Snapshot{
		disk: newListing(), Config: cfg, files: map[string]*File{}, dirs: map[string][]string{}, pkgs: map[pkgKey]*lazy[*sema.Package]{},
		imports: map[importKey]string{}, spellings: &sync.Map{}, worlds: map[project.Target]*lazy[*sema.World]{}, infos: map[string]*lazy[*sema.Info]{},
	}
}

func (s *Snapshot) clone() *Snapshot {
	s.mu.Lock()
	defer s.mu.Unlock()
	pkgs := make(map[pkgKey]*lazy[*sema.Package], len(s.pkgs))
	for k, p := range s.pkgs {
		// One that is still being built may read files that this snapshot does not
		// have yet, and the new one would then hold them twice.
		if p.done.Load() {
			pkgs[k] = p
		}
	}
	return &Snapshot{
		ID: s.ID + 1, disk: s.disk, Config: s.Config, files: maps.Clone(s.files), dirs: maps.Clone(s.dirs), pkgs: pkgs,
		imports: maps.Clone(s.imports), spellings: s.spellings, worlds: map[project.Target]*lazy[*sema.World]{}, infos: map[string]*lazy[*sema.Info]{},
	}
}

// forget drops the packages a file takes part in: that of its directory, and the
// tests and programs in it, which may be layered on the former.
func (s *Snapshot) forget(path string) {
	dir := filepath.Dir(path)
	for k := range s.pkgs {
		if key := strings.TrimSuffix(k.key, hiddenSuffix); key == dir || IsSource(key) && filepath.Dir(key) == dir {
			delete(s.pkgs, k)
		}
	}
}

// WithOpen returns the snapshot after the editor opened or changed a file.
func (s *Snapshot) WithOpen(path, src string, version int32) *Snapshot {
	old := s.File(path)
	n := s.clone()
	f := &File{Path: path, Src: src, Version: version, Open: true}
	if old != nil && old.Src == src { // same text, same tree
		f.unit.Store(old.Unit())
		f.lines = old.Lines()
		f.parse.Do(func() {})
		f.index.Do(func() {})
	} else {
		n.forget(path)
	}
	n.files[path] = f
	dir, name := filepath.Split(path)
	dir = filepath.Clean(dir)
	if names := s.List(dir); !slices.Contains(names, name) { // not on disk yet
		n.dirs[dir] = append(slices.Clone(names), name)
		slices.Sort(n.dirs[dir])
		n.forget(path)
		n.imports = map[importKey]string{}
		n.disk = newListing()
	}
	return n
}

// WithClosed returns the snapshot after the editor closed a file, which then has
// the contents on disk again.
func (s *Snapshot) WithClosed(path string) *Snapshot {
	n := s.clone()
	delete(n.files, path)
	delete(n.dirs, filepath.Dir(path))
	n.forget(path)
	if !exists(path) { // it was never saved
		n.imports, n.spellings = map[importKey]string{}, &sync.Map{}
		n.disk = newListing()
	}
	return n
}

// WithEdits returns the snapshot as it would be with other contents in some files.
func (s *Snapshot) WithEdits(contents map[string]string) *Snapshot {
	n := s.clone()
	for path, src := range contents {
		f := &File{Path: path, Src: src}
		if old := s.File(path); old != nil {
			f.Version, f.Open = old.Version, old.Open
		}
		n.files[path] = f
		n.forget(path)
	}
	return n
}

// WithDiskChanges returns the snapshot after files or directories changed outside
// the editor.
func (s *Snapshot) WithDiskChanges(paths []string) *Snapshot {
	n := s.clone()
	for _, p := range paths {
		if _, known := n.files[p]; !known && !IsSource(p) { // a directory
			n.forgetTree(p)
		}
		if f, known := n.files[p]; f == nil || !f.Open {
			delete(n.files, p)
			if !known || f == nil || !exists(p) {
				n.disk = newListing()
			}
		}
		delete(n.dirs, filepath.Dir(p))
		delete(n.dirs, p) // p may be a directory
		n.forget(p)
	}
	n.imports, n.spellings = map[importKey]string{}, &sync.Map{}
	for path, f := range n.files { // keep unsaved files listed
		if f != nil && f.Open {
			dir, name := filepath.Split(path)
			dir = filepath.Clean(dir)
			if names := n.List(dir); !slices.Contains(names, name) {
				n.dirs[dir] = append(slices.Clone(names), name)
				slices.Sort(n.dirs[dir])
			}
		}
	}
	return n
}

// forgetTree drops all that is known about what lies below a directory. The editor
// still owns the files it has open.
func (s *Snapshot) forgetTree(dir string) {
	for p, f := range s.files {
		if project.Within(p, dir) && (f == nil || !f.Open) {
			delete(s.files, p)
		}
	}
	for d := range s.dirs {
		if project.Within(d, dir) {
			delete(s.dirs, d)
		}
	}
	for k := range s.pkgs {
		if project.Within(k.key, dir) {
			delete(s.pkgs, k)
		}
	}
	s.disk = newListing()
}

func exists(path string) bool {
	_, err := os.Stat(path)
	return err == nil
}

// Modules lists the modules a file in dir can import.
func (s *Snapshot) Modules(dir string) []project.Module {
	root := project.Root(s, dir)
	s.disk.mu.Lock()
	defer s.disk.mu.Unlock()
	if m, ok := s.disk.modules[root]; ok {
		return m
	}
	m := (&project.Resolver{Config: s.Config, FS: s}).Modules(dir)
	s.disk.modules[root] = m
	return m
}

// Sources lists the V files below the given directories, unsaved ones included.
func (s *Snapshot) Sources(roots []string) []string {
	key := strings.Join(roots, "\x00")
	s.disk.mu.Lock()
	files, ok := s.disk.sources[key]
	if !ok {
		files = project.Sources(roots)
		s.disk.sources[key] = files
	}
	s.disk.mu.Unlock()
	files = slices.Clone(files)
	for _, f := range s.OpenFiles() {
		if _, found := slices.BinarySearch(files, f.Path); !found && slices.ContainsFunc(roots, func(r string) bool { return project.Within(f.Path, r) }) {
			files = append(files, f.Path)
			slices.Sort(files)
		}
	}
	return files
}

// Moved returns the directories that are not as they were read, among those that
// editors do not report on: folders that are gone, and those of modules that were
// missing and have been installed since.
func (s *Snapshot) Moved(within []string) []string {
	s.mu.Lock()
	var dirs []string
	for d, names := range s.dirs {
		if len(names) > 0 && slices.ContainsFunc(within, func(root string) bool { return project.Within(d, root) }) {
			dirs = append(dirs, d)
		}
	}
	missing := map[importKey]bool{}
	for k, dir := range s.imports {
		if dir == "" {
			missing[k] = true
		}
	}
	s.mu.Unlock()
	out := slices.DeleteFunc(dirs, exists)
	for k := range missing {
		for _, base := range s.Config.VModules {
			name, _, _ := strings.Cut(k.path, ".")
			if dir := filepath.Join(base, name); exists(dir) {
				out = append(out, dir)
			}
		}
	}
	slices.Sort(out)
	return slices.Compact(out)
}

// Stale returns the files read from disk whose contents changed since.
func (s *Snapshot) Stale(within []string) []string {
	s.mu.Lock()
	files := maps.Clone(s.files)
	s.mu.Unlock()
	var out []string
	for path, f := range files {
		if f != nil && f.Open || !slices.ContainsFunc(within, func(dir string) bool { return project.Within(path, dir) }) {
			continue
		}
		b, err := os.ReadFile(path)
		if (err != nil) != (f == nil) || f != nil && string(b) != f.Src {
			out = append(out, path)
		}
	}
	return out
}

// OpenFiles lists the files the editor has open.
func (s *Snapshot) OpenFiles() []*File {
	s.mu.Lock()
	defer s.mu.Unlock()
	var out []*File
	for _, f := range s.files {
		if f != nil && f.Open {
			out = append(out, f)
		}
	}
	slices.SortFunc(out, func(a, b *File) int { return strings.Compare(a.Path, b.Path) })
	return out
}

// Holds reports whether a file is as this snapshot has it in f.
func (s *Snapshot) Holds(f *File) bool {
	s.mu.Lock()
	now := s.files[f.Path]
	s.mu.Unlock()
	return now == f || now != nil && now.Src == f.Src
}

// File returns a file, nil if it does not exist.
func (s *Snapshot) File(path string) *File {
	s.mu.Lock()
	f, ok := s.files[path]
	s.mu.Unlock()
	if ok {
		return f
	}
	if b, err := os.ReadFile(path); err == nil {
		f = &File{Path: path, Src: string(b)}
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if old, ok := s.files[path]; ok {
		return old
	}
	s.files[path] = f
	return f
}

// ReadFile implements project.FS.
func (s *Snapshot) ReadFile(path string) (string, bool) {
	if f := s.File(path); f != nil {
		return f.Src, true
	}
	return "", false
}

// List implements project.FS.
func (s *Snapshot) List(dir string) []string {
	s.mu.Lock()
	names, ok := s.dirs[dir]
	s.mu.Unlock()
	if ok {
		return names
	}
	entries, _ := os.ReadDir(dir)
	for _, e := range entries {
		if !e.IsDir() {
			names = append(names, e.Name())
		}
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if old, ok := s.dirs[dir]; ok {
		return old
	}
	s.dirs[dir] = names
	return names
}

// view is a Snapshot seen from one platform. It implements sema.Loader.
type view struct {
	s      *Snapshot
	target project.Target
}

// Resolve implements sema.Loader.
func (v view) Resolve(u *sema.Unit, path string) string {
	k := importKey{filepath.Dir(u.Path), path, v.target}
	v.s.mu.Lock()
	dir, ok := v.s.imports[k]
	v.s.mu.Unlock()
	if ok {
		return dir
	}
	cfg := v.s.Config
	cfg.Target = v.target
	dir = v.s.spelled((&project.Resolver{Config: cfg, FS: v.s}).Resolve(k.dir, path))
	v.s.mu.Lock()
	v.s.imports[k] = dir
	v.s.mu.Unlock()
	return dir
}

// spelled returns dir with the capitalization of the disk, which an import need not
// have on Windows: with two spellings a module would count as two.
func (s *Snapshot) spelled(dir string) string {
	if dir == "" {
		return ""
	}
	if real, ok := s.spellings.Load(dir); ok {
		return real.(string)
	}
	real := project.OnDisk(dir)
	s.spellings.Store(dir, real)
	return real
}

// Exists implements sema.Loader.
func (v view) Exists(u *sema.Unit, path string) bool {
	cfg := v.s.Config
	cfg.Target = v.target
	return (&project.Resolver{Config: cfg, FS: v.s}).Exists(filepath.Dir(u.Path), path)
}

// hiddenSuffix marks the keys of the packages that Hidden returns.
const hiddenSuffix = "\x00hidden"

// Hidden implements sema.Loader.
func (v view) Hidden(dir string) *sema.Package {
	if dir == "" {
		return nil
	}
	return v.Package(dir + hiddenSuffix)
}

func (v view) hidden(dir string) *sema.Package {
	if IsSource(dir) {
		return sema.NewPackage(dir, filepath.Dir(dir), "", v.units(filepath.Dir(dir), []string{filepath.Base(dir)}), nil, project.Target{})
	}
	names := slices.DeleteFunc(slices.Clone(v.s.List(dir)), func(n string) bool {
		return !strings.HasSuffix(n, ".v") || project.IsTest(n)
	})
	return sema.NewPackage(dir, dir, filepath.Base(dir), v.units(dir, names), nil, project.Target{})
}

// IsSource reports whether a file holds V code, by its name.
func IsSource(path string) bool {
	switch filepath.Ext(path) {
	case ".v", ".vsh", ".vv":
		return true
	}
	return false
}

// Package implements sema.Loader.
func (v view) Package(key string) *sema.Package {
	if key == "" {
		return nil
	}
	k := pkgKey{key, v.target}
	v.s.mu.Lock()
	e := v.s.pkgs[k]
	if e == nil {
		e = &lazy[*sema.Package]{}
		v.s.pkgs[k] = e
	}
	v.s.mu.Unlock()
	return e.get(func() *sema.Package {
		if dir, ok := strings.CutSuffix(key, hiddenSuffix); ok {
			return v.hidden(dir)
		} else if IsSource(key) {
			return v.program(key)
		}
		return v.shared(key)
	})
}

// units parses the given files of a directory in parallel.
func (v view) units(dir string, names []string) []*sema.Unit {
	out := make([]*sema.Unit, len(names))
	Parallel(len(names), func(i int) {
		if f := v.s.File(filepath.Join(dir, names[i])); f != nil {
			out[i] = f.Unit()
		}
	})
	return slices.DeleteFunc(out, func(u *sema.Unit) bool { return u == nil })
}

// Parallel calls f(0..n-1) on all processors. If one of the calls panics so does
// Parallel, where the caller can recover.
func Parallel(n int, f func(int)) {
	workers := min(n, runtime.GOMAXPROCS(0))
	if workers <= 1 {
		for i := range n {
			f(i)
		}
		return
	}
	var wg sync.WaitGroup
	var next atomic.Int64
	var failure atomic.Value
	for range workers {
		wg.Go(func() {
			defer func() {
				if r := recover(); r != nil {
					failure.CompareAndSwap(nil, fmt.Sprintf("%v\n%s", r, debug.Stack()))
				}
			}()
			for i := next.Add(1) - 1; i < int64(n) && failure.Load() == nil; i = next.Add(1) - 1 {
				f(int(i))
			}
		})
	}
	wg.Wait()
	if r := failure.Load(); r != nil {
		panic(r)
	}
}

// shared builds the package that a directory holds.
func (v view) shared(dir string) *sema.Package {
	units := v.units(dir, v.target.Sources(v.s.List(dir)))
	if len(units) == 0 {
		return nil
	}
	name := sema.ModuleOf(dir, units)
	units = slices.DeleteFunc(units, func(u *sema.Unit) bool { return u.Module != name })
	return sema.NewPackage(dir, dir, name, sema.Shared(units), nil, v.target)
}

// program builds the package of a file that stands on its own: a test, a script,
// or one of several programs in a directory.
func (v view) program(path string) *sema.Package {
	f := v.s.File(path)
	if f == nil {
		return nil
	}
	dir := filepath.Dir(path)
	base := v.Package(dir)
	u := f.Unit()
	if base != nil && (base.Name != u.Module || slices.Contains(base.Units, u) || filepath.Ext(path) != ".v") {
		base = nil
	}
	return sema.NewPackage(path, dir, u.Module, []*sema.Unit{u}, base, v.target)
}

// World returns the semantic view of the snapshot for a platform.
func (s *Snapshot) World(t project.Target) *sema.World {
	s.mu.Lock()
	e := s.worlds[t]
	if e == nil {
		e = &lazy[*sema.World]{}
		s.worlds[t] = e
	}
	s.mu.Unlock()
	return e.get(func() *sema.World {
		builtin := ""
		if s.Config.VRoot != "" {
			builtin = filepath.Join(s.Config.VRoot, "vlib", "builtin")
		}
		return sema.NewWorld(view{s, t}, t, builtin)
	})
}

// PackageOf returns the package a file is compiled in.
func (s *Snapshot) PackageOf(path string) (*sema.World, *sema.Package, *sema.Unit) {
	f := s.File(path)
	if f == nil {
		return nil, nil, nil
	}
	w := s.World(s.Config.Target.For(filepath.Base(path)))
	u := f.Unit()
	if p := w.Package(filepath.Dir(path)); p != nil && slices.Contains(p.Units, u) {
		return w, p, u
	}
	return w, w.Package(path), u
}

// Check returns what is known about a file, analyzing it the first time.
func (s *Snapshot) Check(path string) *sema.Info {
	s.mu.Lock()
	e := s.infos[path]
	if e == nil {
		e = &lazy[*sema.Info]{}
		s.infos[path] = e
	}
	s.mu.Unlock()
	return e.get(func() *sema.Info {
		if w, p, u := s.PackageOf(path); p != nil {
			return w.Check(p, u)
		}
		return nil
	})
}
