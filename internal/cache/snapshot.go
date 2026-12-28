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
	"unsafe"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// File is one version of the contents of a file.
type File struct {
	Path    string
	Src     string
	Version int32
	Open    bool // the editor owns it
	unsaved bool // it is open and not on the disk
	stamp        // of the file, when it was read

	parse   sync.Once
	unit    atomic.Pointer[sema.Unit]
	index   sync.Once
	lines   *text.Lines
	outline sync.Once
	decls   *Outline
}

// again returns another File with the same text, and what is known of it.
func (f *File) again() *File {
	n := &File{Path: f.Path, Src: f.Src, Version: f.Version, Open: f.Open, unsaved: f.unsaved, stamp: f.stamp}
	if u := f.unit.Load(); u != nil {
		n.parse.Do(func() { n.unit.Store(u) })
	}
	return n
}

// Unit returns the parsed file.
func (f *File) Unit() *sema.Unit {
	f.parse.Do(func() { f.unit.Store(sema.NewUnit(f.Path, syntax.Parse(f.Src))) })
	return f.unit.Load()
}

// Outline returns what the file declares and imports.
func (f *File) Outline() *Outline {
	f.outline.Do(func() {
		u := f.unit.Load()
		if u == nil { // its tree is not worth keeping only for this
			u = sema.NewUnit(f.Path, syntax.Skim(f.Src))
		}
		b := outliners.Get().(*outliner)
		defer outliners.Put(b)
		f.decls = b.outline(f.Src, u)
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

// listing remembers what can be imported. Snapshots share it until files appear or
// disappear.
type listing struct {
	mu      sync.Mutex
	modules map[string][]project.Module // by project root
}

func newListing() *listing { return &listing{modules: map[string][]project.Module{}} }

// spread is a module whose files are in several directories.
type spread struct {
	home string // the directory that stands for it
	dirs []string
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
	tree    *tree
	links   *links
	changed map[string]bool // the files that may not be as the tree and the links have them
	mu      sync.Mutex
	files   map[string]*File    // nil for a file that does not exist
	dirs    map[string][]string // the files in a directory
	folders map[string][]string // the directories in it
	spreads map[string]spread   // by directory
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
		disk: newListing(), tree: &tree{}, links: newLinks(), Config: cfg, files: map[string]*File{}, dirs: map[string][]string{}, folders: map[string][]string{},
		spreads: map[string]spread{}, pkgs: map[pkgKey]*lazy[*sema.Package]{},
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
		ID: s.ID + 1, disk: s.disk, tree: s.tree, links: s.links, changed: s.changed, Config: s.Config, files: maps.Clone(s.files), dirs: maps.Clone(s.dirs),
		folders: maps.Clone(s.folders), spreads: maps.Clone(s.spreads), pkgs: pkgs,
		imports: maps.Clone(s.imports), spellings: s.spellings, worlds: map[project.Target]*lazy[*sema.World]{}, infos: map[string]*lazy[*sema.Info]{},
	}
}

// Aside returns the same state for work that goes over much of a big project. What
// that finds out is not kept: the trees of all the files take a lot of memory.
func (s *Snapshot) Aside() *Snapshot {
	n := s.clone()
	n.ID = s.ID
	for path, f := range n.files {
		if f != nil && f.unit.Load() == nil {
			n.files[path] = f.again()
		}
	}
	return n
}

// forget drops the packages a file takes part in: that of its directory, and the
// tests and programs in it, which may be layered on the former. A v.mod decides
// which files make up the modules below it.
func (s *Snapshot) forget(path string) {
	dir := filepath.Dir(path)
	home, _ := s.Spread(dir)
	for k := range s.pkgs {
		key := strings.TrimSuffix(k.key, hiddenSuffix)
		if IsSource(key) {
			key = filepath.Dir(key)
		}
		own, _ := s.Spread(key)
		if key == dir || own == home || isManifest(path) && project.Within(key, dir) {
			delete(s.pkgs, k)
		}
	}
}

func isManifest(path string) bool { return filepath.Base(path) == "v.mod" }

// forgetLayout drops what is known about where modules are.
func (s *Snapshot) forgetLayout() {
	s.imports, s.folders, s.spreads = map[importKey]string{}, map[string][]string{}, map[string]spread{}
	s.disk, s.links = newListing(), newLinks()
}

// Spread returns the directory that stands for the module of the files in dir, and
// all the directories of that module.
func (s *Snapshot) Spread(dir string) (home string, dirs []string) {
	s.mu.Lock()
	m, ok := s.spreads[dir]
	s.mu.Unlock()
	if ok {
		return m.home, m.dirs
	}
	m.home, m.dirs = project.Spread(s, dir)
	s.mu.Lock()
	defer s.mu.Unlock()
	for _, d := range m.dirs {
		s.spreads[d] = m
	}
	return m.home, m.dirs
}

// WithOpen returns the snapshot after the editor opened or changed a file.
func (s *Snapshot) WithOpen(path, src string, version int32) *Snapshot {
	old := s.File(path)
	n := s.clone()
	f := &File{Path: path, Src: src, Version: version, Open: true, unsaved: old == nil || old.unsaved}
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
		n.forgetLayout()
		n.forget(path)
	} else if isManifest(path) && (old == nil || old.Src != src) {
		n.forgetLayout()
		n.forget(path)
	} else if old != nil && !project.SameModule(path, old.Src, src) {
		n.forgetLayout()
	}
	return n
}

// WithClosed returns the snapshot after the editor closed a file, which then has
// the contents on disk again.
func (s *Snapshot) WithClosed(path string) *Snapshot {
	n := s.clone()
	old := n.files[path]
	delete(n.files, path)
	delete(n.dirs, filepath.Dir(path))
	n.listOpen()
	n.forget(path)
	saved := n.File(path)
	if saved == nil { // it never was
		delete(n.files, path)
	}
	if n.tree.outdated(path) {
		n.relist()
	} else if o := n.tree.known(path); o == nil || !o.current(path) {
		n.touched(path)
	}
	if saved == nil || isManifest(path) || old != nil && !project.SameModule(path, old.Src, saved.Src) {
		n.forgetLayout()
		n.forget(path)
		n.spellings = &sync.Map{}
	}
	return n
}

// WithEdits returns the snapshot as it would be with other contents in some files.
func (s *Snapshot) WithEdits(contents map[string]string) *Snapshot {
	n := s.clone()
	n.touched(slices.Collect(maps.Keys(contents))...)
	for path, src := range contents {
		f := &File{Path: path, Src: src}
		if old := s.File(path); old != nil {
			f.Version, f.Open, f.unsaved = old.Version, old.Open, old.unsaved
		}
		n.files[path] = f
		if isManifest(path) {
			n.forgetLayout()
		}
		n.forget(path)
	}
	return n
}

// WithDiskChanges returns the snapshot after files or directories changed outside
// the editor.
func (s *Snapshot) WithDiskChanges(paths []string) *Snapshot {
	n := s.clone()
	// Nothing changes with an open file that was saved: the editor already gave its text.
	paths = slices.DeleteFunc(slices.Clone(paths), func(p string) bool {
		f := n.files[p]
		return f != nil && f.Open && exists(p) != f.unsaved
	})
	if len(paths) == 0 {
		return s
	}
	var touched []string
	for _, p := range paths {
		if n.isDir(p) {
			n.forgetTree(p)
		}
		if f := n.files[p]; f == nil || !f.Open {
			delete(n.files, p)
			_, listed := n.tree.row(p)
			if f == nil && !listed || !exists(p) {
				n.disk = newListing()
			}
			touched = append(touched, p)
		} else if n.resaved(f) {
			n.disk = newListing()
		}
		delete(n.dirs, filepath.Dir(p))
		delete(n.dirs, p) // p may be a directory
		n.forget(p)
	}
	disk := n.disk
	n.forgetLayout()
	n.disk, n.spellings = disk, &sync.Map{}
	n.listOpen()
	if n.touched(touched...); len(n.changed) > tooMany || slices.ContainsFunc(paths, n.tree.outdated) {
		n.relist()
	}
	for _, p := range paths { // it may be part of another module now
		if n.isDir(p) {
			n.forgetWithin(p)
		}
		n.forget(p)
	}
	return n
}

// resaved notes whether an open file is on the disk, and reports whether that
// changed: it was saved for the first time, or deleted.
func (s *Snapshot) resaved(f *File) bool {
	if exists(f.Path) != f.unsaved {
		return false
	}
	again := f.again()
	again.unsaved = !f.unsaved
	s.files[f.Path] = again
	return true
}

// isDir reports whether a path that changed on the disk is that of a directory,
// which may be gone.
func (s *Snapshot) isDir(path string) bool {
	_, known := s.files[path]
	return !known && !IsSource(path)
}

// listOpen puts the files of the editor that are not on the disk in the lists of
// their directories.
func (n *Snapshot) listOpen() {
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
}

// forgetTree drops all that is known about what lies below a directory. The editor
// still owns the files it has open.
func (s *Snapshot) forgetTree(dir string) {
	for p, f := range s.files {
		switch {
		case !project.Within(p, dir):
		case f == nil || !f.Open:
			delete(s.files, p)
		default:
			s.resaved(f)
		}
	}
	for d := range s.dirs {
		if project.Within(d, dir) {
			delete(s.dirs, d)
		}
	}
	s.forgetWithin(dir)
	s.disk = newListing()
	s.relist()
}

// forgetWithin drops the packages with files below a directory.
func (s *Snapshot) forgetWithin(dir string) {
	for k := range s.pkgs {
		key := strings.TrimSuffix(k.key, hiddenSuffix)
		if IsSource(key) {
			key = filepath.Dir(key)
		}
		if _, dirs := s.Spread(key); slices.ContainsFunc(dirs, func(d string) bool { return project.Within(d, dir) }) {
			delete(s.pkgs, k)
		}
	}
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
	// It looks at many files that are not needed for anything else.
	m := (&project.Resolver{Config: s.Config, FS: s.Aside()}).Modules(dir)
	s.disk.modules[root] = m
	return m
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
	for _, x := range s.tree.listed() {
		for i, f := range x.files.v.paths {
			if d := filepath.Dir(f); (i == 0 || d != filepath.Dir(x.files.v.paths[i-1])) && slices.ContainsFunc(within, func(root string) bool { return project.Within(d, root) }) {
				dirs = append(dirs, d)
			}
		}
	}
	slices.Sort(dirs)
	dirs = slices.Compact(dirs)
	out := slices.DeleteFunc(dirs, exists)
	out = append(out, s.links.installed()...)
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

// Stale returns the files read from disk that changed since.
func (s *Snapshot) Stale(within []string) []string {
	stamps := map[string][]stamp{}
	add := func(path string, st stamp) {
		if slices.ContainsFunc(within, func(dir string) bool { return project.Within(path, dir) }) {
			stamps[path] = append(stamps[path], st)
		}
	}
	for _, x := range s.tree.listed() {
		for i, path := range x.files.v.paths {
			if o := x.files.v.outlines[i].Load(); o != nil && !s.changed[path] {
				add(path, o.stamp)
			}
		}
	}
	s.mu.Lock()
	for path, f := range s.files {
		switch {
		case f == nil:
			add(path, stamp{size: -1})
		case f.Open:
			delete(stamps, path)
		default:
			add(path, f.stamp)
		}
	}
	s.mu.Unlock()
	paths := slices.Collect(maps.Keys(stamps))
	stale := make([]bool, len(paths))
	Parallel(len(paths), func(i int) {
		stale[i] = slices.ContainsFunc(stamps[paths[i]], func(st stamp) bool { return !st.current(paths[i]) })
	})
	var out []string
	for i, path := range paths {
		if stale[i] {
			out = append(out, path)
		}
	}
	slices.Sort(out)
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
	if b, st, ok := load(path, nil); ok {
		f = &File{Path: path, Src: unsafe.String(unsafe.SliceData(b), len(b)), stamp: st} // nobody else has b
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
	names, folders := read(dir)
	s.mu.Lock()
	defer s.mu.Unlock()
	if old, ok := s.dirs[dir]; ok {
		return old
	}
	s.dirs[dir], s.folders[dir] = names, folders
	return names
}

// Dirs implements project.FS.
func (s *Snapshot) Dirs(dir string) []string {
	s.mu.Lock()
	folders, ok := s.folders[dir]
	s.mu.Unlock()
	if ok {
		return folders
	}
	_, folders = read(dir)
	s.mu.Lock()
	defer s.mu.Unlock()
	s.folders[dir] = folders
	return folders
}

func read(dir string) (files, folders []string) {
	entries, _ := os.ReadDir(dir)
	for _, e := range entries {
		if e.IsDir() {
			folders = append(folders, e.Name())
		} else {
			files = append(files, e.Name())
		}
	}
	return files, folders
}

// view is a Snapshot seen from one platform. It implements sema.Loader.
type view struct {
	s      *Snapshot
	target project.Target
}

// Resolve implements sema.Loader.
func (v view) Resolve(u *sema.Unit, path string) string { return v.resolve(filepath.Dir(u.Path), path) }

// Import returns the directory of the module that a file gets from `import path`, on
// any platform. It is "" when there is none.
func (s *Snapshot) Import(file, path string) string {
	own := s.Config.Target.For(filepath.Base(file))
	for _, t := range []project.Target{own, {OS: "linux", Arch: own.Arch}, {OS: "macos", Arch: own.Arch}, {OS: "windows", Arch: own.Arch}} {
		if dir := (view{s, t}).resolve(filepath.Dir(file), path); dir != "" {
			return dir
		}
	}
	return ""
}

func (v view) resolve(from, path string) string {
	k := importKey{from, path, v.target}
	v.s.mu.Lock()
	dir, ok := v.s.imports[k]
	v.s.mu.Unlock()
	if ok {
		return dir
	}
	cfg := v.s.Config
	cfg.Target = v.target
	dir = (&project.Resolver{Config: cfg, FS: v.s}).Resolve(k.dir, path)
	if real := v.s.spelled(dir); real != dir {
		dir = real
		// The module may be a link to this very project, which the editor can also
		// have open by the name of a link.
		if root := project.Root(v.s, k.dir); root != "" {
			if to := project.Real(root); to != root && project.Within(dir, to) {
				dir = root + dir[len(to):]
			}
		}
	}
	v.s.mu.Lock()
	v.s.imports[k] = dir
	v.s.mu.Unlock()
	return dir
}

// spelled returns dir with the capitalization of the disk, which an import need not
// have on Windows, and the target of a link for one that is installed: with two
// names a module would count as two.
func (s *Snapshot) spelled(dir string) string {
	if dir == "" {
		return ""
	}
	e, _ := s.spellings.LoadOrStore(dir, &lazy[string]{})
	return e.(*lazy[string]).get(func() string {
		if slices.ContainsFunc(s.Config.VModules, func(m string) bool { return project.Within(dir, m) }) {
			return project.OnDisk(project.Real(dir))
		}
		return project.OnDisk(dir)
	})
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
	units := v.gather(dir, func(names []string) []string {
		return slices.DeleteFunc(slices.Clone(names), func(n string) bool { return !strings.HasSuffix(n, ".v") || project.IsTest(n) })
	})
	return sema.NewPackage(dir, dir, filepath.Base(dir), units, nil, project.Target{})
}

// gather parses the files of the module that dir stands for, those that pick
// chooses among the names in each of its directories.
func (v view) gather(dir string, pick func(names []string) []string) []*sema.Unit {
	home, dirs := v.s.Spread(dir)
	if home != dir {
		dirs = []string{dir}
	}
	var units []*sema.Unit
	for _, d := range dirs {
		units = append(units, v.units(d, pick(v.s.List(d)))...)
	}
	return units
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
	units := v.gather(dir, v.target.Sources)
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
	u := f.Unit()
	home, _ := v.s.Spread(dir)
	for _, d := range []string{home, dir} {
		base := v.Package(d)
		if base != nil && base.Name == u.Module && !slices.Contains(base.Units, u) && filepath.Ext(path) == ".v" {
			return sema.NewPackage(path, d, u.Module, []*sema.Unit{u}, base, v.target)
		}
	}
	return sema.NewPackage(path, dir, u.Module, []*sema.Unit{u}, nil, v.target)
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
	dir := filepath.Dir(path)
	home, _ := s.Spread(dir)
	for _, d := range []string{home, dir} {
		if p := w.Package(d); p != nil && slices.Contains(p.Units, u) {
			return w, p, u
		}
	}
	return w, w.Package(path), u
}

// CheckOnce is Check for something that is not going to be asked again.
func (s *Snapshot) CheckOnce(path string) *sema.Info {
	s.mu.Lock()
	e := s.infos[path]
	s.mu.Unlock()
	if e != nil {
		return s.Check(path)
	}
	if w, p, u := s.PackageOf(path); p != nil {
		return w.Check(p, u)
	}
	return nil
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
