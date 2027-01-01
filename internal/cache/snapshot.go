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
	Version int32
	Open    bool // the editor owns it
	unsaved bool // it is open and not on the disk
	stamp        // of the file, when it was read
	src     string

	parse   sync.Once
	unit    atomic.Pointer[sema.Unit]
	index   sync.Once
	lines   *text.Lines
	outline sync.Once
	decls   *Outline
	kept    sync.Map // by the keys of Keep

	// base is the file as it was the last time that all of it was parsed, nil if that
	// is this one. Since then only some functions have changed, inside.
	base   *File
	again  []again   // those functions, by position
	joined sync.Once // src, which is only made if somebody wants all of it
}

// NewFile returns a file that is not on the disk.
func NewFile(path, src string) *File { return &File{Path: path, src: src} }

// Text returns the contents of the file.
func (f *File) Text() string {
	if f.base != nil {
		f.joined.Do(f.join)
	}
	return f.src
}

// copied returns another File with the same text, and what is known of it.
func (f *File) copied() *File {
	n := &File{Path: f.Path, src: f.Text(), Version: f.Version, Open: f.Open, unsaved: f.unsaved, stamp: f.stamp}
	if u := f.unit.Load(); u != nil {
		n.parse.Do(func() { n.unit.Store(u) })
	}
	return n
}

// Unit returns the parsed file.
func (f *File) Unit() *sema.Unit {
	u := f.heads()
	u.File.Fill()
	return u
}

// heads returns the parsed file, whose functions may have nothing inside yet. That is
// all that other files need.
func (f *File) heads() *sema.Unit {
	f.parse.Do(func() { f.unit.Store(sema.NewUnit(f.Path, syntax.Heads(f.Text()))) })
	return f.unit.Load()
}

// Outline returns what the file declares and imports. That does not change with the inside
// of functions, but the places are those of the file that this one is based on.
func (f *File) Outline() *Outline {
	if f.base != nil {
		return f.base.Outline()
	}
	f.outline.Do(func() {
		var u *sema.Unit
		if f.Open {
			u = f.heads()
		} else { // as in the index. Its tree is not worth keeping only for this
			u = sema.NewUnit(f.Path, syntax.Skim(f.src))
		}
		b := outliners.Get().(*outliner)
		defer outliners.Put(b)
		o := b.outline(f.src, u)
		f.decls = &Outline{Module: o.Module, Imports: slices.Clone(o.Imports), names: string(b.names), decls: slices.Clone(o.decls)}
	})
	return f.decls
}

// Lines returns the line index of the file.
func (f *File) Lines() *text.Lines {
	f.index.Do(func() {
		if f.base != nil {
			f.lines = f.patched()
		} else {
			f.lines = text.NewLines(f.src)
		}
	})
	return f.lines
}

type importKey struct {
	dir, path string
	target    project.Target
}

// listing remembers what can be imported. Snapshots share it until files appear or
// disappear.
type listing struct {
	mu      sync.Mutex
	modules map[string]*modules     // by project root
	read    map[string]project.Head // what each file said of its module
}

func newListing() *listing {
	return &listing{modules: map[string]*modules{}, read: map[string]project.Head{}}
}

// outdated reports whether what a listing has may be wrong, now that a file has changed on
// the disk and is as in s. One that has nothing yet may be made by those that have the file as
// it was.
func (l *listing) outdated(path string, s *state) bool {
	if !l.mu.TryLock() { // it is being made, maybe with the file as it was
		return true
	}
	defer l.mu.Unlock()
	was, read := l.read[path]
	return len(l.modules) == 0 || !read || was != s.Head(path)
}

// reader is a state that notes what it reads for a listing.
type reader struct {
	*state
	to *listing
}

// Head implements project.FS.
func (r reader) Head(path string) project.Head {
	h := r.state.Head(path)
	r.to.read[path] = h
	return h
}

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

// state is what is known about all the files at one moment, and shared by the
// Snapshots in which nothing else has changed than the inside of some functions. It
// is safe for concurrent use; what it caches is derived from the files.
type state struct {
	Config project.Config

	disk    *listing
	tree    *tree
	links   *links
	changed map[string]bool // the files that may not be as the tree and the links have them
	mu      sync.Mutex
	files   map[string]*File // nil for a file that does not exist
	opened  lazy[[]*File]
	dirs    map[string][]string // the files in a directory
	folders map[string][]string // the directories in it
	spreads map[string]spread   // by directory
	pkgs    packages
	imports map[importKey]string
	// spellings has directories by any of their capitalizations.
	spellings *sync.Map
	worlds    map[project.Target]*lazy[*sema.World]
	infos     map[string]*lazy[*sema.Info]
	foreign   map[foreignKey]*lazy[*sema.Info] // for a platform that is not that of the file
	warm      map[string]bool                  // the files that WarmUsers is done with
}

type foreignKey struct {
	path   string
	target project.Target
}

func newState(cfg project.Config) *state {
	return &state{
		disk: newListing(), tree: &tree{}, links: newLinks(), Config: cfg, files: map[string]*File{}, dirs: map[string][]string{}, folders: map[string][]string{},
		spreads: map[string]spread{}, pkgs: newPackages(),
		imports: map[importKey]string{}, spellings: &sync.Map{}, worlds: map[project.Target]*lazy[*sema.World]{}, infos: map[string]*lazy[*sema.Info]{},
	}
}

func (s *state) clone() *state {
	s.mu.Lock()
	defer s.mu.Unlock()
	return &state{
		disk: s.disk, tree: s.tree, links: s.links, changed: s.changed, Config: s.Config, files: maps.Clone(s.files), dirs: maps.Clone(s.dirs),
		folders: maps.Clone(s.folders), spreads: maps.Clone(s.spreads), pkgs: s.pkgs.next(),
		imports: maps.Clone(s.imports), spellings: s.spellings, worlds: map[project.Target]*lazy[*sema.World]{}, infos: map[string]*lazy[*sema.Info]{},
	}
}

func (s *state) aside() *state {
	n := s.clone()
	for path, f := range n.files {
		if f != nil && f.unit.Load() == nil {
			n.files[path] = f.copied()
		}
	}
	return n
}

// forget drops the packages a file takes part in: that of its directory, and the
// tests and programs in it, which may be layered on the former. A v.mod decides
// which files make up the modules below it.
func (s *state) forget(path string) {
	dir := filepath.Dir(path)
	_, dirs := s.Spread(dir)
	s.pkgs.forget(append([]string{dir}, dirs...)...)
	if isManifest(path) {
		s.pkgs.forgetIf(func(folder string) bool { return project.Within(folder, dir) })
	}
}

func isManifest(path string) bool { return filepath.Base(path) == "v.mod" }

// forgetLayout drops what is known about where modules are.
func (s *state) forgetLayout() {
	s.imports, s.folders, s.spreads = map[importKey]string{}, map[string][]string{}, map[string]spread{}
	s.disk, s.links = newListing(), newLinks()
}

// forgetMissing drops that some files and directories were not on the disk. They may be there now:
// of a folder that gets another name, all that is noticed can be that the old one is gone.
func (s *state) forgetMissing() {
	s.pkgs.forgetIf(func(folder string) bool {
		names, known := s.dirs[folder]
		return known && len(names) == 0
	})
	maps.DeleteFunc(s.dirs, func(_ string, names []string) bool { return len(names) == 0 })
	maps.DeleteFunc(s.files, func(_ string, f *File) bool { return f == nil })
}

// Spread returns the directory that stands for the module of the files in dir, and
// all the directories of that module.
func (s *state) Spread(dir string) (home string, dirs []string) {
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

// withOpen returns the state after the editor opened or changed a file, which is f now.
func (s *state) withOpen(f *File) *state {
	path, src, version := f.Path, f.Text(), f.Version
	old := s.File(path)
	n := s.clone()
	f.unsaved = old == nil || old.unsaved
	if old != nil && old.Text() == src {
		// The packages that n has are finished, so they have the tree of old if they
		// have any. To make it now would keep the next message waiting.
		f = old.copied()
		f.Version = version
	} else {
		n.forget(path)
	}
	f.Open = true
	n.files[path] = f
	dir, name := filepath.Split(path)
	dir = filepath.Clean(dir)
	if names := s.List(dir); !slices.Contains(names, name) { // not on disk yet
		n.dirs[dir] = append(slices.Clone(names), name)
		slices.Sort(n.dirs[dir])
		n.forgetLayout()
		n.forget(path)
	} else if isManifest(path) && (old == nil || old.Text() != src) {
		n.forgetLayout()
		n.forget(path)
	} else if old != nil && !project.SameModule(path, old.Text(), src) {
		n.forgetLayout()
	}
	return n
}

func (s *state) withClosed(path string) *state {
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
	if saved == nil || isManifest(path) || old != nil && !project.SameModule(path, old.Text(), saved.Text()) {
		n.forgetLayout()
		n.forget(path)
		n.spellings = &sync.Map{}
	}
	return n
}

func (s *state) withEdits(contents map[string]string) *state {
	n := s.clone()
	n.touched(slices.Collect(maps.Keys(contents))...)
	for path, src := range contents {
		f := &File{Path: path, src: src}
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

func (s *state) withDiskChanges(paths []string) *state {
	n := s.clone()
	var touched []string
	for _, p := range paths {
		if n.isDir(p) {
			n.forgetTree(p)
		}
		if f := n.files[p]; f == nil || !f.Open {
			delete(n.files, p)
			_, listed := n.tree.row(p)
			if f == nil && !listed || !exists(p) || n.disk.outdated(p, n) {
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
	n.forgetMissing()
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
func (s *state) resaved(f *File) bool {
	if exists(f.Path) != f.unsaved {
		return false
	}
	now := f.copied()
	now.unsaved = !f.unsaved
	s.files[f.Path] = now
	return true
}

// isDir reports whether a path that changed on the disk is that of a directory,
// which may be gone.
func (s *state) isDir(path string) bool {
	_, known := s.files[path]
	return !known && !IsSource(path)
}

// listOpen puts the files of the editor that are not on the disk in the lists of
// their directories.
func (n *state) listOpen() {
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
func (s *state) forgetTree(dir string) {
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
func (s *state) forgetWithin(dir string) {
	s.pkgs.forgetIf(func(folder string) bool {
		_, dirs := s.Spread(folder)
		return slices.ContainsFunc(dirs, func(d string) bool { return project.Within(d, dir) })
	})
}

func exists(path string) bool {
	_, err := os.Stat(path)
	return err == nil
}

// Moved returns the directories that are not as they were read, among those that
// editors do not report on: folders that are gone, and those of modules that were
// missing and have been installed since.
func (s *state) Moved(within []string) []string {
	s.mu.Lock()
	var dirs []string
	for d, names := range s.dirs {
		if len(names) > 0 && slices.ContainsFunc(within, func(root string) bool { return project.Within(d, root) }) {
			dirs = append(dirs, d)
		}
	}
	var missing []importKey
	for k, dir := range s.imports {
		if dir == "" {
			missing = append(missing, k)
		}
	}
	s.mu.Unlock()
	s.links.missing.Range(func(k, _ any) bool {
		missing = append(missing, k.(importKey))
		return true
	})
	for _, x := range s.tree.listed() {
		for i, f := range x.files.v.paths {
			if d := filepath.Dir(f); (i == 0 || d != filepath.Dir(x.files.v.paths[i-1])) && slices.ContainsFunc(within, func(root string) bool { return project.Within(d, root) }) {
				dirs = append(dirs, d)
			}
		}
	}
	slices.Sort(dirs)
	dirs = slices.Compact(dirs)
	there := make([]bool, len(dirs))
	Parallel(len(dirs), func(i int) { there[i] = exists(dirs[i]) })
	out := s.installed(missing)
	for i, dir := range dirs {
		if !there[i] {
			out = append(out, dir)
		}
	}
	slices.Sort(out)
	return slices.Compact(out)
}

// installed returns the folders of the modules that some imports lead to on the disk of now,
// although they led nowhere.
func (s *state) installed(missing []importKey) (dirs []string) {
	var now *state
	there := map[string]bool{}
	for _, k := range missing {
		name, _, _ := strings.Cut(k.path, ".")
		for _, base := range s.Config.VModules {
			dir := filepath.Join(base, name)
			ok, known := there[dir]
			if !known {
				ok = exists(dir)
				there[dir] = ok
			}
			if !ok {
				continue
			}
			// It may be that of an author, or have no files for this platform.
			if now == nil {
				now = newState(s.Config)
			}
			if (view{now, k.target}).resolve(k.dir, k.path) != "" {
				dirs = append(dirs, dir)
			}
		}
	}
	return dirs
}

// Stale returns the files read from disk that changed since.
func (s *state) Stale(within []string) []string {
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

// openFiles lists the files the editor has open. They are looked for once: a state that
// is finished does not get others.
func (s *state) openFiles() []*File {
	return s.opened.get(func() (out []*File) {
		s.mu.Lock()
		defer s.mu.Unlock()
		for _, f := range s.files {
			if f != nil && f.Open {
				out = append(out, f)
			}
		}
		slices.SortFunc(out, func(a, b *File) int { return strings.Compare(a.Path, b.Path) })
		return out
	})
}

// File returns a file, nil if it does not exist.
func (s *state) File(path string) *File {
	s.mu.Lock()
	f, ok := s.files[path]
	s.mu.Unlock()
	if ok {
		return f
	}
	if b, st, ok := load(path, nil); ok {
		f = &File{Path: path, src: unsafe.String(unsafe.SliceData(b), len(b)), stamp: st} // nobody else has b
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
func (s *state) ReadFile(path string) (string, bool) {
	if f := s.File(path); f != nil {
		return f.Text(), true
	}
	return "", false
}

// List implements project.FS.
func (s *state) List(dir string) []string {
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
func (s *state) Dirs(dir string) []string {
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

// view is a state seen from one platform. It implements sema.Loader.
type view struct {
	s      *state
	target project.Target
}

// Resolve implements sema.Loader.
func (v view) Resolve(u *sema.Unit, path string) string {
	return v.resolve(filepath.Dir(u.Path), path)
}

// Import returns the directory of the module that a file gets from `import path`, on
// any platform. It is "" when there is none.
func (s *state) Import(file, path string) string { return s.imported(file, path, s.targets(file)) }

// imported is Import for a file whose targets are known.
func (s *state) imported(file, path string, targets [4]project.Target) string {
	for _, t := range targets {
		if dir := (view{s, t}).resolve(filepath.Dir(file), path); dir != "" {
			return dir
		}
	}
	return ""
}

// target returns the platform and the flag that a file is read for.
func (s *state) target(path string) project.Target {
	name := filepath.Base(path)
	t := s.Config.Target.For(name, s.List(filepath.Dir(path))...)
	if project.IsTest(name) && s.mayAskFlags(path) {
		if f := s.File(path); f != nil {
			t = t.With(f.Text())
		}
	}
	return t
}

// mayAskFlags is false if it is known that a file does not say with which flags to build it,
// so that the index has not to read all the tests again.
func (s *state) mayAskFlags(path string) bool {
	s.mu.Lock()
	_, read := s.files[path]
	s.mu.Unlock()
	if read {
		return true
	}
	o := s.tree.known(path)
	return o == nil || o.flags
}

// targets lists the platforms that a file may be read for, its own first.
func (s *state) targets(file string) (list [4]project.Target) {
	own := s.target(file)
	for i, os := range []string{own.OS, "linux", "macos", "windows"} {
		list[i] = project.Target{OS: os, Arch: own.Arch, Backend: own.Backend}
	}
	list[0] = own
	return list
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
	if dir == "" {
		dir = v.beside(k.dir, path)
	} else if real := v.s.spelled(dir); real != dir {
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

// beside finds a module that files next to the importer declare, although their folder is
// not called like it: V reads all the files of the folder that it builds.
func (v view) beside(dir, name string) string {
	if name == "main" {
		return ""
	}
	var key string
	for _, n := range v.target.Sources(v.s.List(dir)) {
		if path := filepath.Join(dir, n); v.s.Head(path).Module != name {
			continue
		} else if p := v.Package(dir); p != nil && p.Name == name {
			return dir
		} else if key == "" { // the others are not of the package of the folder
			key = path
		} else {
			return ""
		}
	}
	return key
}

// spelled returns dir with the capitalization of the disk, which an import need not
// have on Windows, and the target of a link for one that is installed: with two
// names a module would count as two.
func (s *state) spelled(dir string) string {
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
	dir := filepath.Dir(u.Path)
	if slices.ContainsFunc(v.target.Sources(v.s.List(dir)), func(n string) bool { return v.s.Head(filepath.Join(dir, n)).Module == path }) {
		return true
	}
	return (&project.Resolver{Config: cfg, FS: v.s}).Exists(dir, path)
}

// Top implements sema.Loader.
func (v view) Top(u *sema.Unit) bool {
	dir := filepath.Dir(u.Path)
	return project.Top(v.s, dir) || filepath.Dir(dir) == filepath.Join(v.s.Config.VRoot, "vlib")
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
	e := v.s.pkgs.get(k)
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
			out[i] = f.heads()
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
	target := v.target
	target.Builtin = name == "builtin" && project.HasBackend(v.s.List(dir))
	return sema.NewPackage(dir, dir, name, sema.Shared(units), nil, target)
}

// program builds the package of a file that stands on its own: a test, a script,
// or one of several programs in a directory.
func (v view) program(path string) *sema.Package {
	f := v.s.File(path)
	if f == nil {
		return nil
	}
	dir := filepath.Dir(path)
	u := f.heads()
	if u.File.Module == nil && project.IsTest(filepath.Base(path)) { // V does not add the files next to it
		return sema.NewPackage(path, dir, u.Module, []*sema.Unit{u}, nil, v.target)
	}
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
func (s *state) World(t project.Target) *sema.World {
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
			if t.Backend == "js" {
				builtin = filepath.Join(builtin, "js")
			}
		}
		w := sema.NewWorld(view{s, t}, t, builtin)
		w.SQL = s.Config.SQL
		return w
	})
}

// packageOf returns the package a file is compiled in.
func (s *state) packageOf(path string) (*sema.World, *sema.Package, *sema.Unit) {
	return s.packageFor(path, s.target(path))
}

func (s *state) packageFor(path string, t project.Target) (*sema.World, *sema.Package, *sema.Unit) {
	f := s.File(path)
	if f == nil {
		return nil, nil, nil
	}
	w := s.World(t)
	u := f.heads()
	dir := filepath.Dir(path)
	home, _ := s.Spread(dir)
	for _, d := range []string{home, dir} {
		if p := w.Package(d); p != nil && slices.Contains(p.Units, u) {
			return w, p, u
		}
	}
	return w, w.Package(path), u
}

// check returns what is known about a file, with all of its tree.
func (s *state) check(path string) *sema.Info { return filled(s.info(path)) }

func (s *state) checkFor(path string, t project.Target) *sema.Info {
	k := foreignKey{path, t}
	s.mu.Lock()
	e := s.foreign[k]
	if e == nil {
		if s.foreign == nil { // hardly ever asked for
			s.foreign = map[foreignKey]*lazy[*sema.Info]{}
		}
		e = &lazy[*sema.Info]{}
		s.foreign[k] = e
	}
	s.mu.Unlock()
	return filled(e.get(func() *sema.Info {
		if w, p, u := s.packageFor(path, t); p != nil {
			return w.Check(p, u)
		}
		return nil
	}))
}

func filled(in *sema.Info) *sema.Info {
	if in != nil {
		in.Unit.File.Fill()
	}
	return in
}

// info returns what is known about a file. Its functions may have nothing inside yet.
func (s *state) info(path string) *sema.Info {
	s.mu.Lock()
	e := s.infos[path]
	if e == nil {
		e = &lazy[*sema.Info]{}
		s.infos[path] = e
	}
	s.mu.Unlock()
	return e.get(func() *sema.Info { return s.checkOnce(path) })
}

// checkOnce is info for something that is not going to be asked again.
func (s *state) checkOnce(path string) *sema.Info {
	if w, p, u := s.packageOf(path); p != nil {
		return w.Check(p, u)
	}
	return nil
}
