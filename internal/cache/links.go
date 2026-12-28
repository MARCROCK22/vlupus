package cache

import (
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/MARCROCK22/vlupus/internal/project"
)

// links tells what the files on the disk and their modules use. A file leads to the module
// it is in and to those it imports, and a module to where its files lead. It grows as it is
// asked for more, and snapshots share it until an import could lead to another place.
type links struct {
	mu      sync.Mutex
	ids     map[string]int32 // of the modules, by directory
	modules []module
	done    int // how many modules have what they lead to
	leads   map[string][]int32
	missing sync.Map              // the folders that would have the modules that are not installed
	whole   atomic.Pointer[table] // all the files of this one are in
}

type module struct {
	files      []string
	next, back []int32 // the modules that it leads to, and those that lead to it
}

func newLinks() *links { return &links{ids: map[string]int32{}, leads: map[string][]int32{}} }

// walk is a use of the links by a state, which has their lock.
type walk struct {
	*links
	s     *state
	aside *state
	fresh map[string][]int32 // where the files lead that are not as on the disk
	other map[int32][]int32  // and the modules that have some of them, if it is not the same
}

// uses lists the directories of the modules that a file leads to.
func (l *links) uses(s *state, path string, imports []string) (dirs []string) {
	if filepath.Ext(path) == ".vsh" {
		imports = append(slices.Clone(imports), "os") // scripts have it by themselves
	} else {
		home, _ := s.Spread(filepath.Dir(path))
		dirs = append(dirs, home)
	}
	for _, im := range imports {
		if dir := s.Import(path, im); dir != "" {
			dirs = append(dirs, dir)
		} else {
			name, _, _ := strings.Cut(im, ".")
			for _, base := range s.Config.VModules {
				if dir := filepath.Join(base, name); !exists(dir) {
					l.missing.Store(dir, true)
				}
			}
		}
	}
	return dirs
}

// add puts files in the links, as they are on the disk, with all that they lead to.
func (w *walk) add(files []string) {
	w.lead(files)
	for from := w.done; from < len(w.modules); {
		to := len(w.modules)
		files = nil
		for _, m := range w.modules[from:to] {
			files = append(files, m.files...)
		}
		w.lead(files)
		from = to
	}
	for ; w.done < len(w.modules); w.done++ {
		m := &w.modules[w.done]
		for _, f := range m.files {
			m.next = with(m.next, w.leads[f]...)
		}
		for _, to := range m.next {
			w.modules[to].back = append(w.modules[to].back, int32(w.done))
		}
	}
}

// lead finds out where files lead.
func (w *walk) lead(files []string) {
	files = slices.DeleteFunc(slices.Clone(files), func(f string) bool { _, known := w.leads[f]; return known })
	if len(files) == 0 {
		return
	}
	s := w.outside()
	found := make([][]string, len(files))
	Parallel(len(files), func(i int) {
		if IsSource(files[i]) {
			found[i] = w.uses(s, files[i], s.tree.imports(files[i]))
		}
	})
	for i, f := range files {
		w.leads[f] = w.number(found[i])
	}
}

// outside returns the state for work whose details are not worth keeping in the other.
func (w *walk) outside() *state {
	if w.aside == nil {
		w.aside = w.s.aside()
	}
	return w.aside
}

// number returns the numbers of some modules. The new ones have to be led on by add.
func (w *walk) number(dirs []string) (list []int32) {
	for _, dir := range dirs {
		id, known := w.ids[dir]
		if !known {
			id = int32(len(w.modules))
			w.modules = append(w.modules, module{files: w.outside().library(dir)})
			w.ids[dir] = id
		}
		list = with(list, id)
	}
	return list
}

// with adds to a list what it does not have.
func with(list []int32, more ...int32) []int32 {
	for _, x := range more {
		if !slices.Contains(list, x) {
			list = append(list, x)
		}
	}
	return list
}

// library lists the files of a module that those who import it get.
func (s *state) library(dir string) (files []string) {
	_, dirs := s.Spread(dir)
	for _, d := range dirs {
		for _, name := range s.List(d) {
			if filepath.Ext(name) == ".v" && !project.IsTest(name) {
				files = append(files, filepath.Join(d, name))
			}
		}
	}
	return files
}

// walk starts one with some files. Its lock has to be opened when it is over.
func (s *state) walk(files []string) *walk {
	w := &walk{links: s.links, s: s, fresh: map[string][]int32{}, other: map[int32][]int32{}}
	w.mu.Lock()
	w.add(files)
	own := s.own()
	for known := -1; known != len(w.modules); { // what they import may have more of them
		known = len(w.modules)
		for _, f := range own {
			if _, done := w.fresh[f]; done || len(w.holding(f)) == 0 && !slices.Contains(files, f) {
				continue
			}
			w.fresh[f] = nil
			if file := s.File(f); file != nil && IsSource(f) {
				w.fresh[f] = w.number(w.uses(s, f, file.Outline().Imports))
				w.add(nil)
			}
		}
	}
	for f, now := range w.fresh {
		if slices.Equal(now, w.leads[f]) {
			continue
		}
		for _, id := range w.holding(f) {
			var next []int32
			for _, g := range w.modules[id].files {
				next = with(next, w.from(g)...)
			}
			w.other[id] = next
		}
	}
	return w
}

// holding returns the modules that have a file.
func (w *walk) holding(path string) (list []int32) {
	home, dirs := w.s.Spread(filepath.Dir(path))
	for _, dir := range append([]string{home}, dirs...) {
		if id, ok := w.ids[dir]; ok && slices.Contains(w.modules[id].files, path) {
			list = with(list, id)
		}
	}
	return list
}

// from returns the modules that a file leads to.
func (w *walk) from(path string) []int32 {
	if list, ok := w.fresh[path]; ok {
		return list
	}
	return w.leads[path]
}

// users tells which modules lead to one, itself included.
func (w *walk) users(id int32) []bool {
	seen := make([]bool, len(w.modules))
	for todo := []int32{id}; len(todo) > 0; {
		m := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if seen[m] {
			continue
		}
		seen[m] = true
		for _, b := range w.modules[m].back {
			if _, other := w.other[b]; !other {
				todo = append(todo, b)
			}
		}
		for b, next := range w.other {
			if slices.Contains(next, m) {
				todo = append(todo, b)
			}
		}
	}
	return seen
}

// used tells which modules some of them lead to, those included.
func (w *walk) used(from []int32) []bool {
	seen := make([]bool, len(w.modules))
	for todo := slices.Clone(from); len(todo) > 0; {
		m := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if seen[m] {
			continue
		}
		seen[m] = true
		if next, ok := w.other[m]; ok {
			todo = append(todo, next...)
		} else {
			todo = append(todo, w.modules[m].next...)
		}
	}
	return seen
}

// among keeps the files of some modules, and those that a function accepts.
func (w *walk) among(files []string, modules []bool, and func(f string) bool) (out []string) {
	in := map[string]bool{}
	for id, ok := range modules {
		if ok {
			for _, f := range w.modules[id].files {
				in[f] = true
			}
		}
	}
	for _, f := range files {
		if in[f] || and(f) {
			out = append(out, f)
		}
	}
	return out
}

// Users keeps the files that lead to the module in a directory. The others are of programs
// without it.
func (s *state) Users(files []string, dir string) (out []string) {
	w := s.walk(files)
	defer w.mu.Unlock()
	id, ok := w.ids[dir]
	if !ok {
		return nil
	}
	users := w.users(id)
	for _, f := range files {
		if slices.ContainsFunc(w.from(f), func(m int32) bool { return users[m] }) {
			out = append(out, f)
		}
	}
	return out
}

// Programs keeps the files of the programs that have the module in a directory: those that
// lead to it, and all that these use.
func (s *state) Programs(files []string, dir string) []string {
	w := s.walk(files)
	defer w.mu.Unlock()
	var all, start []int32
	for _, f := range files {
		all = append(all, w.from(f)...)
	}
	here := w.used(all)
	id, ok := w.ids[dir]
	if !ok || !here[id] {
		return nil
	}
	users := w.users(id)
	uses := func(f string) bool {
		return slices.ContainsFunc(w.from(f), func(m int32) bool { return users[m] })
	}
	for m, ok := range users {
		if ok && here[m] {
			start = append(start, int32(m))
		}
	}
	for _, f := range files {
		if uses(f) {
			start = append(start, w.from(f)...)
		}
	}
	return w.among(files, w.used(start), uses)
}

// Parts keeps the files that one of them leads to, itself included.
func (s *state) Parts(files []string, path string) []string {
	w := s.walk([]string{path})
	defer w.mu.Unlock()
	return w.among(files, w.used(w.from(path)), func(f string) bool { return f == path })
}

// Indexed reports whether Index has nothing to do for these roots.
func (s *state) Indexed(roots []string) bool {
	x := s.links.whole.Load()
	return x != nil && slices.Equal(x.roots, roots) && slices.Contains(s.tree.listed(), x)
}

// Shares reports whether what Index does for one snapshot is of use to the other.
func (s *state) Shares(o *Snapshot) bool { return s.tree == o.tree && s.links == o.links }

// Index finds out beforehand what is needed to answer about the files below roots. It asks
// now and then whether to go on, which may take a while to be answered.
func (s *state) Index(roots []string, goOn func() bool) {
	x := s.tree.table(roots)
	if s.tree.whole(x, goOn) == nil || s.links.whole.Load() == x {
		return
	}
	var aside *state
	for files := range slices.Chunk(x.files.v.paths, 256) {
		if !goOn() {
			return
		}
		func() {
			w := &walk{links: s.links, s: s, aside: aside}
			w.mu.Lock()
			defer w.mu.Unlock()
			w.add(files)
			aside = w.aside
		}()
	}
	s.links.whole.Store(x)
}

// installed lists the folders of the modules that were missing and are there now.
func (l *links) installed() (dirs []string) {
	l.missing.Range(func(dir, _ any) bool {
		if exists(dir.(string)) {
			dirs = append(dirs, dir.(string))
		}
		return true
	})
	return dirs
}
