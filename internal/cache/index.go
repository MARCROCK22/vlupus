package cache

import (
	"cmp"
	"context"
	"maps"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"unicode/utf8"
	"unsafe"

	"github.com/MARCROCK22/vlupus/internal/project"
)

// tree is what was read of the files on the disk to answer about whole projects.
// Snapshots share it until files appear or disappear.
type tree struct {
	mu     sync.Mutex
	tables []*table
	loose  map[string]*Outline // of the files that are in no table, only what they import
	full   bool                // a table has all its outlines
	// before is what was known until files appeared or disappeared. It is right about
	// those that are as they were, but for the ones to distrust.
	before   *tree
	distrust map[string]bool
}

// table has the files below some folders.
type table struct {
	roots []string
	files lazy[*rows]
	all   lazy[*merged]
}

type rows struct {
	paths    []string // in order
	outlines []atomic.Pointer[Outline]
}

// merged has all the outlines of a table, whose parts are next to each other.
type merged struct {
	files   []Outline
	starts  []int32  // which is the first declaration of each file, and how many there are
	letters []uint32 // those of the name of each declaration
}

// next returns the tree for when files appear or disappear.
func (t *tree) next(distrust map[string]bool) *tree {
	t.mu.Lock()
	defer t.mu.Unlock()
	n := &tree{before: t, distrust: distrust}
	if !t.full {
		n.distrust = maps.Clone(t.distrust)
		if n.distrust == nil {
			n.distrust = map[string]bool{}
		}
		maps.Copy(n.distrust, distrust)
		if t.before != nil {
			n.before = t.before
		}
	}
	return n
}

// table returns that of the files below roots.
func (t *tree) table(roots []string) *table {
	t.mu.Lock()
	i := slices.IndexFunc(t.tables, func(x *table) bool { return slices.Equal(x.roots, roots) })
	if i < 0 {
		i = len(t.tables)
		t.tables = append(t.tables, &table{roots: slices.Clone(roots)})
	}
	x := t.tables[i]
	t.mu.Unlock()
	x.files.get(func() *rows {
		paths := project.Sources(roots)
		return &rows{paths, make([]atomic.Pointer[Outline], len(paths))}
	})
	return x
}

func (t *tree) listed() (list []*table) {
	t.mu.Lock()
	defer t.mu.Unlock()
	for _, x := range t.tables {
		if x.files.done.Load() {
			list = append(list, x)
		}
	}
	return list
}

// row returns the outline of a file that is in a table, if it was read.
func (t *tree) row(path string) (o *Outline, listed bool) {
	for _, x := range t.listed() {
		if i, ok := slices.BinarySearch(x.files.v.paths, path); ok {
			listed = true
			if o := x.files.v.outlines[i].Load(); o != nil {
				return o, true
			}
		}
	}
	return nil, listed
}

// known returns what was read of a file, nil if nothing was.
func (t *tree) known(path string) *Outline {
	if o, _ := t.row(path); o != nil {
		return o
	}
	t.mu.Lock()
	defer t.mu.Unlock()
	return t.loose[path]
}

// read returns the outline of a file of a table.
func (t *tree) read(path string) *Outline {
	if o, _ := t.row(path); o != nil { // of another table
		return o
	}
	t.mu.Lock()
	before := t.before
	t.mu.Unlock()
	if before != nil && !t.distrust[path] {
		if o, _ := before.row(path); o != nil && o.current(path) {
			return o
		}
	}
	return readOutline(path)
}

// imports returns what a file on the disk imports.
func (t *tree) imports(path string) []string {
	o, listed := t.row(path)
	t.mu.Lock()
	if o == nil {
		o = t.loose[path]
	}
	before := t.before
	t.mu.Unlock()
	if o != nil {
		return o.Imports
	}
	if listed {
		o = t.read(path)
		for _, x := range t.listed() {
			if i, ok := slices.BinarySearch(x.files.v.paths, path); ok {
				x.files.v.outlines[i].CompareAndSwap(nil, o)
			}
		}
		return o.Imports
	}
	if before != nil && !t.distrust[path] {
		if o = before.known(path); o != nil && !o.current(path) {
			o = nil
		}
	}
	if o == nil {
		o = readImports(path)
	} else { // without what else the other has
		o = &Outline{stamp: o.stamp, Imports: slices.Clone(o.Imports)}
	}
	t.mu.Lock()
	defer t.mu.Unlock()
	if t.loose == nil {
		t.loose = map[string]*Outline{}
	}
	t.loose[path] = o
	return o.Imports
}

// whole returns the outlines of all the files of a table, nil if goOn says that they are
// not needed any more.
func (t *tree) whole(x *table, goOn func() bool) *merged {
	if x.all.done.Load() {
		return x.all.v
	}
	r := x.files.v
	var stop atomic.Bool
	Parallel(len(r.paths), func(i int) {
		if r.outlines[i].Load() != nil || stop.Load() {
			return
		}
		if !goOn() {
			stop.Store(true)
			return
		}
		r.outlines[i].CompareAndSwap(nil, t.read(r.paths[i]))
	})
	if stop.Load() {
		return nil
	}
	m := x.all.get(r.merge)
	t.mu.Lock()
	defer t.mu.Unlock()
	t.full = true
	if t.before != nil {
		t.before = &tree{loose: t.before.loose}
	}
	return m
}

// merge puts the outlines together, which then take less memory.
func (r *rows) merge() *merged {
	var names, decls, words, imports int
	for i := range r.outlines {
		o := r.outlines[i].Load()
		names += int(o.decls[len(o.decls)-1].name - o.decls[0].name)
		decls += len(o.decls) - 1
		words += len(o.words)
		imports += len(o.Imports)
	}
	m := &merged{make([]Outline, len(r.paths)), make([]int32, len(r.paths)+1), make([]uint32, 0, decls)}
	var allNames strings.Builder
	allNames.Grow(names)
	allDecls := make([]declared, 0, decls+1)
	allWords := make([]uint32, 0, words)
	allImports := make([]string, 0, imports)
	for i := range r.outlines {
		o := r.outlines[i].Load()
		m.starts[i] = int32(len(allDecls))
		by := uint32(allNames.Len()) - o.decls[0].name
		allNames.WriteString(o.names[o.decls[0].name:o.decls[len(o.decls)-1].name])
		for j, d := range o.decls[:len(o.decls)-1] {
			d.name += by
			allDecls = append(allDecls, d)
			m.letters = append(m.letters, Letters(o.name(j)))
		}
		w, im := len(allWords), len(allImports)
		allWords = append(allWords, o.words...)
		allImports = append(allImports, o.Imports...)
		m.files[i] = Outline{stamp: o.stamp, Module: o.Module, words: allWords[w:len(allWords):len(allWords)], Imports: allImports[im:len(allImports):len(allImports)]}
	}
	m.starts[len(r.paths)] = int32(len(allDecls))
	allDecls = append(allDecls, declared{name: uint32(allNames.Len())})
	for i := range m.files {
		m.files[i].names = allNames.String()
		m.files[i].decls = allDecls[m.starts[i] : m.starts[i+1]+1 : m.starts[i+1]+1]
		r.outlines[i].Store(&m.files[i])
	}
	return m
}

// outdated reports whether a file is on the disk and not in the tables, or the other way
// around.
func (t *tree) outdated(path string) bool {
	if ext := filepath.Ext(path); ext != ".v" && ext != ".vsh" {
		return false
	}
	t.mu.Lock()
	tables := slices.Clone(t.tables)
	t.mu.Unlock()
	there := exists(path)
	for _, x := range tables {
		if !slices.ContainsFunc(x.roots, func(root string) bool { return project.Within(path, root) && !skipped(path, root) }) {
			continue
		}
		if !x.files.done.Load() { // it may have been listed before the change
			return true
		}
		if _, listed := slices.BinarySearch(x.files.v.paths, path); listed != there {
			return true
		}
	}
	return false
}

// skipped reports whether a file is in one of the folders below root that have no code of
// the project.
func skipped(path, root string) bool {
	rel := strings.TrimPrefix(filepath.Dir(path)[min(len(root), len(filepath.Dir(path))):], string(filepath.Separator))
	return rel != "" && slices.ContainsFunc(strings.Split(rel, string(filepath.Separator)), project.SkipDir)
}

// tooMany is how many files may be apart from the tables before these are made again.
const tooMany = 100

// touched notes that some files may not be as they were read from the disk.
func (s *state) touched(paths ...string) {
	s.changed = maps.Clone(s.changed)
	if s.changed == nil {
		s.changed = map[string]bool{}
	}
	for _, p := range paths {
		if IsSource(p) {
			s.changed[p] = true
		}
	}
}

// relist forgets which files are on the disk.
func (s *state) relist() {
	s.tree, s.links, s.changed = s.tree.next(s.changed), newLinks(), nil
}

// own returns the files that are not as they were read for the tables: the editor has them
// open, or they changed.
func (s *state) own() (paths []string) {
	for _, f := range s.openFiles() {
		paths = append(paths, f.Path)
	}
	for path := range s.changed {
		if f := s.File(path); f == nil || !f.Open {
			paths = append(paths, path)
		}
	}
	return paths
}

// apart returns those of the files below roots that the table cannot answer about, and
// their numbers in it.
func (s *Snapshot) apart(x *table) (files []*File, skip map[int]bool) {
	skip = map[int]bool{}
	for _, path := range s.own() {
		i, listed := slices.BinarySearch(x.files.v.paths, path)
		if listed {
			skip[i] = true
		}
		f := s.File(path)
		if f != nil && (listed || f.Open && slices.ContainsFunc(x.roots, func(r string) bool { return project.Within(path, r) })) {
			files = append(files, f)
		}
	}
	return files, skip
}

// Sources lists the V files below the given directories, unsaved ones included.
func (s *Snapshot) Sources(roots []string) []string {
	x := s.tree.table(roots)
	files := slices.Clone(x.files.v.paths)
	apart, _ := s.apart(x)
	for _, f := range apart {
		if i, found := slices.BinarySearch(files, f.Path); !found {
			files = slices.Insert(files, i, f.Path)
		}
	}
	return files
}

// Imports lists what a file imports, as it is written.
func (s *state) Imports(path string) []string {
	s.mu.Lock()
	f := s.files[path]
	s.mu.Unlock()
	if f == nil && s.changed[path] {
		f = s.File(path)
	}
	if f != nil && (f.Open || s.changed[path]) {
		return f.Outline().Imports
	}
	return s.tree.imports(path)
}

// Mentions reports whether a name appears in a text as a whole word.
func Mentions(src, name string) bool {
	if name == "" {
		return false
	}
	for at := 0; ; {
		i := strings.Index(src[at:], name)
		if i < 0 {
			return false
		}
		from, to := at+i, at+i+len(name)
		if !isWord(name[0]) || (from == 0 || !isWord(src[from-1])) && (to == len(src) || !isWord(src[to])) {
			return true
		}
		at = to
	}
}

// Naming lists the files below roots with one of some names in their text, and those of
// more that have one.
func (s *Snapshot) Naming(ctx context.Context, roots, more []string, names ...string) []string {
	x := s.tree.table(roots)
	apart, skip := s.apart(x)
	var hashes []uint32
	hashed := true
	for _, name := range names {
		h, ok := hashOf(name)
		hashes, hashed = append(hashes, h), hashed && ok
	}
	mentions := func(src string) bool {
		return slices.ContainsFunc(names, func(name string) bool { return Mentions(src, name) })
	}
	r := x.files.v
	const part = 512 // files at a time
	found := make([][]string, (len(r.paths)+part-1)/part)
	Parallel(len(found), func(k int) {
		var text []byte
		for i := k * part; i < min((k+1)*part, len(r.paths)) && ctx.Err() == nil; i++ {
			ok := false
			if o := r.outlines[i].Load(); o != nil && hashed {
				for _, h := range hashes {
					ok = ok || o.has(h)
				}
			} else if !skip[i] {
				text, _, _ = load(r.paths[i], text)
				ok = mentions(unsafe.String(unsafe.SliceData(text), len(text)))
			}
			if ok && !skip[i] {
				found[k] = append(found[k], r.paths[i])
			}
		}
	})
	out := slices.Concat(found...)
	for _, f := range apart {
		if mentions(f.Text()) {
			out = append(out, f.Path)
		}
	}
	for _, path := range more {
		if _, listed := slices.BinarySearch(r.paths, path); listed || slices.ContainsFunc(apart, func(f *File) bool { return f.Path == path }) {
			continue
		}
		if f := s.File(path); f != nil && mentions(f.Text()) {
			out = append(out, path)
		}
	}
	slices.Sort(out)
	return slices.Compact(out)
}

// Letters returns a set of the characters of a name, whatever their case. What contains a
// name, or its letters in order, has all of them. The set of a name that is not ASCII has
// them all.
func Letters(name string) (set uint32) {
	for i := range len(name) {
		switch c := name[i]; {
		case c|0x20 >= 'a' && c|0x20 <= 'z':
			set |= 1 << (c | 0x20 - 'a')
		case c >= utf8.RuneSelf:
			return ^uint32(0)
		case c >= '0' && c <= '9':
			set |= 1 << 26
		case c == '_':
			set |= 1 << 27
		case c == '.':
			set |= 1 << 28
		default:
			set |= 1 << 29
		}
	}
	return set
}

// Found is a declaration with the file that has it.
type Found struct {
	Path, Module string
	Decl
}

// hit is a declaration that may be among the first ones.
type hit struct {
	rank int
	name string
	path string
	o    *Outline
	decl int
	f    *File // nil if the outline is as the file is now
}

func byRank(a, b hit) int {
	return cmp.Or(a.rank-b.rank, len(a.name)-len(b.name), strings.Compare(a.name, b.name), strings.Compare(a.path, b.path), a.decl-b.decl)
}

// first keeps the first hits of all those that are added.
type first struct {
	most int
	hits []hit // no more than twice as many
	last *hit  // those after it are too many
}

func (f *first) add(h hit) {
	if f.last != nil && byRank(h, *f.last) > 0 {
		return
	}
	if f.hits = append(f.hits, h); len(f.hits) == 2*f.most {
		f.cut()
	}
}

func (f *first) cut() {
	slices.SortFunc(f.hits, byRank)
	if len(f.hits) >= f.most {
		f.hits = f.hits[:f.most]
		last := f.hits[f.most-1]
		f.last = &last
	}
}

// Find returns the first declarations of the files below roots, by the rank that a
// function gives to their names. Those of the same go by length, by name and by place. All
// that the function accepts must have the letters of the set.
func (s *Snapshot) Find(ctx context.Context, roots []string, letters uint32, most int, rank func(name string) (int, bool)) []Found {
	x := s.tree.table(roots)
	apart, skip := s.apart(x)
	m := s.tree.whole(x, func() bool { return ctx.Err() == nil })
	if m == nil {
		return nil
	}
	const part = 1 << 13 // declarations at a time, more or less
	parts := len(m.letters)/part + 1
	found := make([]first, parts+1)
	Parallel(parts, func(k int) {
		list := &found[k]
		list.most = most
		for i := len(m.files) * k / parts; i < len(m.files)*(k+1)/parts; i++ {
			o := &m.files[i]
			for j, set := range m.letters[m.starts[i]:m.starts[i+1]] {
				if set&letters != letters {
					continue
				}
				name := o.name(j)
				if n, ok := rank(name); ok && !skip[i] {
					list.add(hit{n, name, x.files.v.paths[i], o, j, nil})
				}
			}
		}
	})
	all := first{most: most}
	for _, f := range apart {
		o := f.Outline()
		for j := range len(o.decls) - 1 {
			if n, ok := rank(o.name(j)); ok {
				all.add(hit{n, o.name(j), f.Path, o, j, f})
			}
		}
	}
	for _, list := range found {
		for _, h := range list.hits {
			all.add(h)
		}
	}
	all.cut()
	out := make([]Found, len(all.hits))
	for i, h := range all.hits {
		out[i] = Found{h.path, h.o.Module, h.o.decl(h.decl)}
		if h.f != nil {
			h.f.move(&out[i].Decl)
		}
	}
	return out
}

// move puts a declaration of the outline where it is now.
func (f *File) move(d *Decl) {
	if f.base == nil {
		return
	}
	was, is := f.base.Lines(), f.Lines()
	at := func(line, col *uint32) {
		*line, *col = is.Position(int(f.now(int32(was.Offset(*line, *col)))))
	}
	at(&d.Line, &d.Col)
	at(&d.EndLine, &d.EndCol)
}
