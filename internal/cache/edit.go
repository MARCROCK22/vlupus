package cache

import (
	"maps"
	"slices"
	"strings"
	"sync/atomic"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// Snapshot is the state of all files at one moment. It is safe for concurrent use.
//
// Most edits happen inside of a function, and no other code depends on what is there.
// Such an edit keeps the state as it was, and only the function is analyzed again. The
// places in what is known about the file are then those of the text that it was
// analyzed with: Look and Here go from one text to the other. Whatever has to look at
// all of the files as they are now begins with Exact.
type Snapshot struct {
	*state
	edited map[string]*File // those whose functions have changed since the state was made
	exact  *lazy[*Snapshot]
}

// again is a function that has been written again.
type again struct {
	was  *syntax.FnDecl // in the base of the file
	now  syntax.Span    // where it is in the text
	unit *sema.Unit     // nothing else than it
	// lines are those of the function.
	lines *text.Lines
	info  *lazy[*sema.Info]
}

// at returns where the function is in its unit.
func (a *again) at() syntax.Span { return a.unit.File.Decls[0].(*syntax.FnDecl).Span }

// maxAgain is how many functions of a file can be apart from it. It takes longer to find
// a place when there are more.
const maxAgain = 64

// New returns a snapshot with no open files.
func New(cfg project.Config) *Snapshot { return newState(cfg).snapshot() }

func (s *state) snapshot() *Snapshot { return &Snapshot{state: s} }

// Exact returns the same snapshot with nothing apart: every file and all that is known
// about it is as in the text of now.
func (s *Snapshot) Exact() *Snapshot {
	if len(s.edited) == 0 {
		return s
	}
	return s.exact.get(func() *Snapshot { return s.without("").snapshot() })
}

// without returns the state with all that has been edited, except for one file.
func (s *Snapshot) without(path string) *state {
	st := s.state
	for p, f := range s.edited {
		if p != path {
			st = st.withOpen(f.whole())
		}
	}
	return st
}

// WithOpen returns the snapshot after the editor opened or changed a file.
func (s *Snapshot) WithOpen(path, src string, version int32) *Snapshot {
	return s.without(path).withOpen(&File{Path: path, src: src, Version: version}).snapshot()
}

// WithEdited returns the snapshot after an edit of an open file, which is f now.
func (s *Snapshot) WithEdited(f *File, version int32) *Snapshot {
	f.Version = version
	if f.base == nil || f.base != s.state.File(f.Path) {
		return s.without(f.Path).withOpen(f.whole()).snapshot()
	}
	edited := maps.Clone(s.edited)
	if edited == nil {
		edited = map[string]*File{}
	}
	edited[f.Path] = f
	return &Snapshot{state: s.state, edited: edited, exact: &lazy[*Snapshot]{}}
}

// WithClosed returns the snapshot after the editor closed a file, which then has
// the contents on disk again.
func (s *Snapshot) WithClosed(path string) *Snapshot {
	return s.without(path).withClosed(path).snapshot()
}

// WithEdits returns the snapshot as it would be with other contents in some files.
func (s *Snapshot) WithEdits(contents map[string]string) *Snapshot {
	return s.Exact().withEdits(contents).snapshot()
}

// WithDiskChanges returns the snapshot after files or directories changed outside
// the editor.
func (s *Snapshot) WithDiskChanges(paths []string) *Snapshot {
	// Nothing changes with an open file that was saved: the editor already gave its text.
	paths = slices.DeleteFunc(slices.Clone(paths), func(path string) bool {
		s.mu.Lock()
		f := s.files[path]
		s.mu.Unlock()
		return f != nil && f.Open && exists(path) != f.unsaved
	})
	if len(paths) == 0 {
		return s
	}
	return s.Exact().withDiskChanges(paths).snapshot()
}

// Aside returns the same snapshot for work that goes over much of a big project. What
// that finds out is not kept: the trees of all the files take a lot of memory.
func (s *Snapshot) Aside() *Snapshot { return s.Exact().aside().snapshot() }

// File returns a file, nil if it does not exist.
func (s *Snapshot) File(path string) *File {
	if f := s.edited[path]; f != nil {
		return f
	}
	return s.state.File(path)
}

// OpenFiles lists the files the editor has open.
func (s *Snapshot) OpenFiles() []*File {
	list := slices.Clone(s.openFiles())
	for i, f := range list {
		if now := s.edited[f.Path]; now != nil {
			list[i] = now
		}
	}
	return list
}

// Alike reports whether all that is known about a file is the same as in another
// snapshot.
func (s *Snapshot) Alike(o *Snapshot, path string) bool {
	return o != nil && s.state == o.state && s.edited[path] == o.edited[path] && s.sameUnused(o, path)
}

// Holds reports whether a file is as this snapshot has it in f.
func (s *Snapshot) Holds(f *File) bool {
	now := s.edited[f.Path]
	if now == nil {
		s.mu.Lock()
		now = s.files[f.Path]
		s.mu.Unlock()
	}
	return now == f || now != nil && now.Text() == f.Text()
}

// PackageOf returns the package a file is compiled in.
func (s *Snapshot) PackageOf(path string) (*sema.World, *sema.Package, *sema.Unit) {
	return s.Exact().packageOf(path)
}

// Check returns what is known about a file as it is now.
func (s *Snapshot) Check(path string) *sema.Info { return s.Exact().check(path) }

// About is Info.About for a file as it is now. The functions without the words are not even
// parsed.
func (s *Snapshot) About(path string, words []string, soft bool, within syntax.Span) (uses []sema.Use, wrong []sema.Diag) {
	if in := s.Exact().info(path); in != nil {
		return in.About(words, soft, within)
	}
	return nil, nil
}

// CheckFor is Check with t in place of the platform that the file has.
func (s *Snapshot) CheckFor(path string, t project.Target) *sema.Info {
	return s.Exact().checkFor(path, t)
}

// CheckOnce is Check for something that is not going to be asked again.
func (s *Snapshot) CheckOnce(path string) *sema.Info {
	st := s.Exact().state
	st.mu.Lock()
	e := st.infos[path]
	st.mu.Unlock()
	if e != nil {
		return st.check(path)
	}
	return filled(st.checkOnce(path))
}

// Look returns what is known about the code at off, and which place that is in it.
func (s *Snapshot) Look(path string, off int) (*sema.Info, int) {
	in := s.check(path)
	f := s.edited[path]
	if f == nil || in == nil {
		return in, off
	}
	for i := range slices.Backward(f.again) {
		a := &f.again[i]
		if off > int(a.now.E) {
			return in, off - int(a.now.E-a.was.E)
		} else if off >= int(a.now.P) {
			return a.check(in), off - int(a.now.P-a.at().P)
		}
	}
	return in, off
}

func (a *again) check(in *sema.Info) *sema.Info {
	return a.info.get(func() *sema.Info { return in.Again(a.was, a.unit) })
}

// Here returns where a stretch of a unit is now. ok is false if it is not there.
func (s *Snapshot) Here(u *sema.Unit, sp syntax.Span) (f *File, at syntax.Span, ok bool) {
	f = s.File(u.Path)
	if f == nil {
		return nil, sp, false
	}
	at, ok = f.here(u, sp)
	return f, at, ok && int(at.E) <= f.Len()
}

func (f *File) here(u *sema.Unit, sp syntax.Span) (at syntax.Span, ok bool) {
	if f.base == nil {
		return sp, true
	}
	if u == f.base.Unit() {
		return syntax.Span{P: f.now(sp.P), E: f.now(sp.E)}, true
	}
	for i := range f.again {
		if a := &f.again[i]; a.unit == u {
			by := a.now.P - a.at().P
			return syntax.Span{P: sp.P + by, E: sp.E + by}, true
		}
	}
	return sp, false
}

// now returns where a place of the base is.
func (f *File) now(off int32) int32 {
	for i := range slices.Backward(f.again) {
		a := &f.again[i]
		if off >= a.was.Body.RBrace {
			return off + a.now.E - a.was.E
		} else if off >= a.was.P {
			return min(off+a.now.P-a.was.P, a.now.E)
		}
	}
	return off
}

// Base returns the unit that has all the declarations of the file, and a function that
// tells where they are now, nil if they are where they say.
func (f *File) Base() (*sema.Unit, func(syntax.Span) syntax.Span) {
	if f.base == nil {
		return f.Unit(), nil
	}
	return f.base.Unit(), func(sp syntax.Span) syntax.Span { return syntax.Span{P: f.now(sp.P), E: f.now(sp.E)} }
}

// Names are the occurrences of names in a declaration, or in several.
type Names struct {
	Uses []sema.Use  // by position
	By   int32       // how far they are from where they say
	Text *text.Lines // where they say
	Kept *atomic.Value
}

// Uses calls yield with the names that a file has, by position. With a name, the
// declarations that cannot have it are left out.
func (s *Snapshot) Uses(path, name string, yield func(*Names)) {
	in := s.info(path)
	if in == nil {
		return
	}
	f := s.File(path)
	base, list := f, []*sema.Info(nil)
	if f.base != nil {
		base, list = f.base, f.checked(in)
	}
	i, by := 0, int32(0)
	in.Uses(list, name, func(a *sema.Info, uses []sema.Use, kept *atomic.Value) {
		if a != nil {
			at := &f.again[slices.Index(list, a)]
			yield(&Names{uses, at.now.P - at.at().P, at.lines, kept})
			return
		}
		for i < len(f.again) && len(uses) > 0 && f.again[i].was.P < uses[0].Span.P {
			by = f.again[i].now.E - f.again[i].was.E
			i++
		}
		yield(&Names{uses, by, base.Lines(), kept})
	})
}

func (f *File) checked(in *sema.Info) []*sema.Info {
	out := make([]*sema.Info, len(f.again))
	for i := range f.again {
		out[i] = f.again[i].check(in)
	}
	return out
}

// SyntaxErrors returns those of a file.
func (f *File) SyntaxErrors() []syntax.Error {
	if f.base == nil {
		return f.Unit().File.Errors()
	}
	var out []syntax.Error
	add := func(list []syntax.Error, by int32) {
		for _, e := range list {
			out = append(out, syntax.Error{Pos: e.Pos + by, End: e.End + by, Msg: e.Msg})
		}
	}
	rest, by := f.base.Unit().File.Errors(), int32(0)
	for i := range f.again {
		a := &f.again[i]
		first, _ := slices.BinarySearchFunc(rest, a.was.P, byPlace)
		next, _ := slices.BinarySearchFunc(rest, a.was.E, byPlace)
		add(rest[:first], by)
		add(a.unit.File.Errors(), a.now.P-a.at().P)
		rest, by = rest[next:], a.now.E-a.was.E
	}
	add(rest, by)
	return out
}

func byPlace(e syntax.Error, off int32) int { return int(e.Pos - off) }

// Problems returns what is wrong in a file, by position, besides its syntax.
func (s *Snapshot) Problems(path string) []sema.Diag {
	in := s.check(path)
	// Nothing is certain without builtin, which may go away while V is being updated.
	if in == nil || in.World.Builtin.Lookup("string") == nil {
		return nil
	}
	out := s.unused(path, in)
	if f := s.edited[path]; f != nil {
		in.Problems(f.checked(in), func(u *sema.Unit, d sema.Diag) {
			d.Span, _ = f.here(u, d.Span)
			out = append(out, d)
		})
	} else {
		in.Problems(nil, func(_ *sema.Unit, d sema.Diag) { out = append(out, d) })
	}
	slices.SortStableFunc(out, func(a, b sema.Diag) int { return int(a.Span.P - b.Span.P) })
	return out
}

// whole returns the file with nothing apart.
func (f *File) whole() *File {
	if f.base == nil {
		return f
	}
	return f.copied()
}

// join makes the text out of that of the base and those of the functions.
func (f *File) join() {
	var b strings.Builder
	b.Grow(f.Len())
	done := int32(0)
	for i := range f.again {
		a := &f.again[i]
		b.WriteString(f.base.src[done:a.was.P])
		b.WriteString(a.unit.File.Src)
		done = a.was.E
	}
	b.WriteString(f.base.src[done:])
	f.src = b.String()
}

// Len returns the length of the text.
func (f *File) Len() int {
	if f.base == nil {
		return len(f.src)
	}
	n := len(f.base.src)
	if len(f.again) > 0 {
		last := &f.again[len(f.again)-1]
		n += int(last.now.E - last.was.E)
	}
	return n
}

// patched returns the lines.
func (f *File) patched() *text.Lines {
	list := make([]text.Patch, len(f.again))
	for i := range f.again {
		a := &f.again[i]
		list[i] = text.Patch{From: int(a.was.P), To: int(a.was.E), Lines: a.lines}
	}
	return f.base.Lines().Patched(list)
}

// slice returns a part of the text.
func (f *File) slice(from, to int) string {
	if f.base == nil {
		return f.src[from:to]
	}
	next := f.Len() + 1 // where the function after from begins
	for i := range slices.Backward(f.again) {
		a := &f.again[i]
		if from > int(a.now.E) {
			break
		} else if from >= int(a.now.P) {
			if to <= int(a.now.E) {
				return a.unit.File.Src[from-int(a.now.P) : to-int(a.now.P)]
			}
			return f.Text()[from:to]
		}
		next = int(a.now.P)
	}
	if to > next {
		return f.Text()[from:to]
	}
	by := 0
	for i := range slices.Backward(f.again) {
		if a := &f.again[i]; from > int(a.now.E) {
			by = int(a.now.E - a.was.E)
			break
		}
	}
	return f.base.src[from-by : to-by]
}

// Edited returns the file after what is between from and to becomes added.
func (f *File) Edited(from, to int, added string) *File {
	old := f.slice(from, to)
	same := 0
	for same < min(len(old), len(added)) && old[same] == added[same] {
		same++
	}
	from, old, added = from+same, old[same:], added[same:]
	same = 0
	for same < min(len(old), len(added)) && old[len(old)-1-same] == added[len(added)-1-same] {
		same++
	}
	to, added = to-same, added[:len(added)-same]
	n := &File{Path: f.Path, Version: f.Version, Open: f.Open, unsaved: f.unsaved, base: f.base}
	if f.base == nil {
		n.base = f
	}
	if from == to && added == "" {
		n.again = f.again
		return n
	}
	if list, ok := f.rewrite(from, to, added); ok {
		n.again = list
		return n
	}
	return f.Replaced(from, to, added)
}

// Replaced is Edited without anything that is known of the file: only its text matters.
func (f *File) Replaced(from, to int, added string) *File {
	n := &File{Path: f.Path, Version: f.Version, Open: f.Open, unsaved: f.unsaved}
	was := f.Text()
	n.src = was[:from] + added + was[to:]
	if f.base == nil {
		n.index.Do(func() { n.lines = f.Lines().Edit(n.src, from, to, added) })
	}
	return n
}

// rewrite parses again the function that an edit is inside of, and returns all those
// that are apart then. It is false if the edit can matter to what is outside.
func (f *File) rewrite(from, to int, added string) ([]again, bool) {
	base := f.base
	if base == nil {
		base = f
	}
	unit := base.unit.Load()
	if unit == nil || !unit.Split() {
		return nil, false
	}
	// Which of the functions that are apart is it, or before which?
	i := 0
	for i < len(f.again) && int(f.again[i].now.E) < to {
		i++
	}
	var a again
	var was string // the text of the function
	next := i
	if i < len(f.again) && int(f.again[i].now.P) <= from {
		a = f.again[i]
		if from <= int(a.now.P+a.was.Body.P-a.was.P) || to >= int(a.now.E) {
			return nil, false
		}
		was = a.unit.File.Src
		next++
	} else {
		moved := int32(0)
		if i > 0 {
			before := &f.again[i-1]
			if int(before.now.E) > from {
				return nil, false
			}
			moved = before.now.E - before.was.E
		}
		if i < len(f.again) && int(f.again[i].now.P) <= to || len(f.again) == maxAgain {
			return nil, false
		}
		a.was = unit.File.Enclosing(from-int(moved), to-int(moved))
		if a.was == nil {
			return nil, false
		}
		a.now = syntax.Span{P: a.was.P + moved, E: a.was.E + moved}
		was = a.was.Text(base.src)
	}
	at := int(a.now.P)
	src := was[:from-at] + added + was[to-at:]
	tree := unit.File.Again(a.was, src)
	if tree == nil {
		return nil, false
	}
	by := int32(len(src) - len(was))
	a.now.E += by
	a.unit, a.info, a.lines = unit.Again(a.was, tree), &lazy[*sema.Info]{}, text.NewLines(src)
	list := slices.Concat(f.again[:i], []again{a}, f.again[next:])
	for j := i + 1; j < len(list); j++ {
		list[j].now.P += by
		list[j].now.E += by
	}
	return list, true
}
