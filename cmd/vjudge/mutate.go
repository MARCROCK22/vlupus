package main

import (
	"cmp"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// mutant is a change in a function that should make it wrong.
type mutant struct {
	kind  string // what it does, and to what
	where syntax.Span
	text  string // what is there instead
}

// clone is a copy of a function, with another name and some mutants.
type clone struct {
	path string
	fn   *syntax.FnDecl
	list []mutant
	id   int  // of those of the file
	hush bool // V does not check it, because it is generic and nobody calls it

	text  string
	marks []mark // by position
	from  int    // where it is in the file with all of them
	lines map[int]*line
}

// mark is where a copy differs from the function.
type mark struct {
	at, end int // in the text of the copy
	was     syntax.Span
	mutant  *mutant // nil for the name
}

// line is what is said about a line of a copy.
type line struct {
	errors, others []said
	ours           []sema.Diag
}

// program is some files that V compiles together.
type program struct {
	key    string // a file, or the folder of a module
	target project.Target
	paths  []string
	size   int
}

const (
	apart = 40      // lines between two mutants of the same copy
	small = 1 << 16 // bytes of a program that is not worth sharing out
)

// batchLines is how many lines of copies V gets at once.
var batchLines = 40000

// mutations breaks the functions of every file, in copies of them that are added to the
// file, and compares what is said about each.
func mutations(c *corpus, r *report) error {
	cfg := project.Detect(c.root)
	s := cache.New(cfg)
	by := map[string]*program{}
	for _, path := range c.all {
		_, pkg, _ := s.PackageOf(path)
		if pkg == nil {
			continue
		}
		t := cfg.Target.For(filepath.Base(path))
		k := fmt.Sprint(c.rel(pkg.Key), t)
		if by[k] == nil {
			by[k] = &program{key: pkg.Key, target: t}
		}
		by[k].paths = append(by[k].paths, path)
		by[k].size += s.File(path).Len()
	}
	var names []string
	for k, p := range by {
		if p.size > small || c.mine(k) {
			names = append(names, k)
		}
	}
	slices.SortFunc(names, func(a, b string) int { return cmp.Or(cmp.Compare(hash(a), hash(b)), cmp.Compare(a, b)) })
	work := make(chan func(v *workshop))
	var wg sync.WaitGroup
	shops := make([]*workshop, runtime.GOMAXPROCS(0))
	var failed error
	cache.Parallel(len(shops), func(i int) {
		v, err := newWorkshop(c.root, i)
		if err != nil {
			failed = err
		}
		shops[i] = v
	})
	if failed != nil {
		return failed
	}
	for _, v := range shops {
		wg.Go(func() {
			for f := range work {
				f(v)
			}
		})
	}
	for _, k := range names {
		p := by[k]
		for i, b := range p.batches(c, r, s) {
			if p.size > small && !c.mine(fmt.Sprint(k, i)) {
				continue
			}
			count, lines := 0, 0
			for _, m := range b {
				count += len(m.list)
				lines += strings.Count(m.text, "\n")
			}
			if time.Now().After(c.until) {
				r.skip("mutants that there was no time for", count)
				r.skip("lines that there was no time for", lines)
				continue
			}
			r.ok("mutants", count)
			r.ok("lines of mutants", lines)
			work <- func(v *workshop) { p.batch(c, r, s, v, b) }
		}
	}
	close(work)
	wg.Wait()
	return nil
}

// batches makes the copies of the functions of a program, some for each time that V reads it.
func (p *program) batches(c *corpus, r *report, s *cache.Snapshot) (out [][]*clone) {
	lines := batchLines
	for _, path := range p.paths {
		in := s.Check(path)
		if in.Silent() {
			r.skip("files that vlupus says nothing about", 1)
			continue
		}
		n := 0
		for _, d := range in.Unit.File.Decls {
			d, ok := d.(*syntax.FnDecl)
			if !ok || d.Body == nil || d.Body.RBrace < 0 || d.Lang != "" || d.Comptime {
				continue
			}
			list := mutants(in, d)
			head := 0 // those before the body, that change what it means
			for head < len(list) && list[head].where.P <= d.Body.P {
				head++
			}
			long := strings.Count(d.Text(in.Unit.File.Src), "\n") + 2
			copies := (len(list) - head + long/apart) / (1 + long/apart)
			for i := -min(head, 1); i < copies; i++ {
				m := &clone{path: path, fn: d}
				if i < 0 {
					m.list = list[:head]
				} else {
					for j := head + i; j < len(list); j += copies {
						m.list = append(m.list, list[j])
					}
				}
				m.id = n
				n++
				m.write(in.Unit.File.Src)
				if lines+long > batchLines {
					out, lines = append(out, nil), 0
				}
				lines += long
				out[len(out)-1] = append(out[len(out)-1], m)
			}
		}
	}
	return out
}

// write makes the text of the copy.
func (m *clone) write(src string) {
	d := m.fn
	title := edit{d.Name.Span, m.name(), nil}
	if d.Name.Name == "main" && d.Receiver == nil { // the only one that can propagate errors without saying so
		title.at.E = d.Sig.E
		title.text += "() !"
	}
	m.hush = len(d.TypeParams) > 0 || d.Receiver != nil && isGeneric(d.Receiver.Type)
	edits := []edit{title}
	for i := range m.list {
		edits = append(edits, edit{m.list[i].where, m.list[i].text, &m.list[i]})
	}
	slices.SortStableFunc(edits, func(a, b edit) int { return cmp.Or(cmp.Compare(a.at.P, b.at.P), cmp.Compare(a.at.E, b.at.E)) })
	var b strings.Builder
	for _, a := range d.Attrs {
		if t := a.Text(src); strings.Contains(t, "noreturn") || strings.Contains(t, "unsafe") {
			b.WriteString(t + "\n")
		}
	}
	from := d.Sig.P
	for _, e := range edits {
		if e.at.P < from { // inside of what another one changes
			continue
		}
		b.WriteString(src[from:e.at.P])
		at := b.Len()
		b.WriteString(e.text)
		m.marks = append(m.marks, mark{at, b.Len(), e.at, e.by})
		from = e.at.E
	}
	b.WriteString(src[from:d.E])
	m.text = b.String()
}

func (m *clone) name() string {
	name := strings.TrimPrefix(m.fn.Name.Name, "@")
	if !isLetter(name[0]) {
		name = "operator"
	}
	return fmt.Sprintf("%s_zz%d", name, m.id)
}

type edit struct {
	at   syntax.Span
	text string
	by   *mutant
}

func isGeneric(t syntax.Expr) bool {
	switch t := t.(type) {
	case *syntax.PrefixType:
		return isGeneric(t.X)
	case *syntax.Index:
		return true
	}
	return false
}

func isLetter(b byte) bool { return b == '_' || b == '@' || b|0x20 >= 'a' && b|0x20 <= 'z' }

// original returns the place in the file of a place in the copy.
func (m *clone) original(off int) int {
	at := int(m.fn.Sig.P)
	for _, k := range m.marks {
		if off < k.at {
			return max(at, int(k.was.P)-(k.at-off))
		} else if off < k.end {
			return int(k.was.P)
		}
		at = int(k.was.E) + off - k.end
	}
	return min(at, int(m.fn.E))
}

// blame returns the mutant that most likely makes a line wrong, and whether it is there.
func (m *clone) blame(line int) (*mutant, bool) {
	var best *mutant
	near := 0
	for _, k := range m.marks {
		if k.mutant == nil {
			continue
		}
		first := strings.Count(m.text[:k.at], "\n")
		last := first + strings.Count(m.text[k.at:k.end], "\n")
		if first <= line && line <= last {
			return k.mutant, true
		}
		if by := min(abs(first-line), abs(last-line)); best == nil || by < near {
			best, near = k.mutant, by
		}
	}
	return best, false
}

// batch lets V and vlupus read some clones at once.
func (p *program) batch(c *corpus, r *report, s *cache.Snapshot, v *workshop, clones []*clone) {
	texts := map[string]string{}
	for first := true; len(clones) > 0; first = false {
		clear(texts)
		bodies := map[string]*strings.Builder{}
		for _, m := range clones {
			b := bodies[m.path]
			if b == nil {
				b = &strings.Builder{}
				b.WriteString(based(s, m.path))
				bodies[m.path] = b
			}
			m.from = b.Len()
			b.WriteString(m.text + "\n\n")
		}
		for path, b := range bodies {
			texts[path] = b.String()
		}
		says, err := v.check(p, texts, vflags(s.File(p.paths[0]).Text()))
		if err != nil {
			r.bad("cannot be judged", c.rel(p.key), "%v", err)
			return
		}
		r.ok("tenths of a second of V", int(says.took.Seconds()*10+0.5))
		r.ok("runs of V", 1)
		if says.late {
			r.bad("V takes too long", c.rel(p.key), "%d copies", len(clones))
			return
		}
		if says.loose != "" {
			r.bad("V says more", c.rel(p.key), "%.500s", says.loose)
		}
		now := s.WithEdits(texts)
		for path := range texts {
			var own []*clone
			for _, m := range clones {
				if m.path == path {
					m.lines = map[int]*line{}
					own = append(own, m)
				}
			}
			collect(c, r, now, path, own, says)
			if first {
				typed(c, r, s, now, path, own)
			}
		}
		// What V finds first may hide the rest, so it is asked again about the ones it
		// said nothing about.
		var again []*clone
		for _, m := range clones {
			if m.compare(c, r, s) || m.hush {
				r.ok("clones", 1)
			} else {
				again = append(again, m)
			}
		}
		if len(again) == len(clones) {
			for _, m := range again {
				m.alone(c, r, s)
			}
			return
		}
		clones = again
	}
}

// based returns the text of a file that the copies are added to.
func based(s *cache.Snapshot, path string) string {
	return s.File(path).Text() + "\n\nstruct " + stranger(path) + " {}\n\n"
}

// stranger names a type of the file that nothing expects.
func stranger(path string) string {
	return fmt.Sprintf("Zz%d", hash(filepath.Base(path)))
}

// collect gives each copy what is said about it.
func collect(c *corpus, r *report, s *cache.Snapshot, path string, own []*clone, says verdict) {
	l := s.File(path).Lines()
	at := func(off int) *line {
		i, there := slices.BinarySearchFunc(own, off, func(m *clone, off int) int { return cmp.Compare(m.from, off) })
		if !there {
			i--
		}
		if i < 0 || off > own[i].from+len(own[i].text) {
			return nil
		}
		m := own[i]
		n := strings.Count(m.text[:off-m.from], "\n")
		if m.lines[n] == nil {
			m.lines[n] = &line{}
		}
		return m.lines[n]
	}
	for _, x := range says.list {
		if x.File != path {
			continue
		}
		if at := at(l.Offset(uint32(x.Line-1), 0) + x.Col - 1); at == nil {
			if x.Severity == "error" {
				r.bad("V does not accept the program: "+general(x.Message), fmt.Sprintf("%s:%d:%d", c.rel(path), x.Line, x.Col), "%s", x.Message)
			}
		} else if x.Severity == "error" {
			at.errors = append(at.errors, x)
		} else {
			at.others = append(at.others, x)
		}
	}
	for _, d := range ide.Diagnostics(s, path) {
		if at := at(d.Span.Pos()); at != nil {
			at.ours = append(at.ours, d)
		}
	}
}

// compare tells what is right and wrong about a copy, unless V says nothing about it.
func (m *clone) compare(c *corpus, r *report, s *cache.Snapshot) bool {
	if !slices.ContainsFunc(slices.Collect(maps.Values(m.lines)), func(x *line) bool { return len(x.errors) > 0 }) {
		return false
	}
	first := ""
	for n, x := range m.lines {
		by, here := m.blame(n)
		kind := by.kind
		if !here {
			kind += ", elsewhere"
		}
		for i, e := range x.errors {
			first = fmt.Sprintf("%s:%d %s", first, n, e.Message)
			if slices.ContainsFunc(x.errors[:i], func(o said) bool { return o.Message == e.Message }) {
				continue
			}
			if len(x.ours) > 0 {
				r.ok("errors reported: "+by.kind, 1)
			} else {
				r.miss("missed: "+kind+": "+general(e.Message), m.place(c, s, n, e.Col-1), "%s", e.Message)
			}
		}
	}
	for n, x := range m.lines {
		by, here := m.blame(n)
		kind := by.kind
		if !here {
			kind += ", elsewhere"
		}
		for _, d := range x.ours {
			if len(x.errors) > 0 || d.Severity != sema.Error && len(x.others) > 0 {
				r.ok("reports about mutants that V agrees with", 1)
			} else {
				r.bad("false: "+kind+": "+d.Code+": "+general(d.Msg), m.place(c, s, n, 0), "%s. V says %.200s", d.Msg, first)
			}
		}
	}
	return true
}

// alone is compare for a copy that V accepts.
func (m *clone) alone(c *corpus, r *report, s *cache.Snapshot) {
	said := false
	for n, x := range m.lines {
		by, _ := m.blame(n)
		for _, d := range x.ours {
			if d.Severity != sema.Error && len(x.others) > 0 {
				continue
			}
			said = true
			r.bad("V accepts: "+by.kind+": "+d.Code+": "+general(d.Msg), m.place(c, s, n, 0), "%s", d.Msg)
		}
	}
	if !said {
		r.ok("clones that both accept", 1)
	}
}

func (m *clone) place(c *corpus, s *cache.Snapshot, line, col int) string {
	off := 0
	for range line {
		off += strings.IndexByte(m.text[off:], '\n') + 1
	}
	return place(c, m.path, s.File(m.path).Lines(), m.original(min(off+col, len(m.text))))
}

// workshop is a copy of the code of V where files are changed.
type workshop struct {
	compiler
	from string
}

func newWorkshop(root string, n int) (*workshop, error) {
	to := filepath.Join(filepath.Dir(root), fmt.Sprintf("workshop%d", n))
	err := filepath.WalkDir(root, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(root, p)
		if d.IsDir() {
			return os.MkdirAll(filepath.Join(to, rel), 0o755)
		}
		return os.Link(p, filepath.Join(to, rel))
	})
	return &workshop{compiler{to}, root}, err
}

// check lets V check a program with some other texts.
func (w *workshop) check(p *program, texts map[string]string, flags []string) (verdict, error) {
	move := func(path, from, to string) string {
		if rel, err := filepath.Rel(from, path); err == nil && !strings.HasPrefix(rel, "..") {
			return filepath.Join(to, rel)
		}
		return path
	}
	for path, text := range texts {
		there := move(path, w.from, w.root)
		if err := os.Remove(there); err != nil {
			return verdict{}, err
		}
		if err := os.WriteFile(there, []byte(text), 0o644); err != nil {
			return verdict{}, err
		}
	}
	v := w.compiler.check(p.target, move(p.key, w.from, w.root), flags...)
	for i := range v.list {
		v.list[i].File = move(v.list[i].File, w.root, w.from)
	}
	for path := range texts {
		there := move(path, w.from, w.root)
		if err := cmp.Or(os.Remove(there), os.Link(path, there)); err != nil {
			return v, err
		}
	}
	return v, nil
}
