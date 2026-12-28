package main

import (
	"cmp"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"regexp"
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
	about string // the name that V may talk about in other lines
	where syntax.Span
	text  string // what is there instead
}

// clone is a copy of a function, with another name and some mutants.
type clone struct {
	path string
	fn   *syntax.FnDecl
	id   int // of those of the program that are read together
	list []mutant

	text   string
	marks  []mark // by position
	from   int    // where it is in the file with all of them
	lines  map[int]*line
	broken bool // its syntax is wrong, which hides from V the rest of the program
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
	small = 1 << 16 // bytes of a program that is not worth sharing out
	batch = 100000  // lines of copies that V gets at once
)

// apart has the lines that there are between two mutants of the same copy, the first
// time and for those that are still in doubt. In the last one each has its own copy.
var apart = []int{10, 40, 160, 1 << 30}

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
		for i, b := range p.batches(r, s) {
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
			work <- func(v *workshop) { p.judge(c, r, s, v, b) }
		}
	}
	close(work)
	wg.Wait()
	return nil
}

// batches makes the copies of the functions of a program, some for each time that V reads it.
func (p *program) batches(r *report, s *cache.Snapshot) [][]*clone {
	var all []*clone
	for _, path := range p.paths {
		in := s.Check(path)
		if in.Silent() {
			r.skip("files that vlupus says nothing about", 1)
			continue
		}
		for _, d := range in.Unit.File.Decls {
			d, ok := d.(*syntax.FnDecl)
			if !ok || d.Body == nil || d.Body.RBrace < 0 || d.Lang != "" || d.Comptime {
				continue
			}
			list := mutants(in, d)
			if len(d.TypeParams) > 0 || d.Receiver != nil && isGeneric(d.Receiver.Type) {
				r.skip("mutants of generic functions, that V checks only if somebody calls them", len(list))
				continue
			}
			head := 0 // those before the body, that change what it means
			for head < len(list) && list[head].where.P <= d.Body.P {
				head++
			}
			all = append(all, copies(s, path, d, list[:head], apart[0])...)
			all = append(all, copies(s, path, d, list[head:], apart[0])...)
		}
	}
	return chunks(all)
}

// copies shares out some mutants of a function.
func copies(s *cache.Snapshot, path string, d *syntax.FnDecl, list []mutant, apart int) (out []*clone) {
	src := s.File(path).Text()
	long := strings.Count(d.Text(src), "\n") + 1
	n := (len(list) + long/apart) / (1 + long/apart)
	for i := range n {
		m := &clone{path: path, fn: d}
		for j := i; j < len(list); j += n {
			m.list = append(m.list, list[j])
		}
		m.write(src)
		out = append(out, m)
	}
	return out
}

// chunks divides some copies so that V does not get too much at once.
func chunks(all []*clone) (out [][]*clone) {
	lines := batch
	for _, m := range all {
		long := strings.Count(m.text, "\n") + 2
		if lines += long; lines > batch {
			out, lines = append(out, nil), long
		}
		out[len(out)-1] = append(out[len(out)-1], m)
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
	m.marks = nil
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
	m.broken = len(cache.NewFile(m.path, m.text).SyntaxErrors()) > 0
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

// judge lets V and vlupus read some copies at once, and again those in doubt.
func (p *program) judge(c *corpus, r *report, s *cache.Snapshot, v *workshop, all []*clone) {
	for turn := range apart {
		last := turn == len(apart)-1
		var again []*clone
		var ask func(some []*clone)
		ask = func(some []*clone) {
			if len(some) == 0 {
				return
			}
			checked, late := p.ask(c, r, s, v, some, turn == 0)
			if late && len(some) > 1 {
				ask(some[:len(some)/2])
				ask(some[len(some)/2:])
				return
			} else if late {
				r.bad("V takes too long", some[0].place(c, s, 0, 0), "%s", some[0].list[0].kind)
				return
			}
			var unheard []*clone
			for _, m := range some {
				if !checked && !m.wrong() {
					unheard = append(unheard, m)
				} else if left := m.compare(c, r, s, turn, last); len(left) > 0 {
					again = append(again, copies(s, m.path, m.fn, left, apart[turn+1])...)
				}
			}
			if len(unheard) < len(some) {
				for _, some := range unheard {
					some.broken = false // V does not say so
				}
				ask(unheard)
			} else {
				for _, m := range unheard {
					r.skip("mutants in programs that V does not check, without a reason", len(m.list))
				}
			}
		}
		for _, some := range chunks(all) {
			ask(slices.DeleteFunc(slices.Clone(some), func(m *clone) bool { return m.broken }))
			ask(slices.DeleteFunc(some, func(m *clone) bool { return !m.broken }))
		}
		all = again
	}
}

// ask lets V and vlupus read a program with some copies. checked tells whether V has got
// to what functions have inside, and late that it has not finished.
func (p *program) ask(c *corpus, r *report, s *cache.Snapshot, v *workshop, all []*clone, first bool) (checked, late bool) {
	bodies, own := map[string]*strings.Builder{}, map[string][]*clone{}
	for i, m := range all {
		m.id, m.lines = i, map[int]*line{}
		m.write(s.File(m.path).Text())
		b := bodies[m.path]
		if b == nil {
			b = &strings.Builder{}
			b.WriteString(based(s, m.path))
			bodies[m.path] = b
		}
		m.from = b.Len()
		b.WriteString(m.text + "\n\n")
		own[m.path] = append(own[m.path], m)
	}
	texts := map[string]string{}
	for path, b := range bodies {
		texts[path] = b.String()
	}
	says, err := v.check(p, texts, vflags(s.File(p.paths[0]).Text()))
	r.ok("tenths of a second of V", int(says.took.Seconds()*10+0.5))
	r.ok("runs of V", 1)
	if err != nil || says.late {
		return false, true
	}
	now := s.WithEdits(texts)
	for path, own := range own {
		collect(c, r, now, path, own, says)
		if first {
			typed(c, r, s, now, path, own)
		}
	}
	if says.loose != "" {
		r.bad("V says more", c.rel(p.key), "%.500s", says.loose)
	}
	return slices.ContainsFunc(says.list, func(x said) bool { return strings.Contains(x.Message, sentinel) }), false
}

// sentinel is a name that no program has. V complains about it when it checks functions.
const sentinel = "zz_nobody"

// based returns the text of a file that the copies are added to.
func based(s *cache.Snapshot, path string) string {
	return s.File(path).Text() + "\n\nstruct " + stranger(path) + " {}\n\nfn zz_sentinel() {\n\tprintln(" + sentinel + ")\n}\n\n"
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
		if x.File != path || strings.Contains(x.Message, sentinel) {
			continue
		}
		if at := at(l.Offset(uint32(x.Line-1), 0) + x.Col - 1); at == nil {
			if x.Severity == "error" && !strings.HasPrefix(x.Message, "project must include a `main` module") {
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

// wrong reports whether V finds errors in the copy.
func (m *clone) wrong() bool {
	for _, x := range m.lines {
		if len(x.errors) > 0 {
			return true
		}
	}
	return false
}

// undefined finds the name that a message says that does not exist.
var undefined = regexp.MustCompile("^undefined (?:name|ident:|variable:|variable) `([^`]+)`")

// compare tells what is right and wrong about the mutants of a copy, and returns those in
// doubt, because the others may hide what V or vlupus would say about them.
func (m *clone) compare(c *corpus, r *report, s *cache.Snapshot, turn int, last bool) []mutant {
	names := map[string]bool{} // that V does not know, which it does not always repeat
	var first *said
	at := 0
	for _, n := range slices.Sorted(maps.Keys(m.lines)) {
		for i, x := range m.lines[n].errors {
			if first == nil {
				first, at = &m.lines[n].errors[i], n
			}
			if found := undefined.FindStringSubmatch(x.Message); found != nil {
				names[found[1]] = true
			}
		}
	}
	type remark struct {
		line int
		sema.Diag
	}
	var alone []remark // those that V does not agree with
	agreed := 0
	for n, x := range m.lines {
		for _, d := range x.ours {
			found := undefined.FindStringSubmatch(d.Msg)
			if len(x.errors) > 0 || d.Severity != sema.Error && len(x.others) > 0 || found != nil && names[found[1]] {
				agreed++
			} else {
				alone = append(alone, remark{n, d})
			}
		}
	}
	if len(alone) > 0 {
		if !last && len(m.list) > 1 {
			return m.list
		}
		for _, d := range alone {
			group, says := "V accepts: ", "V accepts it"
			if first != nil {
				group, says = "false: ", fmt.Sprintf("V says %d lines after it: %s", at-d.line, first.Message)
			}
			r.bad(group+m.list[0].kind+": "+d.Code+": "+general(d.Msg), m.place(c, s, d.line, 0), "%s. %s", d.Msg, says)
		}
		return nil
	} else if first == nil {
		r.ok("mutants that both accept", len(m.list))
		return nil
	}
	r.ok("reports about mutants that V agrees with", agreed)
	var left []mutant
	for i := range m.list {
		x := &m.list[i]
		v, ours := m.about(x)
		switch {
		case ours && (v != nil || len(m.list) == 1):
			r.ok("found: "+x.kind, 1)
		case len(m.list) == 1 || v != nil && turn > 0 && !strings.HasPrefix(x.kind, "name"):
			if v == nil {
				v = first
			}
			r.miss(x.kind+": "+general(v.Message), place(c, m.path, s.File(m.path).Lines(), x.where.Pos()), "%s", v.Message)
		default:
			left = append(left, *x)
		}
	}
	return left
}

// about returns an error of V about a mutant, and whether vlupus finds any.
func (m *clone) about(x *mutant) (v *said, ours bool) {
	for _, k := range m.marks {
		if k.mutant == x {
			from := strings.Count(m.text[:k.at], "\n")
			to := from + strings.Count(m.text[k.at:k.end], "\n")
			for n, l := range m.lines {
				here := from <= n && n <= to
				for i, e := range l.errors {
					if here || x.about != "" && strings.Contains(e.Message, "`"+x.about+"`") {
						v = &l.errors[i]
					}
				}
				for _, d := range l.ours {
					ours = ours || d.Severity == sema.Error && (here || len(m.list) == 1 || x.about != "" && strings.Contains(d.Msg, "`"+x.about+"`"))
				}
			}
		}
	}
	return v, ours
}

func (m *clone) place(c *corpus, s *cache.Snapshot, line, col int) string {
	off := 0
	for range line {
		off += strings.IndexByte(m.text[off:], '\n') + 1
	}
	return place(c, m.path, s.File(m.path).Lines(), m.original(min(off+col, len(m.text))))
}

// workshop is a copy of the code of V where files are changed. It is not a project, so
// that V checks only the functions of the program, as it does for its own editor.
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
		} else if rel == "v.mod" {
			return nil
		}
		return os.Link(p, filepath.Join(to, rel))
	})
	return &workshop{compiler{root: to, few: true}, root}, err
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
