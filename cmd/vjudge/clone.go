package main

import (
	"cmp"
	"fmt"
	"maps"
	"regexp"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// mutant is a change in a function that should make it wrong.
type mutant struct {
	kind  string // what it does, and to what
	name  string // that is changed
	about string // the name that V talks about in other lines
	where syntax.Span
	text  string // what is there instead
	stmt  syntax.Span
}

// clone is a copy of a function, with another name and some mutants.
type clone struct {
	path string
	fn   *syntax.FnDecl
	id   int // of those of the program that are read together
	list []mutant

	text     string
	marks    []mark // by position
	from     int    // where it is in the file with all of them
	lines    map[int]*line
	broken   bool // vlupus finds that its syntax is wrong
	swallows bool // V does not find its end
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
		m.broken = len(cache.NewFile(path, m.text).SyntaxErrors()) > 0
		out = append(out, m)
	}
	return out
}

type edit struct {
	at   syntax.Span
	text string
	by   *mutant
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
}

func (m *clone) name() string {
	name := strings.TrimPrefix(m.fn.Name.Name, "@")
	if !isLetter(name[0]) {
		name = "operator"
	}
	return fmt.Sprintf("%s_zz%d", name, m.id)
}

func isLetter(b byte) bool { return b == '_' || b|0x20 >= 'a' && b|0x20 <= 'z' }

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

// copied returns the line in the copy of a place in the file.
func (m *clone) copied(off int32) int {
	at := m.marks[0].at + int(off-m.marks[0].was.P)
	for _, k := range m.marks {
		if off < k.was.P {
			break
		}
		at = k.end + int(off-k.was.E)
	}
	return strings.Count(m.text[:min(max(0, at), len(m.text))], "\n")
}

// place writes where a line of the copy is in the file.
func (m *clone) place(t *trial, line int) string {
	off := 0
	for range line {
		off += strings.IndexByte(m.text[off:], '\n') + 1
	}
	return place(t.corpus, m.path, t.s.File(m.path).Lines(), m.original(off))
}

// collect gives each copy what is said about it.
func collect(t *trial, s *cache.Snapshot, path string, own []*clone, says verdict) {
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
			if x.Severity == "error" && !strings.HasPrefix(x.Message, "project must include a `main` module") && !strings.HasPrefix(x.Message, "unexpected eof") {
				t.bad("V does not accept the program: "+general(x.Message), fmt.Sprintf("%s:%d:%d", t.rel(path), x.Line, x.Col), "%s", x.Message)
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

// errors calls f with each error that V finds in the copy.
func (m *clone) errors(f func(line int, x *said)) {
	for _, n := range slices.Sorted(maps.Keys(m.lines)) {
		for i := range m.lines[n].errors {
			f(n, &m.lines[n].errors[i])
		}
	}
}

// first returns the first error of V, or nil.
func (m *clone) first() (first *said) {
	m.errors(func(_ int, x *said) { first = cmp.Or(first, x) })
	return first
}

// ours reports whether vlupus finds errors in the copy.
func (m *clone) ours() bool {
	for _, l := range m.lines {
		if slices.ContainsFunc(l.ours, func(d sema.Diag) bool { return d.Severity == sema.Error }) {
			return true
		}
	}
	return false
}

// undefined finds the name that a message says that does not exist.
var undefined = regexp.MustCompile("^(?:undefined|unknown) (?:name|ident:|identifier|variable:|variable) `([^`]+)`")

// agrees reports whether V says what vlupus does about a line, and where.
func (m *clone) agrees(n int, d sema.Diag) (how string, ok bool) {
	l := m.lines[n]
	if len(l.errors) > 0 || d.Severity != sema.Error && len(l.others) > 0 {
		return "in the same line", true
	}
	found := undefined.FindStringSubmatch(d.Msg)
	m.errors(func(line int, x *said) {
		if v := undefined.FindStringSubmatch(x.Message); v != nil && found != nil && v[1] == found[1] {
			how, ok = "about the same name, which V does not say every time", true
		}
		for i := range m.list {
			k := &m.list[i]
			if name := k.name + "zz"; k.name != "" && strings.Contains(d.Msg, name) && strings.Contains(x.Message, name) {
				how, ok = "about the same name, which V says where it matters", true
			}
			from, to := m.copied(k.where.P), m.copied(k.where.E)
			if d.Severity == sema.Error && from <= n && n <= to && m.copied(k.stmt.P) <= line && line <= m.copied(k.stmt.E) {
				how, ok = "in the line of the mutant, while V says it in another of the statement", true
			}
		}
	})
	return how, ok
}

// compare tells what is right and wrong about the mutants of a copy, and returns those in
// doubt, because the others may hide what V or vlupus would say about them.
func (m *clone) compare(t *trial, turn int) []mutant {
	agreed := map[string]int{}
	first, alone := m.first(), false
	for n, l := range m.lines {
		for _, d := range l.ours {
			if how, ok := m.agrees(n, d); ok {
				agreed[how]++
				continue
			}
			if len(m.list) > 1 {
				return m.list
			}
			alone = true
			group, says := "V accepts: ", "V accepts it"
			if first != nil {
				group, says = "false: ", "V says: "+first.Message
			}
			t.bad(group+m.list[0].kind+": "+d.Code+": "+general(d.Msg), m.place(t, n), "%s. %s", d.Msg, says)
		}
	}
	if alone {
		return nil
	} else if first == nil {
		t.ok("mutants that both accept", len(m.list))
		return nil
	}
	for how, n := range agreed {
		t.ok("reports about mutants that V agrees with, "+how, n)
	}
	var left []mutant
	for i := range m.list {
		x := &m.list[i]
		v, ours := m.about(x)
		if len(m.list) == 1 {
			v, ours = cmp.Or(v, first), m.ours()
		}
		if ours && v != nil {
			t.ok("found: "+x.kind, 1)
		} else if v != nil && (len(m.list) == 1 || turn > 0 && !strings.HasPrefix(x.kind, "name")) {
			m.miss(t, x, v)
		} else {
			left = append(left, *x)
		}
	}
	return left
}

func (m *clone) miss(t *trial, x *mutant, v *said) {
	t.miss(x.kind+": "+general(v.Message), place(t.corpus, m.path, t.s.File(m.path).Lines(), x.where.Pos()), "%s", v.Message)
}

// about returns an error of V about a mutant, and whether vlupus finds any.
func (m *clone) about(x *mutant) (v *said, ours bool) {
	from, to := m.copied(x.where.P), m.copied(x.where.E)
	names := func(msg string) bool { return x.about != "" && strings.Contains(msg, "`"+x.about+"`") }
	m.errors(func(n int, e *said) {
		if from <= n && n <= to || names(e.Message) {
			v = cmp.Or(v, e)
		}
	})
	for n, l := range m.lines {
		for _, d := range l.ours {
			ours = ours || d.Severity == sema.Error && (from <= n && n <= to || names(d.Msg))
		}
	}
	return v, ours
}
