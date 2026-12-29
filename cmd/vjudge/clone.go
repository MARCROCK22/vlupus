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
	"github.com/MARCROCK22/vlupus/internal/project"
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
	unseen   bool // V does not check the functions of its file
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

type part struct {
	at   syntax.Span
	text string
	by   *mutant
}

// write makes the text of the copy.
func (m *clone) write(src string) {
	d := m.fn
	title := part{d.Name.Span, m.name(), nil}
	if d.Name.Name == "main" && d.Receiver == nil { // the only one that can propagate errors without saying so
		title.at.E = d.Sig.E
		title.text += "() !"
	}
	edits := []part{title}
	for i := range m.list {
		edits = append(edits, part{m.list[i].where, m.list[i].text, &m.list[i]})
	}
	slices.SortStableFunc(edits, func(a, b part) int { return cmp.Or(cmp.Compare(a.at.P, b.at.P), cmp.Compare(a.at.E, b.at.E)) })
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

// line returns the line of the copy where a place of it is.
func (m *clone) line(at int) int { return strings.Count(m.text[:at], "\n") }

// place writes where a line of the copy is in the file.
func (m *clone) place(t *hearing, line int) string {
	off := 0
	for range line {
		off += strings.IndexByte(m.text[off:], '\n') + 1
	}
	return place(t.corpus, m.path, t.s.File(m.path).Lines(), m.original(off))
}

// collect gives each copy what is said about it. got tells that V checked what they have inside.
func collect(t *hearing, s *cache.Snapshot, path string, own []*clone, says ruling, got bool) {
	l := s.File(path).Lines()
	at := func(off int) (*line, int) {
		i, there := slices.BinarySearchFunc(own, off, func(m *clone, off int) int { return cmp.Compare(m.from, off) })
		if !there {
			i--
		}
		if i < 0 || off > own[i].from+len(own[i].text) {
			return nil, 0
		}
		m := own[i]
		n := m.line(off - m.from)
		if m.lines[n] == nil {
			m.lines[n] = &line{}
		}
		return m.lines[n], off - m.from
	}
	var after []said // what V does not parse after the copies, because of the last one if no other
	for _, x := range says.list {
		if x.File != path || strings.Contains(x.Message, sentinel) {
			continue
		}
		at, off := at(l.Offset(uint32(x.Line-1), 0) + x.Col - 1)
		x.at = off
		if at == nil {
			if x.Severity != "error" || strings.HasPrefix(x.Message, "project must include a `main` module") {
				continue
			} else if t.before(x) {
				t.ok("errors of V in the rest of the file, which it has without the copies too", 1)
			} else if twice.MatchString(x.Message) {
				t.ok("errors of V about what the judge adds to a file that V reads twice", 1)
			} else if got && !strings.HasPrefix(x.Message, "unexpected eof") {
				t.miss("in another place of the file: "+general(x.Message), fmt.Sprintf("%s:%d:%d", t.rel(path), x.Line, x.Col), "%s", x.Message)
			} else {
				after = append(after, x)
			}
		} else if x.Severity == "error" {
			at.errors = append(at.errors, x)
		} else {
			at.others = append(at.others, x)
		}
	}
	if last := own[len(own)-1]; len(after) > 0 && !slices.ContainsFunc(own, func(m *clone) bool { return m.first() != nil }) {
		last.lines[last.line(len(last.text))] = &line{errors: after}
	}
	for _, d := range ide.Diagnostics(s, path) {
		if at, _ := at(d.Span.Pos()); at != nil {
			at.ours = append(at.ours, d)
		}
	}
}

// twice is what V says about the names that the judge gives when it reads a file two times.
var twice = regexp.MustCompile("^(cannot register struct|duplicate const) `(?i:zz)[0-9]+`")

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

// agrees reports whether V says what vlupus does about a line, and where.
func (m *clone) agrees(n int, d sema.Diag) (how string, ok bool) {
	l := m.lines[n]
	if len(l.errors) > 0 || d.Severity != sema.Error && len(l.others) > 0 {
		return "in the same line", true
	}
	m.errors(func(line int, x *said) {
		name := m.names(x)
		module := "module " + strings.TrimPrefix(x.Message, "undefined ident: ")
		if sameName(d.Msg, x.Message) || strings.HasPrefix(d.Msg, module+" has no ") || name != "" && ((d.Code == "unhandled" || d.Code == "immutable") && strings.HasPrefix(d.Msg, "`"+name+"` is ") || strings.HasPrefix(d.Msg, "module `"+name+"` has no ")) {
			how, ok = "about the same name, which V does not say every time", true
		}
		if name != "" && strings.HasPrefix(strings.TrimLeft(m.text[min(d.Span.End()-m.from, len(m.text)):], ")"), "."+name) {
			how, ok = "about the same field, which V points at in the closest text like it", true
		}
		for i := range m.list {
			k := &m.list[i]
			if name := k.name + "zz"; k.name != "" && strings.Contains(d.Msg, name) && strings.Contains(x.Message, name) {
				how, ok = "about the same name, which V says where it matters", true
			}
			from, to, start, end := m.copied(k.where.P), m.copied(k.where.E), m.copied(k.stmt.P), m.copied(k.stmt.E)
			if d.Severity == sema.Error && from <= n && n <= to && start <= line && line <= end {
				how, ok = "in the line of the mutant, while V says it in another of the statement", true
			}
			if from <= line && line <= to && start <= n && n <= end && !strings.HasPrefix(k.kind, "name: ") {
				how, ok = "in the statement of the mutant, while V says it in the line that is changed", true
			}
		}
	})
	return how, ok
}

// before reports whether vlupus says the same about the function as it is, which is judged
// apart: V stops at a name that does not exist, so it may not get there in the copy.
func (m *clone) before(t *hearing, d sema.Diag) bool {
	at, msg := m.original(d.Span.Pos()-m.from), strings.ReplaceAll(d.Msg, m.name(), m.fn.Name.Name)
	return slices.ContainsFunc(ide.Diagnostics(t.s, m.path), func(x sema.Diag) bool { return x.Span.Pos() == at && x.Msg == msg })
}

// halted reports whether V does not get to a line because of an `it` or an `err`: whether they
// are there depends on what the mutant has changed.
func (m *clone) halted(n int) (is bool) {
	m.errors(func(line int, x *said) {
		is = is || line < n && (x.Message == "undefined variable: `it`" || x.Message == "undefined variable: `err`")
	})
	return is
}

// refused reports whether V finds an error in the copy that it finds in the function too.
func (m *clone) refused(t *hearing) (is bool) {
	m.errors(func(_ int, x *said) {
		is = is || t.before(said{File: m.path, Message: strings.ReplaceAll(x.Message, m.name(), m.fn.Name.Name)})
	})
	return is
}

// twins reports whether the variable that is not `mut` now has a name that others have. The one
// of `for i := 0; i < n; i++` can change without it.
func (m *clone) twins() bool {
	n := 0
	syntax.Walk(m.fn, func(x syntax.Node) bool {
		switch x := x.(type) {
		case *syntax.Binding:
			if x.Mut && x.Name.Name == m.list[0].about {
				n++
			}
		case *syntax.For:
			if s, ok := x.Init.(*syntax.DefineStmt); ok && !s.Vars[0].Mut && s.Vars[0].Name.Name == m.list[0].about {
				n++
			}
		}
		return true
	})
	return n > 1
}

// names returns the variable that V points at, if it is one.
func (m *clone) names(x *said) string {
	return variable.FindString(m.text[min(x.at, len(m.text)):])
}

var variable = regexp.MustCompile(`^\w+`)

// compare tells what is right and wrong about the mutants of a copy, and returns those in
// doubt, because the others may hide what V or vlupus would say about them.
func (m *clone) compare(t *hearing, turn int) []mutant {
	if m.unseen {
		t.skip("mutants of files whose functions V does not check", len(m.list))
		return nil
	}
	agreed := map[string]int{}
	first, alone := m.first(), false
	for n, l := range m.lines {
		for _, d := range l.ours {
			if how, ok := m.agrees(n, d); ok {
				agreed[how]++
				continue
			} else if first != nil && m.before(t, d) {
				agreed["which it says of the function as it is too"]++
				continue
			} else if m.halted(n) {
				t.skip("reports about the rest of a function, where V stops at an `it` or an `err` that is not there now", 1)
				continue
			} else if m.refused(t) {
				t.skip("reports about functions that V refuses as they are, and may not look at the rest of", 1)
				continue
			} else if first == nil && d.Code == "syntax" && m.aside(t.p.target) {
				t.skip("errors of syntax in a branch of a `$if` that is not built, where V only looks for the end", 1)
				continue
			}
			if len(m.list) > 1 {
				return m.list
			}
			alone = true
			group, says := "V accepts: ", "V accepts it"
			if first != nil {
				group, says = "false: ", "V says at "+m.place(t, m.line(first.at))+": "+first.Message
			} else if m.twins() {
				says += ", and another variable of that name is `mut`"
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

// aside reports whether there is a mutant in a branch of a `$if` that is not built.
func (m *clone) aside(target project.Target) (is bool) {
	syntax.Walk(m.fn, func(n syntax.Node) bool {
		if n, ok := n.(*syntax.If); ok && n.Comptime {
			for i, b := range n.Branches {
				is = is || sema.BranchTruth(n, i, target) != project.Yes && slices.ContainsFunc(m.list, func(x mutant) bool {
					return b.Body.P <= x.where.P && x.where.E <= b.Body.E
				})
			}
		}
		return !is
	})
	return is
}

func (m *clone) miss(t *hearing, x *mutant, v *said) {
	where := ""
	if src := t.s.File(m.path).Text(); strings.Contains(v.Message+src[x.stmt.P:x.stmt.E], "C.") {
		where = " next to a name of C, which vlupus takes as it comes"
	}
	syntax.Walk(m.fn, func(n syntax.Node) bool {
		if n, ok := n.(*syntax.If); ok && n.Comptime && n.P <= x.where.P && x.where.E <= n.E {
			where = " inside of an `$if`, which vlupus may not know if it is built"
			return false
		}
		return true
	})
	t.miss(x.kind+where+": "+general(v.Message), place(t.corpus, m.path, t.s.File(m.path).Lines(), x.where.Pos()), "%s", v.Message)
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
