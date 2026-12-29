package main

import (
	"fmt"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// hearing judges some copies of the functions of a program.
type hearing struct {
	*corpus
	*report
	s    *cache.Snapshot
	v    *workshop
	p    *bundle
	runs int             // for the copies with a syntax error
	was  map[string]bool // what V says about the program as it is
}

// before reports whether V says the same about the program as it is.
func (t *hearing) before(x said) bool {
	if t.was == nil {
		t.was = map[string]bool{}
		v, _ := t.v.check(t.p.target, t.p.key, nil, t.flags()...)
		for _, x := range append(v.list, said{Message: v.loose}) {
			t.was[x.File+x.Message] = true
		}
	}
	return t.was[x.File+x.Message]
}

func (t *hearing) flags() []string { return vflags(t.s.File(t.p.paths[0]).Text()) }

func count(all []*clone) (n int) {
	for _, m := range all {
		n += len(m.list)
	}
	return n
}

// chunks divides some copies so that V does not get too much at once.
func chunks(all []*clone) func(yield func([]*clone) bool) {
	return func(yield func([]*clone) bool) {
		from, lines := 0, 0
		for i, m := range all {
			long := strings.Count(m.text, "\n") + 2
			if lines += long; lines > linesAtOnce && i > from {
				if !yield(all[from:i]) {
					return
				}
				from, lines = i, long
			}
		}
		if from < len(all) {
			yield(all[from:])
		}
	}
}

// judge lets V and vlupus read some copies at once, and again those in doubt.
func (t *hearing) judge(all []*clone) {
	for turn := range apart {
		var doubts, refused, alone []*clone
		later := func(m *clone, list []mutant) {
			doubts = append(doubts, copies(t.s, m.path, m.fn, list, apart[turn+1])...)
		}
		for some := range chunks(all) {
			good := make([]*clone, 0, len(some))
			for _, m := range some {
				if m.broken {
					refused = append(refused, m)
				} else {
					good = append(good, m)
				}
			}
			t.ask(good, turn == 0, &refused, func(m *clone) {
				if left := m.compare(t, turn); len(left) > 0 {
					later(m, left)
				}
			})
		}
		for _, m := range refused {
			list := copies(t.s, m.path, m.fn, m.list, apart[len(apart)-1])
			blamed := slices.DeleteFunc(slices.Clone(list), func(one *clone) bool {
				v, _ := m.about(&one.list[0])
				return !one.broken && (m.broken || v == nil)
			})
			if len(blamed) == 0 && (!m.broken || len(list) == 1) {
				blamed = list
			}
			alone = append(alone, blamed...)
			var rest []mutant
			for _, one := range list {
				if !slices.Contains(blamed, one) {
					rest = append(rest, one.list...)
				}
			}
			if len(rest) > 0 {
				later(m, rest)
			}
		}
		for some := range slices.Chunk(alone, brokenAtOnce) {
			t.careful(some)
		}
		all = doubts
	}
}

// ask calls f with the copies after V has checked them, and gives back those that it does
// not parse, which hide the rest.
func (t *hearing) ask(all []*clone, first bool, refused *[]*clone, f func(*clone)) {
	for len(all) > 0 {
		how := t.read(all, first)
		if how == stopped && len(all) > 1 {
			t.ask(all[:len(all)/2], first, refused, f)
			all = all[len(all)/2:]
			continue
		} else if how == checked {
			for _, m := range all {
				f(m)
			}
			return
		}
		var good []*clone
		hidden := false // in one that has no end for V
		for _, m := range all {
			if how == unparsed && !hidden && (m.swallows || m.first() != nil) {
				*refused = append(*refused, m)
				hidden = m.swallows
			} else {
				good = append(good, m)
			}
		}
		if len(good) == len(all) {
			t.leave(how, count(all))
			return
		}
		all = good
	}
}

// careful judges copies with one mutant each that V may not parse.
func (t *hearing) careful(all []*clone) {
	for len(all) > 0 {
		if t.runs++; t.runs > tries {
			t.skip("mutants that V does not parse, where there are too many of them", len(all))
			return
		}
		how := t.read(all, false)
		if how == checked {
			for _, m := range all {
				m.compare(t, len(apart)-1)
			}
			return
		}
		if len(all) > 1 && (how == stopped || slices.ContainsFunc(all, func(m *clone) bool { return m.swallows })) {
			t.careful(all[:len(all)/2])
			all = all[len(all)/2:]
			continue
		}
		var rest []*clone
		for _, m := range all {
			if first := m.first(); first == nil {
				rest = append(rest, m)
			} else if m.ours() {
				t.ok("found, where V does not parse: "+m.list[0].kind, 1)
			} else {
				m.miss(t, &m.list[0], first)
			}
		}
		if len(rest) == len(all) {
			t.leave(how, len(rest))
			return
		}
		all = rest
	}
}

type outcome int

const (
	checked  outcome = iota
	unparsed         // the syntax is wrong, or something else before what functions have inside
	stopped          // it takes too long
	late             // there is no time left
)

func (o outcome) String() string {
	return "mutants that " + [...]string{"V checks", "V does not get to", "V takes too long with", "there was no time for"}[o]
}

// leave counts n mutants that are not judged because of how V ended.
func (t *hearing) leave(how outcome, n int) {
	if how == late {
		t.late(how.String(), n)
	} else {
		t.skip(how.String(), n)
	}
}

// read lets V and vlupus read a program with some copies.
func (t *hearing) read(all []*clone, first bool) outcome {
	if time.Now().After(t.until) {
		return late
	}
	bodies, own := map[string]*strings.Builder{}, map[string][]*clone{}
	for i, m := range all {
		m.id, m.lines, m.swallows = i, map[int]*line{}, false
		m.write(t.s.File(m.path).Text())
		b := bodies[m.path]
		if b == nil {
			b = &strings.Builder{}
			head, _ := based(t.s, m.path)
			b.WriteString(head)
			bodies[m.path] = b
		}
		m.from = b.Len()
		b.WriteString(m.text)
		b.WriteString("\n\n")
		own[m.path] = append(own[m.path], m)
	}
	texts := map[string]string{}
	for path, b := range bodies {
		_, tail := based(t.s, path)
		texts[path] = b.String() + tail
	}
	says, err := t.v.check(t.p.target, t.p.key, texts, t.flags()...)
	t.tell("tenths of a second of V", int(says.took.Seconds()*10+0.5))
	t.tell("times that V reads a program", 1)
	if err != nil || says.late || strings.Contains(says.loose, "memory usage reached") {
		return stopped
	}
	how := unparsed
	seen := map[string]bool{}
	for _, x := range says.list {
		if strings.Contains(x.Message, sentinel) {
			how, seen[x.File] = checked, true
		} else if m := swallowed.FindStringSubmatch(x.Message); m != nil {
			id, _ := strconv.Atoi(m[1])
			all[min(id, len(all)-1)].swallows = true
		}
	}
	now := t.s.WithEdits(texts)
	for path, own := range own {
		for _, m := range own {
			m.unseen = !seen[path]
		}
		collect(t, now, path, own, says, how == checked)
		if first {
			inEditor(t, now, path, own)
		}
	}
	if says.loose != "" && !t.before(said{Message: says.loose}) {
		t.bad("V says more", t.rel(t.p.key), "%.500s", says.loose)
	}
	return how
}

// swallowed is what V says when it does not find the end of a copy, so that the next ones
// are inside of it.
var swallowed = regexp.MustCompile("to close function `.*_zz([0-9]+)`")

// sentinel is a name that no program has. V complains about it when it checks functions.
const sentinel = "zz_nobody"

// based returns the text of a file before and after the copies that are added to it. They
// go after its last function, because in a script the declarations go first.
func based(s *cache.Snapshot, path string) (head, tail string) {
	f := s.File(path)
	src := f.Text()
	at := 0
	if strings.HasPrefix(src, "#!") {
		at = strings.Index(src, "\n") + 1
	}
	for _, d := range f.Unit().File.Decls {
		switch d := d.(type) {
		case *syntax.FnDecl:
			if d.Body != nil {
				at = d.End()
			}
		case *syntax.ModuleDecl, *syntax.ImportDecl:
			at = d.End()
		}
	}
	name := stranger(path)
	return src[:at] + "\n\nstruct Z" + name[1:] + " {}\n\nconst " + name + " = Z" + name[1:] + "{}\n\nfn sentinel" + name[2:] + "() {\n\tprintln(" + sentinel + ")\n}\n\n", src[at:]
}

// stranger names a constant of the file with a type that nothing expects.
func stranger(path string) string { return fmt.Sprintf("zz%d", hash(filepath.Base(path))) }
