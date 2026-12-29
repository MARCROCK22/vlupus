package main

import (
	"fmt"
	"slices"
	"strings"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

const (
	together = 64      // functions that an edited file can have apart from the rest
	reread   = 1 << 19 // bytes to analyze again for the whole of an edited file
)

// inEditor writes the mutants of the copies of a file in the functions themselves, as an
// editor does. What is said then about each function has to be what fresh, that has the
// copies in a file that was just read, says about its copy.
func inEditor(t *hearing, fresh *cache.Snapshot, path string, own []*clone) {
	head, tail := based(t.s, path)
	opened := t.s.WithOpen(path, head+tail, 1)
	ide.Diagnostics(opened, path)
	turns := map[*syntax.FnDecl]int{}
	var rounds [][]*clone
	for _, m := range own {
		if m.fn.Name.Name == "main" && m.fn.Receiver == nil || slices.ContainsFunc(m.list, func(x mutant) bool { return x.where.P <= m.fn.Body.P }) {
			t.tell("copies that are not only another body", 1)
			continue
		}
		k := turns[m.fn]
		turns[m.fn]++
		if k == len(rounds) {
			rounds = append(rounds, nil)
		}
		rounds[k] = append(rounds[k], m)
	}
	all := ide.Diagnostics(fresh, path)
	for _, round := range rounds {
		for some := range slices.Chunk(round, together) {
			e := opened
			for _, m := range slices.Backward(some) { // so that the places of the others stay
				for _, k := range slices.Backward(m.marks) {
					if k.mutant != nil {
						e = e.WithEdited(e.File(path).Edited(k.was.Pos(), k.was.End(), k.mutant.text), 2)
					}
				}
			}
			if e.Exact() == e {
				t.tell("edits that need the whole file", len(some))
			}
			by := 0
			for _, m := range some {
				name := m.marks[0] // the mutants are only in the body
				from, longer := m.fn.Sig.Pos()+by, name.end-name.at-(name.was.End()-name.was.Pos())
				for _, k := range m.marks {
					if k.mutant == nil {
						continue
					}
					at := m.from + k.at
					got, want := ide.SignatureHelp(e, path, k.at-name.end+name.was.End()+by), ide.SignatureHelp(fresh, path, at)
					if a, b := show(got), strings.ReplaceAll(show(want), m.name(), m.fn.Name.Name); a != b {
						t.bad("after an edit: the call", m.place(t, strings.Count(m.text[:k.at], "\n")), "got %s, want %s", a, b)
					}
				}
				start := m.from + name.at - (name.was.Pos() - m.fn.Sig.Pos())
				want := stretch(all, start, m.from+len(m.text), func(off int) int {
					if off >= m.from+name.end {
						off -= longer
					}
					return off - start
				})
				for i := range want {
					want[i].Msg = strings.ReplaceAll(want[i].Msg, m.name(), m.fn.Name.Name)
				}
				length := m.from + len(m.text) - start - longer
				got := stretch(ide.Diagnostics(e, path), from, from+length, func(off int) int { return off - from })
				got = slices.DeleteFunc(got, func(d sema.Diag) bool { // the name of the copy is another
					return d.Code == "redefined" && d.Span.Pos() == m.fn.Name.Pos()-m.fn.Sig.Pos()
				})
				by += length - (m.fn.End() - m.fn.Sig.Pos())
				if slices.Equal(got, want) {
					t.tell("mutants written in the editor, with the same errors as in a file just opened", len(m.list))
					continue
				}
				k := 0
				for k < min(len(got), len(want)) && got[k] == want[k] {
					k++
				}
				t.bad("after an edit", m.place(t, 0), "got %s, want %s", item(got, k), item(want, k))
			}
		}
	}
}

func show(s *ide.Signature) string {
	if s == nil {
		return "nothing"
	}
	return fmt.Sprintf("%+v", *s)
}

// stretch returns what is said about a stretch of a file, with other positions.
func stretch(all []sema.Diag, from, to int, move func(off int) int) (out []sema.Diag) {
	for _, d := range all {
		if d.Span.Pos() >= from && d.Span.Pos() < to {
			d.Span = syntax.Span{P: int32(move(d.Span.Pos())), E: int32(move(d.Span.End()))}
			out = append(out, d)
		}
	}
	return out
}

// afterEdits writes the mutants in the editor, one in each function, and compares all that
// is said then about the file with what is said about one that was just opened. It takes
// some of the mutants of the functions with too many of them.
func afterEdits(c *corpus, r *report) error {
	base := cache.New(project.Detect(c.root))
	c.files = slices.DeleteFunc(slices.Clone(c.all), func(path string) bool { return !c.mine(c.rel(path)) }) // the longest are in the same folders
	cache.Parallel(len(c.files), func(i int) {
		path := c.files[i]
		if time.Now().After(c.until) {
			r.late("files that there was no time to edit", 1)
			return
		}
		head, tail := based(base, path)
		src := head + tail
		opened := base.WithOpen(path, src, 1)
		in := opened.Check(path)
		if in == nil || in.Silent() {
			return
		}
		ide.Diagnostics(opened, path)
		var all [][]mutant
		rounds, count := 0, 0
		for _, d := range in.Unit.File.Decls {
			if d, ok := d.(*syntax.FnDecl); ok && d.Body != nil && d.Body.RBrace > 0 {
				list := slices.DeleteFunc(mutants(in, d), func(m mutant) bool { return m.where.P <= d.Body.P || m.where.E > d.Body.RBrace })
				if len(list) > 0 {
					all = append(all, list)
					rounds, count = max(rounds, len(list)), count+len(list)
				}
			}
		}
		done := 0
		times := min(rounds, max(1, reread*together/len(src)/(len(all)+together)))
		for turn := range times {
			for some := range slices.Chunk(all, together) {
				s, text, n := opened, src, 0
				for _, list := range slices.Backward(some) { // so that the places of the others stay
					k := turn * rounds / times
					if k >= len(list) {
						continue
					}
					m := list[k]
					s = s.WithEdited(s.File(path).Edited(m.where.Pos(), m.where.End(), m.text), 2)
					text = text[:m.where.P] + m.text + text[m.where.E:]
					n++
				}
				done += n
				got, want := ide.Diagnostics(s, path), ide.Diagnostics(base.WithOpen(path, text, 2), path)
				if slices.Equal(got, want) {
					r.ok("mutants written in the editor, for the whole file", n)
					continue
				}
				k := 0
				for k < min(len(got), len(want)) && got[k] == want[k] {
					k++
				}
				r.bad("after an edit, in the whole file", c.rel(path), "turn %d: got %s, want %s", turn, item(got, k), item(want, k))
			}
		}
		r.skip("mutants whose effect after an edit is seen only in their function", count-done)
	})
	return nil
}

func item(list []sema.Diag, i int) string {
	if i < len(list) {
		return fmt.Sprintf("%+v", list[i])
	}
	return "nothing"
}
