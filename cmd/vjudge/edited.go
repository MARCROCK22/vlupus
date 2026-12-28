package main

import (
	"fmt"
	"slices"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// together is how many functions an edited file can have apart from the rest.
const together = 64

// afterEdits writes the mutants in the editor, one in each function, and compares what is
// said then with what is said about a file that was just opened.
func afterEdits(c *corpus, r *report) {
	base := cache.New(project.Detect(c.root))
	cache.Parallel(len(c.files), func(i int) {
		path := c.files[i]
		src := based(base, path)
		opened := base.WithOpen(path, src, 1)
		in := opened.Check(path)
		if in == nil || in.Silent() {
			return
		}
		ide.Diagnostics(opened, path)
		var all [][]mutant
		for _, d := range in.Unit.File.Decls {
			if d, ok := d.(*syntax.FnDecl); ok && d.Body != nil && d.Body.RBrace > 0 {
				list := slices.DeleteFunc(mutants(in, d), func(m mutant) bool { return m.where.P <= d.Body.P || m.where.E > d.Body.RBrace })
				if len(list) > 0 {
					all = append(all, list)
				}
			}
		}
		for round := 0; len(all) > 0; round++ {
			for some := range slices.Chunk(all, together) {
				s, text := opened, src
				for _, list := range slices.Backward(some) { // so that the places of the others stay
					m := list[round]
					s = s.WithEdited(s.File(path).Edited(m.where.Pos(), m.where.End(), m.text), 2)
					text = text[:m.where.P] + m.text + text[m.where.E:]
				}
				if s.Exact() == s {
					r.ok("edits that need the whole file", len(some))
				}
				got, want := ide.Diagnostics(s, path), ide.Diagnostics(base.WithOpen(path, text, 2), path)
				if slices.Equal(got, want) {
					r.ok("mutants written in the editor", len(some))
					continue
				}
				k := 0
				for k < min(len(got), len(want)) && got[k] == want[k] {
					k++
				}
				r.bad("after an edit", c.rel(path), "round %d: got %s, want %s", round, item(got, k), item(want, k))
			}
			all = slices.DeleteFunc(all, func(list []mutant) bool { return round+1 >= len(list) })
		}
	})
}

func item[T any](list []T, i int) string {
	if i < len(list) {
		return fmt.Sprintf("%+v", list[i])
	}
	return "nothing"
}
