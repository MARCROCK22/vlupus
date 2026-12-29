package main

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// mend compares the errors of a file after the first one, which V may give only because of
// that one, or not give at all. It takes away what has the first error, asks both again, and
// so on. The places stay the same.
func (j *changer) mend(path string) {
	src, err := os.ReadFile(path)
	if err != nil {
		j.bad("unreadable", j.c.rel(path), "%v", err)
		return
	}
	now := string(src)
	at := text.NewLines(now)
	line := func(off int32) int {
		n, _ := at.Position(int(off))
		return int(n) + 1
	}
	errs := syntax.Parse(now).Errors()
	if len(errs) == 0 {
		return
	}
	left := map[int]string{} // the errors that nobody has judged, by line
	for _, e := range errs {
		if n := line(e.Pos); left[n] == "" {
			left[n] = e.Msg
		}
	}
	b := &batch{changer: j, path: path}
	// What the checker of V says is not in what its parser does.
	expected, _ := os.ReadFile(strings.TrimSuffix(path, ".vv") + ".out")
	last := 0
	for round := 0; len(errs) > 0 && round < 100; round++ {
		says, err := b.v([]string{now})
		if err != nil {
			j.bad("V does not answer", j.c.rel(path), "%v", err)
			return
		}
		ours, v := line(errs[0].Pos), says[0].line
		where := place(j.c, path, at, int(errs[0].Pos))
		switch {
		case ours == v && round > 0:
			j.ok("both have an error in the line, without those before", 1)
		case ours == v:
			j.ok("both have the first error in the line", 1)
		case (v == 0 || v > ours) && strings.Contains(string(expected), fmt.Sprintf("%s:%d:", filepath.Base(path), ours)):
			j.ok("what the test of V expects has an error in the line", 1)
		case v == 0 || v > ours && round > 0:
			j.bad("an error that V does not have without those before: "+different.ReplaceAllString(errs[0].Msg, "_"), where, "V says in %d: %s", v, says[0].msg)
		}
		if v == 0 || v >= ours {
			delete(left, ours)
			v = ours
		}
		off := at.Offset(uint32(v-1), 0)
		if ours == v {
			off = int(errs[0].Pos)
		}
		next := without(now, off, v == last)
		if last = v; next == now {
			break
		}
		now = next
		errs = syntax.Parse(now).Errors()
	}
	j.skip("errors that go away with one before", len(left))
}

// without returns a text with blanks instead of the statement, or field, where an offset is,
// or instead of the whole declaration.
func without(src string, off int, all bool) string {
	f := syntax.Parse(src)
	for off < len(src)-1 && strings.IndexByte(" \t", src[off]) >= 0 {
		off++
	}
	sp := syntax.Span{P: int32(off), E: int32(off) + 1}
	for sp.P > 0 && src[sp.P-1] != '\n' {
		sp.P--
	}
	for int(sp.E) < len(src) && src[sp.E] != '\n' {
		sp.E++
	}
	path := f.PathTo(off)
	for i, n := range slices.Backward(path) {
		parent := syntax.Node(nil)
		if i > 0 {
			parent = path[i-1]
		}
		switch parent.(type) {
		case *syntax.Block, *syntax.StructDecl, *syntax.EnumDecl, *syntax.InterfaceDecl:
			if all {
				continue
			}
		case nil:
		default:
			continue
		}
		sp = syntax.Span{P: min(sp.P, int32(n.Pos())), E: max(sp.E, int32(n.End()))}
		break
	}
	out := []byte(src)
	for i := sp.P; i < sp.E; i++ {
		if out[i] != '\n' {
			out[i] = ' '
		}
	}
	return string(out)
}
