package text

import (
	"math/rand/v2"
	"slices"
	"testing"
)

func TestEdit(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	src := "one\ntwo\r\n\nthree ñ\n"
	lines := NewLines(src)
	pieces := []string{"", "\n", "x", "a\nb\n", "\r\n", "é", "\n\n", "end"}
	for range 5000 {
		from := r.IntN(len(src) + 1)
		to := min(len(src), from+r.IntN(6))
		added := pieces[r.IntN(len(pieces))]
		was := src
		src = src[:from] + added + src[to:]
		lines = lines.Edit(src, from, to, added)
		if want := NewLines(src); !slices.Equal(lines.starts, want.starts) || lines.src != src || lines.ascii && !want.ascii {
			t.Fatalf("%q in place of %d-%d of %q gives the lines %v, want %v", added, from, to, was, lines.starts, want.starts)
		}
		if len(src) > 200 {
			src = src[:50]
			lines = NewLines(src)
		}
	}
}

func TestPatched(t *testing.T) {
	r := rand.New(rand.NewPCG(3, 4))
	src := "one\ntwo\r\n\nthree ñ\nfn a() {\n}\n\nfn b() { 'é𝄞' }\r\nend"
	base := NewLines(src)
	pieces := []string{"", "x", "a\nb", "é\n\n𝄞 c", "fn b() {\r\n\treturn\r\n}"}
	for range 3000 {
		var list []Patch
		now, done := "", 0
		for at := 0; at < len(base.starts); at++ {
			if r.IntN(3) > 0 {
				continue
			}
			last := min(len(base.starts)-1, at+r.IntN(3))
			p := Patch{From: int(base.starts[at]), To: len(src)}
			if last+1 < len(base.starts) {
				p.To = int(base.starts[last+1]) - 1
			}
			if p.To > p.From && src[p.To-1] == '\r' {
				p.To--
			}
			what := pieces[r.IntN(len(pieces))]
			p.Lines = NewLines(what)
			list = append(list, p)
			now += src[done:p.From] + what
			done, at = p.To, last
		}
		now += src[done:]
		got, want := base.Patched(list), NewLines(now)
		cursor := got.Cursor()
		for off := range len(now) + 2 {
			line, col := want.Position(off)
			if l, c := got.Position(off); l != line || c != col {
				t.Fatalf("%d of %q is at %d:%d, want %d:%d", off, now, l, c, line, col)
			}
			if l, c := cursor.Position(off); l != line || c != col {
				t.Fatalf("%d of %q is at %d:%d for the cursor, want %d:%d", off, now, l, c, line, col)
			}
		}
		for line := range uint32(len(want.starts) + 2) {
			for col := range uint32(20) {
				if o, w := got.Offset(line, col), want.Offset(line, col); o != w {
					t.Fatalf("%d:%d of %q is at %d, want %d", line, col, now, o, w)
				}
			}
		}
	}
}
