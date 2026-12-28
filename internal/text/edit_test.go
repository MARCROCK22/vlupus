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
