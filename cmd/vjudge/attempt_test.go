package main

import (
	"math/rand/v2"
	"slices"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/ide"
)

// TestCompose checks that the edits it returns do the same as the others one after another.
func TestCompose(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	word := func(most int) string {
		b := make([]byte, r.IntN(most+1))
		for i := range b {
			b[i] = "ab\n"[r.IntN(3)]
		}
		return string(b)
	}
	some := func(src string) (edits []ide.Edit) {
		at := make([]int, 2*r.IntN(4))
		for i := range at {
			at[i] = r.IntN(len(src) + 1)
		}
		slices.Sort(at)
		for i := 0; i < len(at); i += 2 {
			edits = append(edits, put(at[i], at[i+1], word(3)))
		}
		return edits
	}
	for range 20000 {
		src := word(12)
		a := some(src)
		between, _ := revised(src, a)
		b := some(between)
		want, _ := revised(between, b)
		all := compose(src, a, b)
		if got, _ := revised(src, all); got != want {
			t.Fatalf("%q with %v and %v gives %q with %v, want %q", src, a, b, got, all, want)
		}
		for i, e := range all {
			if e.New == "" && e.Span.P == e.Span.E || i > 0 && e.Span.P < all[i-1].Span.E {
				t.Fatalf("%q with %v and %v: bad edits %v", src, a, b, all)
			}
		}
	}
	src := "a := f()!\n"
	if left := compose(src, []ide.Edit{cut(8, 9)}, []ide.Edit{put(8, 8, "!")}); len(left) != 0 {
		t.Errorf("what is repaired leaves %v", left)
	}
}
