package cache

import (
	"math/rand/v2"
	"slices"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// What an open file declares does not change with what was asked of it before. In the broken
// type of this one the parser finds a function.
func TestOutlineOpen(t *testing.T) {
	const src = "module main\n\nstruct Cart {\nm\tmatch any {\n\t\tColor { any. }\n\t}\nit fn wide(a int) {\n}\n\ttotal int\n}\n\nfn after() {}\n"
	path := t.TempDir() + "/main.v"
	names := func(f *File) (out []string) {
		o := f.Outline()
		for i := range len(o.decls) - 1 {
			out = append(out, o.name(i))
		}
		return out
	}
	base := New(vtest.Config())
	parsed, fresh := base.WithOpen(path, src, 1).File(path), base.WithOpen(path, src, 1).File(path)
	parsed.Unit()
	got, want := names(fresh), []string{"Cart", "wide", "after"}
	if !slices.Equal(got, want) || !slices.Equal(names(parsed), want) {
		t.Errorf("got %q, and %q once it is parsed, want %q", got, names(parsed), want)
	}
}

// What is kept does not change with what is kept later, whatever its length.
func TestPieces(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	var p pieces[uint32]
	var lists, copies [][]uint32
	for range 500 {
		list := make([]uint32, r.IntN(1<<r.IntN(14)))
		for i := range list {
			list[i] = r.Uint32()
		}
		lists, copies = append(lists, list), append(copies, p.keep(list))
		if n := len(copies); n > 1 {
			_ = append(copies[n-2], 1) // not into the one that follows
		}
	}
	for i := range lists {
		if !slices.Equal(lists[i], copies[i]) {
			t.Fatalf("list %d of %d elements changed", i, len(lists[i]))
		}
	}
}

// TestSpread compares the two ways of looking for a struct that takes the values of another.
func TestSpread(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	var w words
	found := 0
	for range 20_000 {
		text := make([]byte, 1+r.IntN(12))
		for i := range text {
			text[i] = ".....{, \n\tab1("[r.IntN(14)]
		}
		_, got := slices.BinarySearch(w.of(string(text)), mixed(hashStart))
		if want := spreads(string(text)); got != want {
			t.Fatalf("%q has one: %v, want %v", text, got, want)
		} else if got {
			found++
		}
	}
	if found < 1000 || found > 19_000 {
		t.Errorf("only %d of the texts have one", found)
	}
}
