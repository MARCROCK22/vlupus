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
