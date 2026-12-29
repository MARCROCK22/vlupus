package ide_test

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestNarrowedFrom checks that a variable is offered with the type that it has at the
// cursor, not with one that it gets below.
func TestNarrowedFrom(t *testing.T) {
	const src = `module main

struct Cart {}

type Thing = Cart | int

fn describe(thing Thing, maybe ?int) {
	println(1)
	if thing !is Cart {
		println(2)
		return
	}
	println(3)
	assert maybe != none
	println(4)
	if thing is Cart && maybe != none {
		println(5)
	}
}
`
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	for _, checked := range []bool{false, true} {
		s := cache.New(vtest.Config())
		if checked {
			ide.Diagnostics(s, path)
		}
		for _, c := range []struct{ mark, thing, maybe string }{
			{"println(1", "Thing", "?int"},
			{"println(2", "Thing", "?int"},
			{"println(3", "Cart", "?int"},
			{"println(4", "Cart", "?int"}, // V does not take it from an assert
			{"println(5", "Cart", "int"},
		} {
			got := map[string]string{}
			for _, it := range ide.Complete(s, path, strings.Index(src, c.mark)+len("println(")).Items {
				got[it.Label] = it.Detail
			}
			if got["thing"] != c.thing || got["maybe"] != c.maybe {
				t.Errorf("at %s, thing is %q and maybe is %q, want %q and %q", c.mark, got["thing"], got["maybe"], c.thing, c.maybe)
			}
		}
	}
}
