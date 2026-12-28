package ide

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestPrepare checks that the first completions in a file find their items made.
func TestPrepare(t *testing.T) {
	const src = `module main

struct Box {
	width int
}

fn (b &Box) area() int {
	return b.width * helper()
}

fn helper() int {
	return p
}
`
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config())
	made := map[*Item]bool{}
	Prepare(s, path, func(it *Item) { made[it] = true })
	for _, mark := range []string{"b.wi|dth", "b.|width", "* help|er()", "return p|\n"} {
		before, after, _ := strings.Cut(mark, "|")
		list := Complete(s, path, strings.Index(src, before+after)+len(before))
		if list == nil || len(list.Items) == 0 {
			t.Fatalf("%q: nothing is offered", mark)
		}
		for _, it := range list.Items {
			if !made[it.Item] && it.Kind != KindVariable {
				t.Errorf("%q: %s was not made", mark, it.Label)
			}
		}
	}
	Prepare(s, filepath.Join(filepath.Dir(path), "missing.v"), func(*Item) { t.Error("a file that does not exist offers something") })
}
