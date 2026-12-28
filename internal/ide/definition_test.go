package ide_test

import (
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

var definitions = map[string]string{
	"type parameters": `
interface /*n*/Named {
	name string
}

struct Box[/*t*/T /*>n*/Named] {
	item /*>t*/T
}

fn (b Box[/*r*/T]) get(other /*>r*/T) []/*>r*/T {
	return [b.item, other]
}

fn first[/*f*/T /*>n*/Named, /*u*/U](list []/*>f*/T, other /*>u*/U) !/*>f*/T {
	x := /*>f*/T(list[0])
	return x
}
`,
	"variables that nobody writes": `
fn main() {
	list := [1, 2].filter(it > 1)
	println(list./*it*/map(/*>it*/it * 2))
	println(list./*a*/sorted(/*>a*/a > /*>a*/b))
	n := may(1) or /*or*/{
		println(/*>or*/err)
		0
	}
	if x := may(n) {
		println(x)
	} else /*else*/{
		println(/*>else*/err)
	}
	println([]int{len: 3, /*init*/init: /*>init*/index * 2})
}

fn may(n i64) !i64 {
	return n
}
`,
}

// TestDefinition asks where the name after each /*>x*/ is declared, which is after /*x*/.
func TestDefinition(t *testing.T) {
	mark := regexp.MustCompile(`/\*(>?)(\w+)\*/`)
	for name, src := range definitions {
		t.Run(name, func(t *testing.T) {
			path := filepath.Join(vtest.Write(t, "-- main.v --"+src), "main.v")
			s := cache.New(vtest.Config())
			src := strings.TrimPrefix(src, "\n")
			places := map[string]int{}
			marks := mark.FindAllStringSubmatchIndex(src, -1)
			for _, m := range marks {
				if m[2] == m[3] {
					places[src[m[4]:m[5]]] = m[1]
				}
			}
			for _, m := range marks {
				if m[2] == m[3] {
					continue
				}
				got := -1
				if l := ide.Definition(s, path, m[1]); len(l) > 0 && l[0].File.Path == path {
					got = l[0].Span.Pos()
				}
				if want := places[src[m[4]:m[5]]]; got != want {
					t.Errorf("%q leads to %d, not to %d", src[m[0]:min(m[1]+10, len(src))], got, want)
				}
			}
		})
	}
}
