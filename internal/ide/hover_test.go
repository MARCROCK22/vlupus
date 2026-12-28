package ide_test

import (
	"path/filepath"
	"regexp"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// Each comment `/*: text */` is what hovering over the name after it shows.
var hovers = map[string]string{
	"numbers of enums": `
const base = 40

enum Color {
	red
	green = 5
	blue
	mask  = 0xff
	small = 1 << 3
	neg   = -2
	after
	known = base + 2
	same  = .green
	byte_ = u8(260)
}

@[flag]
enum Perm {
	read
	write
	exec
}

fn main() {
	println(Color./*: Color.red = 0 */red)
	println(Color./*: Color.green = 5 */green)
	println(Color./*: Color.blue = 6 */blue)
	println(Color./*: Color.mask = 0xff (255) */mask)
	println(Color./*: Color.small = 1 << 3 (8) */small)
	println(Color./*: Color.neg = -2 */neg)
	println(Color./*: Color.after = -1 */after)
	println(Color./*: Color.known = base + 2 (42) */known)
	println(Color./*: Color.same = .green (5) */same)
	println(Color./*: Color.byte_ = u8(260) (4) */byte_)
	println(Perm./*: Perm.write = 0b010 (2) */write)
}
`,
	"methods that arrays have": `
fn main() {
	mut list := [1, 2]
	list./*: fn insert(i int, val int) */insert(0, 3)
	list./*: fn sort(callback fn (int, int) int) */sort(a < b)
	println(list./*: fn filter(predicate fn (int) bool) []int */filter(it > 1))
	println(list./*: fn map(callback fn (int) string) []string */map(it.str()))
	println(list./*: fn pop() int */pop())
	names := ['a']!
	println(names./*: fn sorted(callback fn (string, string) int) [1]string */sorted())
}
`,
	"methods of interfaces": `
interface Animal {
	/*: pub name string // field of Animal */name string
	say(what string) string
mut:
	/*: fn grow(by int) // method of Animal */grow(by int)
}

fn hear(a Animal) string {
	return a./*: fn say(what string) string // method of Animal */say('hi')
}
`,
	"shared variables": `
struct Data {
mut:
	n int
}

fn add(shared /*: shared data Data */data Data, mut /*: mut n int */n int) {
	lock data {
		data.n += n
	}
}

fn main() {
	shared /*: shared data Data */data := Data{}
	mut n := 1
	add(shared data, mut n)
}
`,
	"variables of loops": `
fn main() {
	mut list := [1, 2]
	for mut /*: mut x &int */x in list {
		x = 3
	}
}
`,
	"constants that depend on flags": `
const biggest = $if other ? {
	biggest_there()
} $else $if small ? && x64 {
	int(9)
} $else {
	int(8)
}

fn main() {
	println(/*: const biggest int */biggest)
}
`,
}

func TestHover(t *testing.T) {
	mark := regexp.MustCompile(`/\*: (.*?) \*/`)
	for name, src := range hovers {
		t.Run(name, func(t *testing.T) {
			path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
			s := cache.New(vtest.Config())
			for _, m := range mark.FindAllStringSubmatchIndex(src, -1) {
				want := src[m[2]:m[3]]
				h := ide.Hover(s, path, m[1])
				if h == nil {
					t.Errorf("no hover, want %q", want)
				} else if h.Code != want {
					t.Errorf("got %q, want %q", h.Code, want)
				}
			}
		})
	}
}
