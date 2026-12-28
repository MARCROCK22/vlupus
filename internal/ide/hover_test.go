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
