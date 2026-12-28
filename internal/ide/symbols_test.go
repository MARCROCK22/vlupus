package ide

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

func TestOneLine(t *testing.T) {
	for _, code := range []string{
		"", " ", "a", " a", "a ", "a b", "a  b", "a\tb", "a\nb", "a \n b", "(a int, b string) !int", "a\x01b", "a \x01 b", "\u00f1 a", "a\u00a0b", "a\u0085b", "a \xff", "a b ", "\n",
	} {
		if got, want := oneLine(code), strings.Join(strings.Fields(code), " "); got != want {
			t.Errorf("%q gives %q, want %q", code, got, want)
		}
	}
}

// TestHints checks how types are written, in a test of the module that declares them.
func TestHints(t *testing.T) {
	src := `module shapes

fn test_shapes() {
	mut all := [Shape{}]
	for mut one in all {
		one.sides = 1
	}
	p := C.point{}
	println(p.x)
	b := Box{
		item: 1
	}
	c := made
	println('${b} ${c}')
}
`
	dir := vtest.Write(t, `-- v.mod --
Module {}
-- shapes/shapes.v --
module shapes

import lists

pub struct Shape {
pub mut:
	sides int
}

pub struct C.point {
	x int
}

pub struct Box[T] {
	item T
}

const made = lists.make('')
-- lists/lists.v --
module lists

pub struct List[T] {
	item T
}

pub fn make[T](item T) &List[T] {
	return &List[T]{item}
}
-- shapes/shapes_test.v --
`+src)
	var got []string
	for _, h := range Hints(cache.New(vtest.Config()), filepath.Join(dir, "shapes", "shapes_test.v"), syntax.Span{E: int32(len(src))}) {
		got = append(got, h.Text)
	}
	if want := []string{"[]Shape", "&Shape", "C.point", "Box[int]", "&lists.List[string]"}; !slices.Equal(got, want) {
		t.Errorf("got %q, want %q", got, want)
	}
}
