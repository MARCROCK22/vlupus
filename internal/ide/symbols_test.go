package ide

import (
	"fmt"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestListed checks the details, the order and the limits of what a file declares.
func TestListed(t *testing.T) {
	src := `module main

@[deprecated]
pub const one = 1

const (
	two = 2
)

__global three int

const C.FOUR int

union Five {
	Base
	pub:
	C.Six
	m.Seven[int]
	six &int @[skip]
	@[a]
	seven int = 2 @[b]
}

interface Eight {
	Nine
	ten() !int
mut:
	eleven int
	twelve(a int, ...string)
	Thirteen
}

enum Fourteen {
	@[a]
	fifteen = 1
}

$match @OS {
	'linux' {
		const sixteen = 1
	}
	$else {
		fn sixteen() {}
	}
}
`
	var got []string
	var show func(list []Symbol, in string)
	show = func(list []Symbol, in string) {
		for _, s := range list {
			got = append(got, fmt.Sprintf("%s%s|%s|%s", in, s.Name, s.Detail, oneLine(s.Span.Text(src))))
			if text := s.NameSpan.Text(src); s.Name != text && s.Name != "C."+text {
				t.Errorf("%s is at %q", s.Name, text)
			}
			if len(s.Children) > 0 {
				got[len(got)-1] = in + s.Name + "|" + s.Detail
				show(s.Children, in+"  ")
			}
		}
	}
	show(Symbols(cache.NewFile("a.v", src)), "")
	want := []string{
		"one|const|@[deprecated] pub const one = 1",
		"two|const|two = 2",
		"three|__global|__global three int",
		"C.FOUR|const|const C.FOUR int",
		"Five|union",
		"  Base|Base|Base",
		"  Six|C.Six|C.Six",
		"  Seven|m.Seven[int]|m.Seven[int]",
		"  six|&int|six &int @[skip]",
		"  seven|int|@[a] seven int = 2 @[b]",
		"Eight|interface",
		"  Nine|Nine|Nine",
		"  ten|fn () !int|ten() !int",
		"  eleven|int|eleven int",
		"  twelve|fn (a int, ...string)|twelve(a int, ...string)",
		"  Thirteen|Thirteen|Thirteen",
		"Fourteen|enum",
		"  fifteen||@[a] fifteen = 1",
		"sixteen|const|const sixteen = 1",
		"sixteen|fn ()|fn sixteen() {}",
	}
	if !slices.Equal(got, want) {
		t.Errorf("got\n%s\nwant\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
}

func TestFolds(t *testing.T) {
	src := `module main

import os
import math { // 4
	abs,
}

$if linux { // 8
	import time

	import rand
} // 12

@[params]
struct Point // 15
{
	x int // of one
	// of two
	// and three
	y int
} // 21

const one = $if linux { // 23
	1
} $else { // 25
	2
}

__global ( // 29
	three int
)

fn main() { // about it
	// 34
	// below
	text := 'a // 36
b ${if one == 1 {
		'c'
	} else {
		'd'
	}}
'
	sql db { // 43
		dynamic select from Point where { // 44
			if one == 1 { // 45
				x == 1
			}
		}
	}!
	asm amd64 { // 50
		nop
	}
}
`
	var got []string
	f := cache.NewFile("a.v", src)
	for _, fold := range Folds(f) {
		from, _ := f.Lines().Position(fold.Span.Pos())
		to, _ := f.Lines().Position(fold.Span.End())
		got = append(got, fmt.Sprintf("%02d-%02d %s", from+1, to+1, fold.Kind))
	}
	slices.Sort(got)
	want := []string{
		"03-06 imports", "04-06 ", "08-12 ", "09-11 imports", "16-21 ", "18-19 comment", "23-25 ", "25-27 ", "29-31 ", "33-53 ",
		"34-35 comment", "36-42 ", "37-39 ", "39-41 ", "43-49 ", "44-48 ", "45-47 ", "50-52 ",
	}
	if !slices.Equal(got, want) {
		t.Errorf("got  %q\nwant %q", got, want)
	}
}

func TestOneLine(t *testing.T) {
	for _, code := range []string{
		"", " ", "a", " a", "a ", "a b", "a  b", "a\tb", "a\nb", "a \n b", "(a int, b string) !int", "a\x01b", "a \x01 b", "\u00f1 a", "a\u00a0b", "a\u0085b", "a \xff", "a b ", "\n",
	} {
		if got, want := oneLine(code), strings.Join(strings.Fields(code), " "); got != want {
			t.Errorf("%q gives %q, want %q", code, got, want)
		}
	}
}

// TestLabels checks which labels each jump is for, by line.
func TestLabels(t *testing.T) {
	src := `fn main() {
	one: for i in 0 .. 3 {
		f := fn () {
			one: for {
				break one
			}
		}
		f()
		if i == 1 {
			continue one
		}
	}
	one: for {
		break one
	}
	goto two
	two:
}
`
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config())
	src = s.File(path).Text()
	lineOf := func(off int) int { return strings.Count(src[:off], "\n") + 1 }
	want := map[int][]int{2: {2, 10}, 4: {4, 5}, 13: {13, 14}, 17: {16, 17}}
	found := 0
	for _, tok := range Tokens(s, path) {
		if TokenTypes[tok.Type] != "label" {
			continue
		}
		found++
		var lines []int
		def := 0
		for _, r := range Highlight(s, path, tok.Span.Pos()) {
			lines = append(lines, lineOf(r.Span.Pos()))
			if r.Def {
				def = lineOf(r.Span.Pos())
			}
		}
		if line := lineOf(tok.Span.Pos()); !slices.Contains(lines, line) || !slices.Equal(lines, want[def]) || (tok.Mods&1 != 0) != (line == def) {
			t.Errorf("in line %d: %v, declared in %d", line, lines, def)
		}
	}
	if found != 8 {
		t.Errorf("%d labels, not 8", found)
	}
}

// TestColors checks the colors of what has no declaration, and of what looks like
// something else.
func TestColors(t *testing.T) {
	src := `struct Box {
	n int
}

fn Box.of(n int) Box {
	return Box{n}
}

@[flag]
enum Mode {
	read
}

fn show[T](m Mode, t thread, x T) string {
	t.wait()
	list := []int{len: 2, cap: 2}
	count := fn [list] () int {
		return list.len
	}
	if m.has(.read) {
		return Box.of(count()).str()
	}
	return T.name + typeof(x).name
}
`
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	var got []string
	for _, tok := range Tokens(cache.New(vtest.Config()), path) {
		switch word := tok.Span.Text(src); word {
		case "of", "wait", "len", "cap", "list", "has", "str", "name":
			got = append(got, fmt.Sprintf("%s %s %b", word, TokenTypes[tok.Type], tok.Mods))
		}
	}
	want := []string{"of method 1", "wait method 100", "list variable 1", "len property 100", "cap property 100", "list variable 0",
		"list variable 0", "len property 100", "has method 100", "of method 0", "str method 100", "name property 100", "name property 100"}
	if !slices.Equal(got, want) {
		t.Errorf("got %q\nwant %q", got, want)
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

// TestLibraryColors checks that what builtin has for other flags is of the library too.
func TestLibraryColors(t *testing.T) {
	cfg := vtest.Config()
	cfg.VRoot = vtest.Write(t, "-- vlib/builtin/builtin.v --\nmodule builtin\n-- vlib/builtin/more_d_never.v --\nmodule builtin\n\nfn more() {\n}\n")
	for _, tok := range Tokens(cache.New(cfg), filepath.Join(cfg.VRoot, "vlib", "builtin", "more_d_never.v")) {
		if TokenTypes[tok.Type] == "function" && tok.Mods != 5 {
			t.Errorf("a function of builtin has the modifiers %b", tok.Mods)
		}
	}
}
