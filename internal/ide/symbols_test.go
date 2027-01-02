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
	eight struct { // of one
		a int /* of a */
	}
}

interface Eight {
	Nine
	ten() !int
mut:
	eleven int
	twelve(a int, // first
		...string)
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
		"  eight|struct { a int }|eight struct { // of one a int /* of a */ }",
		"Eight|interface",
		"  Nine|Nine|Nine",
		"  ten|fn () !int|ten() !int",
		"  eleven|int|eleven int",
		"  twelve|fn (a int, ...string)|twelve(a int, // first ...string)",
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

// TestHighlightOverloads looks for the methods that a type has for some of its values, by line.
func TestHighlightOverloads(t *testing.T) {
	src := `struct List[T] {}
fn (l List[T]) first() string { return 'any' }
fn (l List[int]) first() string { return 'int' }
fn test_any() { assert List[string]{}.first() == 'any' }
fn test_int() { assert List[int]{}.first() == 'int' }
`
	for _, name := range []string{"main.v", "main_test.v"} {
		path := filepath.Join(vtest.Write(t, "-- "+name+" --\n"+src), name)
		s := cache.New(vtest.Config())
		for _, x := range []struct{ at, want string }{{"first() string { return 'any'", "2 4"}, {"first() == 'int'", "3 5"}} {
			text := s.File(path).Text()
			var got []string
			for _, r := range Highlight(s, path, strings.Index(text, x.at)) {
				got = append(got, fmt.Sprint(strings.Count(text[:r.Span.Pos()], "\n")+1))
			}
			if got := strings.Join(got, " "); got != x.want {
				t.Errorf("%s in %s: got %s, want %s", x.at, name, got, x.want)
			}
		}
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
	return T.name + typeof(x).name + typeof(m).str()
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
		"list variable 0", "len property 100", "has method 100", "of method 0", "str method 100", "name property 100", "name property 100", "str method 100"}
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
	j := Tree(map[string]Tree{})
	if j is map[string]Tree {
		if v := j['a'] {
			println(v)
		}
	}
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

pub type Tree = int | map[string]Tree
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
	if want := []string{"[]Shape", "&Shape", "C.point", "Box[int]", "&lists.List[string]", "Tree", "Tree"}; !slices.Equal(got, want) {
		t.Errorf("got %q, want %q", got, want)
	}
}

// TestRoles checks the colors of the names whose declaration does not tell.
func TestRoles(t *testing.T) {
	src := `struct Base {
	n int
}

struct One {
	Base
	name string
}

struct Two {
	name string
}

type Any = One | Two

fn show(any Any) {
	$if linux && never ? {
	}
	one := One{
		Base: Base{1}
	}
	println(one.Base.n)
	match any {
		One, Two { println(any.name) }
	}
	list := chan int{cap: 2}
	i1, n := 1, u24(2)
	println(i24(n) + i1)
	sql list {
		select from Two where name == list order by name
	} or {}
}
`
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	var got []string
	for _, tok := range Tokens(cache.New(vtest.Config()), path) {
		switch word := tok.Span.Text(src); word {
		case "Base", "linux", "never", "name", "cap", "i1", "u24", "i24":
			got = append(got, fmt.Sprintf("%s %s %b", word, TokenTypes[tok.Type], tok.Mods))
		}
	}
	want := []string{"Base struct 1", "Base struct 0", "name property 1", "name property 1", "linux variable 110", "never variable 110",
		"Base property 0", "Base struct 0", "Base property 0", "name property 0", "cap property 100",
		"i1 variable 1", "u24 type 100", "i24 type 100", "i1 variable 0", "name property 0", "name property 0"}
	if !slices.Equal(got, want) {
		t.Errorf("got %q\nwant %q", got, want)
	}
}

// TestHighlights counts the places that are highlighted with the one at the mark: a closure
// has a copy of err, a branch for several types uses what each of them has, and a function
// can be another one for some platform.
func TestHighlights(t *testing.T) {
	const types = "struct A {\n\tname string\n}\n\nstruct B {\n\tname string\n}\n\ntype Any = A | B | int\n\n"
	for _, src := range []string{
		"fn f() ! {\n}\n\nfn main() {\n\tf() or {\n\t\tshow := fn [err] () string {\n\t\t\treturn ^err.msg()\n\t\t}\n\t\tprintln(err)\n\t}\n}\n",
		types + "fn f(x Any) {\n\tmatch x {\n\t\tA, B { println(x.^name) }\n\t\telse {}\n\t}\n}\n",
		types + "fn f(x Any, a A) {\n\tprintln(a.^name)\n\tmatch x {\n\t\tA, B { println(x.name) }\n\t\telse {}\n\t}\n}\n",
		"$if windows {\n\tfn size() int { return 1 }\n} $else {\n\tfn size() int { return 2 }\n}\n\nfn main() {\n\tprintln(^size())\n}\n",
		"module lib\n\nfn size() int { return 1 }\n\nfn twice() int { return ^size() + size() }\n-- main.c.v --\nmodule lib\n\nfn size() int { return 2 }\n",
		"struct A {\n\tname string @[sql: 'title']\n}\n\nfn f(db int, name string) ! {\n\tsql db { select from A where ^title == name order by name }!\n}\n",
	} {
		before, after, _ := strings.Cut(src, "^")
		path := filepath.Join(vtest.Write(t, "-- main.v --\n"+before+after), "main.v")
		if n := len(Highlight(cache.New(vtest.Config()), path, len(before))); n != 3 {
			t.Errorf("%d places, not 3, in\n%s", n, src)
		}
	}
}

// TestReferencesWithoutImport asks for the places of what a file uses from a module that it
// does not import, or that is only in a file beside it.
func TestReferencesWithoutImport(t *testing.T) {
	for _, src := range []string{
		"-- main.v --\nfn main() {\n\tf := $embed_file('main.v')\n\tprintln(f.^len + f.len)\n}\n",
		"-- a.v --\nmodule a\n\npub struct A {\npub:\n\tname string @[sql: 'title']\n}\n-- main.v --\nimport a\n\nfn f(db int) ! {\n\tsql db { select from a.A where ^title == '' order by title }!\n}\n",
		"-- a.v --\nmodule a\n-- c.v --\nmodule c\n\npub fn one() int { return 1 }\n-- main.v --\nimport c\n\nfn main() {\n\tprintln(c.^one() + c.one())\n}\n",
	} {
		before, after, _ := strings.Cut(src, "^")
		path := filepath.Join(vtest.Write(t, before+after), "main.v")
		s := cache.New(vtest.Config())
		_, main, _ := strings.Cut(before, "-- main.v --\n")
		n := 0
		for _, r := range References(t.Context(), s, []string{filepath.Dir(path)}, path, len(main)) {
			if r.File.Path == path {
				n++
			}
		}
		if n != 2 {
			t.Errorf("%d places, not 2, in\n%s", n, src)
		}
	}
}

// TestInferred checks the types of the variables of a program, which it has in comments.
func TestInferred(t *testing.T) {
	src := `type Text = string
type Any = int | string
type Props = map[string]int

@[heap]
struct Node {
	n int
}

struct Point {
	x int
}

fn (p &Point) one(x int) int {
	return p.x + x
}

struct C.thing {
	name voidptr
}

interface Placed {
	x int
}

enum Head {
	from
	to
}

const flags = C.O_RDWR | C.O_CREAT
const three = [1, 2, 3]!

$if never ? {
	struct Window {
		title string
	}

	fn window() Window {
		return Window{}
	}
}

fn text() Text {
	return 'a'
}

fn maybe() ?string {
	return none
}

fn pair() (int, string) {
	return 1, 'a'
}

fn conv[T](s string) T {
	return T{}
}

fn branches(on bool, b u8, head Head, p Point) {
	a := if on { none } else { 'a' } // ?string
	c := if on { b } else { \x60x\x60 } // u8
	d := match head { .from { b } .to { \x60x\x60 } } // rune
	e := if on { 1.5 } else { f64(2) } // f64
	f := if on { 0 } else { u64(2) } // int
	g := if on { Any(1) } else { 2 } // Any
	h := if on { maybe() or { panic('') } } else { 'b' } // string
	i, j := if on { pair() } else { 0, '' } // int, string
	k := $if never ? { missing() } $else { 'a' } // string
	l := {'a': Any(1), 'b': missing()} // map[string]Any
	m := if on { &p } else { unsafe { voidptr(0) } } // &Point
}

fn numbers(b u8, on bool) {
	g := b + if on { 1 } else { 2 } // int
	h := union { b: b } // union
	j := union {} // union
	i := [struct { b: b }] // []struct
	a := b - \x600\x60 // rune
	c := u64(1) + i64(2) // i64
	d := text() + '!' // string
	e := [0, i64(2)] // []int
	f := [1, 2.5] // []f64
}

fn members(p Props, placed Placed, any Any, on bool) {
	a := Point.one // fn (&Point, x int) int
	c := string.trim_space // fn (string) string
	d := three.map(it * 2) // [3]int
	e := Head.from(1) or { return } // Head
	f := p.clone() // Props
	g := [maybe()].first() or { 'a' } // string
	h := &C.thing(unsafe { nil }).name // voidptr
	if placed is Point {
		i := *placed // Point
	}
	match any {
		int, string {
			j := any.str() // string
		}
	}
	k := maybe() // ?string
	if on || k != none {
		l := k or { '' } // string
	}
}

fn foreign() {
	a := $d('flag', 'x') // string
	b := C.O_RDWR // int
	c := C.timeval{} // C.timeval
	d := flags // int
	$if never ? {
		e := window() // Window
		f := e.title // string
	}
}

fn result() int {
	defer {
		a := $res() // int
	}
	return 1
}

fn shared_value(any Any, ready chan int) {
	match any {
		int, string {
			a := any // Any
		}
	}
	b := $zero(Point) // Point
	c := $new(Point) // &Point
	d := []typeof(b){} // []Point
	e := first_of({'a': 'b'}) // string
	f := select { // bool
		_ := <-ready {
		}
	}
	db := 1 // int
	g := sql db { // ?f64
		select max(price) from Row
	}!
}

struct Row {
	price f32
}

fn first_of[T](m map[string]T) T {
	return m['a']
}

fn generic[T](s string, t T) {
	a := conv[T](s) // T
	$if T is string {
		b := t.to_upper() // string
	}
}

struct Box[T] {
	value T
}

fn (b Box[[]T]) first(x T) T {
	a := b.value[0] // T
	return a
}

fn receiver(b Box[[]f64]) {
	a := b.first(1) // f64
}

type Maybe = ?int

fn opened[T](t T, held map[string]T, mut options map[string]Maybe) {
	if a := t {
	}
	if e := held['a'] { // T
	}
	b := C.lower_case
	for _, mut c in &options { // Maybe
		d := c // Maybe
	}
}

fn (mut node Node) lend(points map[string]Point) {
	a := node // Node
	fn [mut node] () {
		b := unsafe { node } // &Node
	}()
	for _, mut c in &points { // &Point
		d := c // &Point
	}
}

type Rows = [][2]int
type RowsRef = &Rows
type Bytes = []u8

struct Slot[T] {
	v ?T
}

fn copies(o ?int, or_two ?int, any Any, bytes Bytes, slot Slot[?int], held map[string]?int) {
	if o == none {
		return
	}
	a := o // int
	if or_two == none || any is int {
		return
	}
	b := or_two // ?int
	mut c := maybe() // ?string
	assert c != none
	d := c // ?string
	e := bytes.clone() // []u8
	f := slot.v or { return } // int
	g := held['a'] or { none } // ?int
	$for attr in Node.attributes { // VAttribute
		$if attr is Point {
			h := attr // VAttribute
		}
	}
}

fn lists(mut rows RowsRef, mut points &map[string]Point) {
	shared a := &[1] // &[]int
	rlock a {
		for b in a { // int
		}
	}
	for c in rows { // [2]int
	}
	for mut d in rows { // &[2]int
	}
	for _, e in (points) { // Point
	}
	$for part in 'a/b'.split('/') { // string
		f := part.trim_space() // string
	}
}

type Parse[T] = fn (string) !T

interface Gettable[T] {
	get() T
}

fn (s Slot[T]) get() T {
	return s.v or { panic('') }
}

fn got[T](x Gettable[T]) T {
	return x.get()
}

fn (s Slot[T]) called[T](parse Parse[T], x T) ! {
	a := parse[T]('')! // T
	b := s.get[T]() // T
	c := 1 / x // T
	d := conv[map[string]int{}]('') // map[string]int
}

fn accessed(o ?Point, p ?&int, pp &&Point) {
	a := $zero(typeof(o).payload_type) // Point
	b := $new(typeof(p).payload_type.pointee_type) // &int
	c := $zero([]typeof(o).payload_type{}) // []Point
	d := **pp // Point
	e := got(Slot[string]{}) // string
}

struct Pages {
	left int
}

fn (mut p Pages) next() ?[]int {
	return none
}

fn addresses(o ?int, mut m ?int, any Any, mut pages Pages) {
	a := &o // ?&int
	b := &m // &?int
	c := unsafe { __addr(three) } // &[3]int
	d := [1, 2].to_fixed_size() // [2]int
	e := ?Maybe(1) // Maybe
	f := if any is int || any is string { any } else { Any(1) } // Any
	for mut g in pages { // []int
	}
}
`
	src = strings.ReplaceAll(src, `\x60`, "`")
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	got := map[int]string{}
	for _, h := range Hints(cache.New(vtest.Config()), path, syntax.Span{E: int32(len(src))}) {
		n := strings.Count(src[:h.At], "\n")
		if got[n] != "" {
			got[n] += ", "
		}
		got[n] += h.Text
	}
	for n, line := range strings.Split(src, "\n") {
		if _, want, _ := strings.Cut(line, " // "); got[n] != want {
			t.Errorf("%s: got %q", strings.TrimSpace(line), got[n])
		}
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
