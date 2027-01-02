package ide_test

import (
	"fmt"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// expected completes at the ¦ of main.v, which begins with head, and returns what fits there, in
// order.
func expected(t *testing.T, head, code, rest string) string {
	t.Helper()
	before, after, _ := strings.Cut(head+code, "¦")
	dir := vtest.Write(t, "-- v.mod --\nModule {}\n-- main.v --\n"+before+after+"\n"+rest)
	list := ide.Complete(cache.New(vtest.Config()), filepath.Join(dir, "main.v"), len(before))
	if list == nil {
		return "nothing"
	}
	var got []string
	for i, it := range list.Items {
		if list.Fits(i) {
			if got = append(got, it.Label); len(got) <= i && strings.Contains(code, " ¦") {
				t.Errorf("%s: %s comes after what does not fit", code, it.Label)
			}
		}
	}
	return strings.Join(got, ", ")
}

// TestExpected offers what has the type that is expected at a place before anything else.
func TestExpected(t *testing.T) {
	const head = `module main

import things

type Handler = fn (mut ctx Context) !

struct Context {
	name string
	opts things.Opts
}

struct Many {
	opts  things.Opts
	list  []things.Opts
	table map[string]int
	color things.Color
	maybe ?things.Color
	flag  bool
	fixed [2]int
	pipe  chan int
	ref   &things.Opts = unsafe { nil }
	hook  Handler = unsafe { nil }
	plain fn (things.Opts, int, int) ?string = unsafe { nil }
	shape Shape
	either Either
	err   IError
	text  string
}

interface Shape {
	area() int
}

struct Square {
	side int
}

fn (s Square) area() int {
	return s.side
}

type Either = Square | []int | string

type Named = Wide(Square) | Nothing

const usual = things.Opts{}

fn build(n int) things.Opts {
	return things.Opts{}
}

fn paint(c things.Color, o things.Opts) {}

fn point(o things.Opts, n int) {}

fn generic[T](one T, list []T, other []string, maybe ?int) {}

fn of_any[T]() things.Opts {
	return things.Opts{}
}

`
	for _, c := range []struct{ code, want string }{
		{"fn f(o things.Opts, n int) {\n\t_ := Many{opts: ¦}\n}", "things.Opts{}, o, build, usual, things.default_opts, things.Opts.new"},
		{"fn f(c Context, n int) {\n\t_ := Many{opts: ¦}\n}", "things.Opts{}, c.opts, build, usual, things.default_opts, things.Opts.new"},
		{"fn f(o things.Opts, n int) {\n\t_ := Many{opts: opt¦}\n}", "things.Opts{}, things.default_opts, things.Opts.new"},
		{"fn f(o things.Opts, n int) {\n\t_ := Many{opts: things.¦}\n}", "Opts{}, default_opts"},
		{"fn f(mut o things.Opts) {\n\to = things.¦\n\tprintln('')\n}", "Opts{}, default_opts"},
		{"fn f(l []things.Opts) {\n\t_ := Many{list: ¦}\n}", "[], []things.Opts{}, l"},
		{"fn f() {\n\t_ := Many{list: [¦]}\n}", "things.Opts{}, build, usual, things.default_opts, things.Opts.new"},
		{"fn f() {\n\t_ := Many{table: ¦}\n}", "map[string]int{}, {}"},
		{"fn f() {\n\t_ := Many{color: ¦}\n}", ".green, .red"},
		{"fn f() {\n\t_ := Many{color: re¦}\n}", ".red, .green"},
		{"fn f() {\n\t_ := Many{maybe: ¦}\n}", ".green, .red, none"},
		{"fn f(on bool) {\n\t_ := Many{flag: ¦}\n}", "false, true, on"},
		{"fn f() {\n\t_ := Many{fixed: ¦}\n}", "[2]int{}"},
		{"fn f() {\n\t_ := Many{pipe: ¦}\n}", "chan int{}"},
		{"fn f() {\n\t_ := Many{ref: ¦}\n}", "&things.Opts{}, unsafe { nil }"},
		{"fn f(o &things.Opts) {\n\t_ := Many{ref: ¦}\n}", "&things.Opts{}, unsafe { nil }"},
		{"fn f(h Handler) {\n\t_ := Many{hook: ¦}\n}", "fn {}, h"},
		{"fn f(s Square) {\n\t_ := Many{shape: ¦}\n}", "Square{}, s"},
		{"fn f(s Square) {\n\t_ := Many{either: ¦}\n}", "Square{}, []int{}, s"},
		{"fn f(s Square, n Named) {\n\tmut to := n\n\tto = ¦\n}", "Named.Nothing, Named.Wide, n"},
		{"fn f(s Square, n Named) {\n\tmut to := n\n\tto = Named.¦\n}", "Nothing, Wide"},
		{"fn f() {\n\t_ := Many{err: ¦}\n}", "error('')"},
		{"fn f(c Context, s string, n int) {\n\t_ := Many{text: ¦}\n}", "s, c.name"},

		{"fn f(o things.Opts) {\n\tpaint(¦)\n}", ".green, .red"},
		{"fn f(o things.Opts) {\n\tpaint(.red, ¦)\n}", "things.Opts{}, o, build, usual, things.default_opts, things.Opts.new"},
		{"fn f(mut o things.Opts) {\n\tpaint(.red, mut ¦)\n}", "o"},
		{"fn f(o things.Opts, mut m Many) {\n\tm.color = ¦\n}", ".green, .red"},
		{"fn f(o things.Opts, mut m Many) {\n\tmut p := o\n\tp = ¦\n}", "things.Opts{}, o, m.opts, build, usual, things.default_opts, things.Opts.new"},
		{"fn f(o things.Opts, mut l []things.Opts) {\n\tl << ¦\n}", "things.Opts{}, o, build, usual, things.default_opts, things.Opts.new"},
		{"fn f(o things.Color, c chan things.Color) {\n\tc <- ¦\n}", ".green, .red, o"},
		{"fn f(a things.Color, b things.Color) {\n\tif a == ¦ {}\n}", ".green, .red, b"},
		{"fn f(a things.Color) things.Color {\n\treturn ¦\n}", ".green, .red, a"},
		{"fn f(a things.Color) !things.Color {\n\treturn ¦\n}", ".green, .red, a"},
		{"fn f(on bool, n int) {\n\tif ¦ {}\n}", "on"},
		{"fn f(on bool, n int) {\n\tif n == 1 && !¦ {}\n}", "on"},
		{"fn f(a map[string]things.Color) {\n\t_ := a['a'] or { ¦ }\n}", ".green, .red"},
		{"fn f() {\n\tn := 1\n\t¦\n}", ""},
		{"fn f() {\n\tn := ¦\n}", ""},
		{"fn f(o things.Opts) {\n\t_ := Many{opts: ¦{}}\n}", ""},

		// Where V is strict.
		{"fn f(o &things.Opts) {\n\tpoint(¦, 1)\n}", "things.Opts{}, o, build, usual, things.default_opts, things.Opts.new"},
		{"fn f(o &things.Opts, a things.Opts) {\n\tmut p := a\n\tp = ¦\n}", "things.Opts{}, a, build, usual, things.default_opts, things.Opts.new"},
		{"fn f(o &int, n int, k int) {\n\tif n == ¦ {}\n}", "k"},
		{"fn f(o things.Opts, mut p things.Opts) {\n\tpaint(.red, mut ¦)\n}", "p"},
		{"fn f(o ?things.Color, c things.Color) {\n\tif o == ¦ {}\n}", "none"},
		{"fn f(o &things.Opts) {\n\tif o == ¦ {}\n}", "unsafe { nil }"},
		{"fn f(s Square, e Either) {\n\t_ := [e, ¦]\n}", "e"},
		{"fn f(s Square, e Either) {\n\tif e == ¦ {}\n}", ""},
		{"fn f(mut m Many, l []things.Opts) {\n\tm.list = ¦\n}", "[], []things.Opts{}"},
		{"fn f() (int, []string) {\n\treturn 0, ¦\n}", "[]string{}"},
		{"fn f(l []things.Opts) {\n\tl.sorted(¦)\n}", ""},
		{"fn f(mut l []int, n int) {\n\tl.sort(a < ¦)\n}", ""},
		{"fn f(p &u8, q &u8) {\n\t_ := p + ¦\n}", ""},
		{"fn f(mut l [][2]int, n int) {\n\tl << [¦]!\n}", "n"},
		{"fn f(m ?Square, s Square) Shape {\n\treturn ¦\n}", "Square{}, s"},
		{"fn f(l []things.Opts, on bool) {\n\tl.filter(¦)\n}", "on"},
		{"fn f(l []things.Opts, s []string) {\n\tgeneric(o, l, ¦)\n}", "[]string{}, s"},
		{"fn f(l []things.Opts, s []string) {\n\tgeneric(o, l, s, ¦)\n}", ""},
		{"fn f(n int, k int) {\n\t_ := int(¦)\n}", ""},
		{"fn f(s Square, k int) {\n\t_ := Either(¦)\n}", "Square{}, []int{}, s"},
		{"fn f(n int, k int) {\n\tm := n + ¦\n}", "k"},
		{"fn f(c things.Color) {\n\tmatch c {\n\t\t.red {}\n\t\t¦ {}\n\t}\n}", ".green"},
		{"fn f(c chan int, n int) {\n\tmut a := 1\n\tselect {\n\t\ta = ¦ {}\n\t}\n}", ""},
		{"const all = [things.Opts{}]\n\nfn f(l []things.Opts) {\n\t_ := Many{list: ¦}\n}", "[], []things.Opts{}, l"},
		{"const all = [things.Opts{}]\n\nfn g(l []things.Opts) {}\n\nfn f() {\n\tg(¦)\n}", "[], []things.Opts{}, all"},
		{"fn may() !string {\n\treturn ''\n}\n\nfn f(s string) {\n\tif may() == ¦ {}\n}", ""},
		{"fn f(a chan mut things.Opts, b chan &things.Opts) {\n\t_ := [a, ¦]\n}", "chan mut things.Opts{}, a"},
		{"fn f(mut l [][]string, words []string, s string) {\n\tl << [¦, s]\n}", "s"},
		{"fn f(mut l [][]string, words []string, s string) {\n\tl << [¦, words]\n}", "[]string{}, words"},
		{"fn f(mut a [][]int, l []int) {\n\ta << [¦, 2]\n}", ""},
		{"fn f(mut n int, k int) {\n\t_ := [k, ¦]\n}", "k"},
		{"fn f(p &[2]int, k int) {\n\tif p != [¦, [3, 5]!]! {}\n}", ""},
		{"fn f(mut p voidptr, q voidptr) {\n\tp += ¦\n}", ""},
		{"fn f(mut x f64, y f64) {\n\tx %= ¦\n}", ""},
		{"fn f(mut x f64, y f64) {\n\tx += ¦\n}", "y"},
		{"fn f(a bool, b bool) {\n\t_ := a + ¦\n}", ""},
		{"fn f(a int, b int, x f32) {\n\t_ := f32(1 << ¦)\n}", ""},
		{"fn f(mut x f64, a i64, b i64) {\n\tx = a / ¦\n}", ""},
		{"fn f(o ?Either, e Either) {\n\t_ := ?Either(¦)\n}", "Square{}, []int{}, e"},
		{"struct Link {\n\tnext ?&Square\n}\n\nfn f(s &Square) {\n\t_ := Link{next: ¦}\n}", "&Square{}, none"},
		{"struct Link {\n\tnext ?Shape\n}\n\nfn f(s &Square, t Square) {\n\t_ := Link{next: ¦}\n}", "Square{}, none, t"},
		{"struct Link {\n\thooks [2]fn (int) int\n}\n\nfn f() {\n\t_ := Link{hooks: ¦}\n}", ""},
		{"const all = {'a': 1}\n\nfn f() {\n\t_ := Many{table: ¦}\n}", "map[string]int{}, {}"},
		{"fn u8() int {\n\treturn 1\n}\n\nfn ten() int {\n\treturn 1\n}\n\nfn f(k int) {\n\tif k == ¦ {}\n}", "ten"},
		{"fn f(l []int) []things.Opts {\n\treturn l.map(¦)\n}", "things.Opts{}, build, usual, things.default_opts, things.Opts.new"},
		{"fn f(l []int) [][]int {\n\treturn l.map(¦)\n}", "[]int{}, l"},
		{"fn work(mut s Square) {}\n\nfn f(mut s Square) {\n\tspawn work(mut ¦)\n}", ""},
		{"fn work(shared s Square) {}\n\nfn f(s Square) {\n\twork(¦)\n}", ""},
		{"fn work(mut s Square) {}\n\nfn f(mut e Either) {\n\tif mut e is Square { work(mut ¦) }\n}", ""},
		{"struct Both {\n\te Either\n}\n\nfn f(b Both) {\n\tmut e := b.e\n\tif b.e is Square { e = ¦ }\n}", "Square{}, []int{}"},
		{"fn f(shared s Square) {\n\tmut t := Square{}\n\tt = ¦\n}", "Square{}"},
		{"fn f(shared s Square) {\n\tmut t := Square{}\n\trlock s { t = ¦ }\n}", "Square{}, s"},
		{"fn f(usual int) {\n\tpaint(.red, ¦)\n}", "things.Opts{}, build, things.default_opts, things.Opts.new"},
		{"fn f(mut x f32) {\n\tx %= ¦\n}", ""},
		{"fn all_of(list ...[]string) {}\n\nfn f(l []string) {\n\tall_of(l, ¦)\n}", "[]string{}, l"},
		{"fn f(l []int) {\n\tif l.map(things.Color.red) == l.map(¦) {}\n}", ""},
		{"fn f(on bool, s string) {\n\ta, b := if on { things.Color.red, 'a' } else { ¦, 'b' }\n}", ""},
		{"fn f(on bool, s string) {\n\ta, b := if on { 'a', 1 } else { ¦, 2 }\n}", ""},
		{"fn f(rows &[][2]int, k [2]int) {\n\tfor mut row in rows {\n\t\trow = ¦\n\t}\n}", ""},
		{"fn f(mut rows [][2]int) {\n\tfor mut row in rows {\n\t\trow = ¦\n\t}\n}", "[2]int{}"},
		{"type Ref = &int\n\nfn f(mut at Ref, k int) {\n\t*at = ¦\n}", ""},
		{"type Ref = &Square\n\nfn f(at Ref) {\n\tif [at] != [¦] {}\n}", "at"},
		{"fn f() {\n\tmut static n := Square{side: ¦}\n}", ""},
		{"fn f(a int, b int) {\n\t$if a == ¦ {}\n}", ""},
		{"fn f(a int, b int) {\n\t$if linux {\n\t\tif a == ¦ {}\n\t}\n}", "b"},
		{"struct Held {\n\tlist shared []string\n}\n\nfn take(l []string) {}\n\nfn f(h Held) {\n\ttake(¦)\n}", "[], []string{}"},
		{"struct Held {\n\tlist shared []string\n}\n\nfn take(l []string) {}\n\nfn f(h Held) {\n\trlock h.list { take(¦) }\n}", "[], []string{}, h.list"},
		{"struct Held {\n\tlist shared []string\n}\n\nfn take(l []string) {}\n\nfn f(h Held) {\n\ttake(h.¦)\n}", ""},
		{"fn f() {\n\trow := struct { a: 1 }\n\trows := [row, ¦]\n}", "row"},
		{"fn f(c things.Color) {\n\t_ := if c == .red {\n\t\t[things.Color.red]\n\t} else {\n\t\t[¦]\n\t}\n}", "c"},
		{"fn f(c things.Color) {\n\t_ := if c == .red {\n\t\t[c]\n\t} else {\n\t\t[c, ¦]\n\t}\n}", ".green, .red, c"},
		{"fn f(on bool) []things.Color {\n\treturn if on { [things.Color.red] } else { [¦] }\n}", ".green, .red"},
		{"interface Maybe {\n\tarea() ?int\n}\n\nfn f(s Square) Maybe {\n\treturn ¦\n}", ""},
		{"interface Maker[T] {\n\tmake_one() T\n}\n\nstruct Ints {}\n\nfn (i Ints) make_one() int {\n\treturn 1\n}\n\nstruct Texts {}\n\nfn (t Texts) make_one() string {\n\treturn 'a'\n}\n\nfn f() Maker[string] {\n\treturn ¦\n}", "Texts{}"},
		{"interface Risky {\n\tread() int\n}\n\nstruct Raw {}\n\n@[unsafe]\nfn (r Raw) read() int {\n\treturn 1\n}\n\nfn f() Risky {\n\treturn ¦\n}", ""},
		{"interface First {\n\tcopy() First\n}\n\ninterface Second {\n\tcopy() Second\n}\n\nstruct Leaf {}\n\nfn (l Leaf) copy() First {\n\treturn l\n}\n\nfn f(l Leaf) First {\n\treturn ¦\n}", "Leaf{}, l"},
		{"interface First {\n\tcopy() First\n}\n\ninterface Second {\n\tcopy() Second\n}\n\nstruct Leaf {}\n\nfn (l Leaf) copy() First {\n\treturn l\n}\n\nfn f(l Leaf) Second {\n\treturn ¦\n}", ""},
		{"fn f(o ?int, k int) {\n\tassert o != none\n\tif k == ¦ {}\n}", ""},
		{"fn f(o ?int, k int) {\n\tif o != none {\n\t\tif k == ¦ {}\n\t}\n}", "o"},
		{"struct Box[T] {\n\tv T\n\tn int\n}\n\nfn f(b Box[string], s string) {\n\tmut t := s\n\tt = b.¦\n}", "v"},
		{"struct Box[T] {\n\tv T\n\tn int\n}\n\nfn f[T](b Box[int], one T) {\n\tmut t := one\n\tt = b.¦\n}", ""},
		{"struct Box[T] {\n\tv T\n\tn int\n}\n\nfn f[T](b Box[T], one T, k int) {\n\tmut t := one\n\t$if T is int {\n\t\tt = ¦\n\t}\n}", "T{}, one, b.v"},
		{"struct Box[T] {\n\tv T\n\tn int\n}\n\nfn f[T](b Box[T], one T, k int) {\n\tmut t := one\n\t$if T is int {\n\t\tt = b.¦\n\t}\n}", "v"},
	} {
		if got := expected(t, head, c.code, things); got != c.want {
			t.Errorf("%s\noffers %s\nwant   %s", c.code, got, c.want)
		}
	}
}

// TestManyValues offers a variable whose name is typed even if the values that are expected and
// begin like it are more than what an answer can have.
func TestManyValues(t *testing.T) {
	var values strings.Builder
	for i := range 130 {
		fmt.Fprintf(&values, "\te%d\n", i)
	}
	for _, typ := range []string{"Errno", "int"} {
		snippet, _, _ := accept(t, "-- v.mod --\nModule {}\n-- main.v --\nenum Errno {\n"+values.String()+"}\n\n"+
			"fn f(e "+typ+") (int, Errno) {\n\treturn 1, e¦\n}\n", "e")
		if snippet != "e" {
			t.Errorf("a variable of type %s is offered as %s", typ, snippet)
		}
	}
	field, _, _ := accept(t, "-- v.mod --\nModule {}\n-- main.v --\nstruct Opts {\n\tone int\n}\n\nfn f(o Opts, n int) {}\n\nfn main() {\n\tone := 1\n\tf(one¦)\n}\n", "one")
	if field != "one: " {
		t.Errorf("%s comes before the field", field)
	}
}

// TestParameterFirst offers a parameter before its fields when its name is typed, and before it one
// that has the type that is expected when it is the name of the field.
func TestParameterFirst(t *testing.T) {
	const head = "module main\n\nstruct Config {\n\tredirect bool\n}\n\nfn get(redirect bool) {}\n\nfn f(config Config) {\n\tget("
	for typed, want := range map[string]string{"c": "config", "con": "config", "red": "config.redirect"} {
		dir := vtest.Write(t, "-- main.v --\n"+head+typed+")\n}\n")
		list := ide.Complete(cache.New(vtest.Config()), filepath.Join(dir, "main.v"), len(head)+len(typed))
		if got := list.Items[0].Label; got != want {
			t.Errorf("%s offers %s first, want %s", typed, got, want)
		}
	}
}

// TestExpectedText writes a function that is expected with names for what it takes.
func TestExpectedText(t *testing.T) {
	for typ, want := range map[string]string{
		"fn ()":                                "fn () { $1 }$0",
		"fn (mut ctx Context) !":               "fn (mut ctx Context) ! { $1 }$0",
		"fn (Context, int, int, string) ?":     "fn (ctx Context, n int, n2 int, s string) ? { $1 }$0",
		"fn (HTTPRequest, things.Opts) string": "fn (http_request HTTPRequest, opts things.Opts) string { return ${1:''} }$0",
		"fn ([]int, map[string]int, Main)":     "fn (list []int, items map[string]int, main2 Main) { $1 }$0",
		"fn () (int, ?bool)":                   "fn () (int, ?bool) { return ${1:0}, ${2:none} }$0",
		"fn () !Shape":                         "fn () !Shape { return error('$1') }$0",
		"fn () Shape":                          "nothing",
		"fn () ([]int, things.Color)":          "fn () ([]int, things.Color) { return ${1:[]int{\\}}, ${2:things.Color.red} }$0",
		"fn () !things.Opts":                   "fn () !things.Opts { return ${1:things.Opts{\\}} }$0",
	} {
		archive := "-- v.mod --\nModule {}\n-- main.v --\nmodule main\n\nimport things\n\nstruct Context {}\n\nstruct HTTPRequest {}\n\nstruct Main {}\n\ninterface Shape {\n\tarea() int\n}\n\nstruct S {\n\tx " + typ + " = unsafe { nil }\n}\n\nfn f() {\n\t_ := S{x: ¦}\n}\n" + things
		if got, _, _ := accept(t, archive, "fn {}"); got != want {
			t.Errorf("for %s it writes %q, want %q", typ, got, want)
		}
	}
}

// TestOnlyFields offers nothing else where only another field can come.
func TestOnlyFields(t *testing.T) {
	const head = "struct Opts {\n\tone int\n\ttwo int\n}\n\nfn f(n int, o Opts) {}\n\nfn g(o Opts, n int) {}\n\nfn h(n int, a ?string, b ?int, o Opts) {}\n\nfn main() {\n\tn := 1\n\t"
	for _, c := range []offers{
		{"f(1, one: 1, ¦)", "two", "n one println"},
		{"f(1, ¦)", "one, two, n", ""},
		{"g(one: 1, ¦)", "two, n", "one"},
		{"f(1,\n\t\tone: 1\n\t\t¦\n\t)", "two", "n one println"},
		{"f(¦)", "n", "one two"}, // the number has to come before the options
		{"f(tw¦)", "", "two"},
		{"h(1, ¦)", "one, two, n", ""}, // the options between may be left out
		{"h(1, tw¦)", "two", ""},
		{"h(1, 'a', tw¦)", "two", ""},
		{"h(1, one: 1, ¦)", "two", "one"},
		{"h(tw¦)", "", "two"},
	} {
		c.code += "\n}"
		c.check(t, "main.v", head)
	}
	offers{"fn main() {\n\t_ := Mine{¦}\n}\n" + things, "m", "n"}.check(t, "main.v", "import things\n\ntype Mine = things.Half\n\n")
}

// TestExpectedNil offers the same where V expects what `nil` is, whether a voidptr was expected
// before or not: what fits each of them is kept.
func TestExpectedNil(t *testing.T) {
	const code = "module main\n\nfn dao() voidptr {\n\treturn unsafe { nil }\n}\n\nfn may() ?voidptr {\n\treturn dao()\n}\n\nfn f() {\n\ty := may() or {  }\n\tz := unsafe { nil } or {  }\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+code), "main.v")
	at := strings.LastIndex(code, "or { ") + len("or { ")
	first := func(before ...int) (labels []string) {
		s := cache.New(vtest.Config())
		for _, off := range before {
			ide.Complete(s, path, off)
		}
		for _, it := range ide.Complete(s, path, at).Items[:5] {
			labels = append(labels, it.Label)
		}
		return labels
	}
	if got, want := first(strings.Index(code, "or { ")+len("or { ")), first(); !slices.Equal(got, want) {
		t.Errorf("%q after a voidptr, %q alone", got, want)
	}
}
