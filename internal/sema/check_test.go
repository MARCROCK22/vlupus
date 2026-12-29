package sema_test

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// want returns the errors a file announces in comments, by line.
func want(src string) map[int][]string {
	out := map[int][]string{}
	for i, line := range strings.Split(src, "\n") {
		if _, list, ok := strings.Cut(strings.TrimRight(line, "\r"), " // ERROR "); ok {
			out[i+1] = strings.Split(list, " // ERROR ")
		}
	}
	return out
}

func verify(t *testing.T, s *cache.Snapshot, path string) {
	t.Helper()
	f := s.File(path)
	in := s.Check(path)
	if in == nil {
		t.Fatalf("%s was not checked", path)
	}
	for _, e := range f.Unit().File.Errors() {
		t.Errorf("%s: syntax error: %s", filepath.Base(path), e.Msg)
	}
	got := map[int][]string{}
	for _, d := range in.Diags() {
		if d.Severity == sema.Error {
			line, _ := f.Lines().Position(d.Span.Pos())
			got[int(line)+1] = append(got[int(line)+1], d.Msg)
		}
	}
	all := want(f.Text())
	for line, msgs := range got {
		slices.Sort(msgs)
		slices.Sort(all[line])
		if !slices.Equal(msgs, all[line]) {
			t.Errorf("%s:%d: got %q, want %q", filepath.Base(path), line, msgs, all[line])
		}
		delete(all, line)
	}
	for line, msgs := range all {
		t.Errorf("%s:%d: nothing reported, want %q", filepath.Base(path), line, msgs)
	}
}

// TestPrograms runs over small programs that V 0.5.3 was asked about: it compiles
// those in accepted.txt and refuses those in rejected.txt.
func TestPrograms(t *testing.T) {
	for _, name := range []string{"accepted.txt", "rejected.txt"} {
		b, err := os.ReadFile(filepath.Join("testdata", name))
		if err != nil {
			t.Fatal(err)
		}
		s := cache.New(vtest.Config())
		dir := vtest.Write(t, strings.ReplaceAll(string(b), "\r\n", "\n"))
		for _, f := range vtest.Split(string(b)) {
			verify(t, s, filepath.Join(dir, f.Name))
		}
	}
}

// TestBuild checks where a test says that it is only for some platforms: V goes by the last
// line that begins with the words. Nothing is reported about code that is not built here.
func TestBuild(t *testing.T) {
	const never, always, code = "// vtest build: windows && linux\n", "// vtest build: windows || !windows\n", "fn f() {\n\tnothing()\n}\n"
	for name, tt := range map[string]struct {
		src    string
		silent bool
	}{
		"none":        {code, false},
		"first":       {never + code, true},
		"far":         {strings.Repeat("// more\n", 400) + never + code, true},
		"last":        {code + never, true},
		"two":         {always + never + code, true},
		"overruled":   {never + always + code, false},
		"in a body":   {"fn g() {\n" + never + "}\n" + code, true},
		"\\r\\n":      {strings.ReplaceAll(code+never, "\n", "\r\n"), true},
		"with reason": {"// vtest build: windows && linux // not yet\n" + code, true},
		"indented":    {"fn g() {\n\t" + never + "}\n" + code, false},
		"behind code": {"const a = 1 " + never + code, false},
		"quoted":      {"// Like `// vtest build: windows && linux`.\n// See " + never + code, false},
		"broken":      {"// vtest build: windows &&\n" + code, false},
	} {
		t.Run(name, func(t *testing.T) {
			path := filepath.Join(vtest.Write(t, "-- a_test.v --\n"+tt.src), "a_test.v")
			if got := cache.New(vtest.Config()).Check(path).Diags(); (len(got) == 0) != tt.silent {
				t.Errorf("got %v", got)
			}
		})
	}
}

// TestModules checks what one module may use of another.
func TestModules(t *testing.T) {
	dir := vtest.Write(t, `
-- v.mod --
Module {
	name: 'demo'
}
-- lib/lib.v --
module lib

const secret = 5

pub const answer = 42

struct Priv {
pub:
	a int
}

pub struct Pub {
	x   int
	run fn () int = hidden
pub:
	y int
pub mut:
	z int
}

enum Color {
	red
}

fn hidden() int {
	return secret
}

fn (p Pub) quiet() int {
	return p.x
}

pub fn (p Pub) loud() int {
	return p.quiet()
}

pub fn wide(p struct { size int }) int {
	return p.size
}
-- lib/lib_test.v --
module lib

fn test_private() {
	assert hidden() == 5
	assert Pub{}.quiet() == 0
	assert Pub{x: 1}.x == 1
}
-- lib/outside_test.v --
import lib

fn test_public() {
	assert lib.Pub{}.loud() == 0
	assert lib.hidden() == 5 // V lets tests call private functions
	assert lib.Pub{}.x == 0 // ERROR field `+"`x`"+` is private
}
-- main.v --
module main

import lib
import os
import missing.thing // ERROR cannot find module `+"`missing.thing`"+`

struct Wrap {
	lib.Pub
}

fn main() {
	println(lib.answer)
	println(lib.secret) // ERROR constant `+"`lib.secret`"+` is private
	println(lib.nothing) // ERROR module `+"`lib`"+` has no `+"`nothing`"+`
	println(lib.Color.red) // ERROR enum `+"`lib.Color`"+` is private
	println(lib.Priv{a: 1}) // ERROR struct `+"`lib.Priv`"+` is private
	mut p := lib.Pub{y: 1, z: 2}
	println(p.x) // ERROR field `+"`x`"+` is private
	println(p.quiet()) // ERROR method `+"`quiet`"+` is private
	println(p.run() + Wrap{}.quiet()) // V only minds that somebody reads the field
	println(p.run == unsafe { nil }) // ERROR field `+"`run`"+` is private
	p.z = 3
	p.y = 3 // ERROR field `+"`y`"+` is immutable: declare it after `+"`mut:`"+` in `+"`Pub`"+`
	println(Wrap{}.x)
	println(os.args.len + p.loud() + lib.wide(size: 1))
	thing.run()
	helper()
}
-- helper.v --
module main

fn helper() {}
-- helper_linux.c.v --
module main

fn only_linux() {
	helper()
}
`)
	s := cache.New(vtest.Config())
	for _, name := range []string{"lib/lib.v", "lib/lib_test.v", "lib/outside_test.v", "main.v", "helper.v", "helper_linux.c.v"} {
		verify(t, s, filepath.Join(dir, filepath.FromSlash(name)))
	}
}

// TestTypesOfModules has what V accepts, or not, of the types of another module, that it does not
// of those of `main`. It was asked with those of json2 and time.
func TestTypesOfModules(t *testing.T) {
	dir := vtest.Write(t, `
-- v.mod --
Module {
	name: 'demo'
}
-- data/data.v --
module data

pub struct Null {}

pub type Any = Null | int | []Any

pub fn read(s string) !Any {
	return Any(1)
}

pub fn size(a Any) !int {
	return 1
}
-- main.v --
module main

import data

struct Holder {
	null data .Null
}

fn again() data.Any {
	return data.read('a')
}

fn show(a data.Any) {
	println(a is ! data.Null)
}

fn main() {
	mut x := data.read('a')!
	x = data.read('b')
	show(x)
	show(data.read('c'))
	show(again())
	y := data.read('d')
	println(data.size(y)!)
	println([Any(1)])
	println(Holder{})
	z := data.read('e') // ERROR `+"`data.read()` returns `!data.Any`: handle the error with an `or {}` block, or propagate it with `!`"+`
	show(z)
}
`)
	verify(t, cache.New(vtest.Config()), filepath.Join(dir, "main.v"))
}

// TestHandlers has methods that answer requests of veb, which gives them `ctx`.
func TestHandlers(t *testing.T) {
	dir := vtest.Write(t, `
-- v.mod --
Module {
	name: 'site'
}
-- veb/veb.v --
module veb

pub struct Result {}

pub struct Context {}

pub fn (mut ctx Context) text(s string) Result {
	return Result{}
}
-- main.v --
module main

import veb

struct App {}

struct Context {
	veb.Context
}

pub fn (mut app App) index() veb.Result {
	return ctx.text('x')
}

pub fn (mut app App) show(id string) veb.Result {
	return ctx.text(id)
}

pub fn (mut app App) declared(mut ctx Context) veb.Result {
	return ctx.text('x')
}

pub fn (mut app App) named(mut context Context) veb.Result {
	return ctx.text('x') // ERROR undefined name `+"`ctx`"+`
}

pub fn (mut app App) other() veb.Result {
	app.show('a')
	app.show(mut ctx, 'a')
	app.show(mut ctx, 1) // ERROR `+"`app.show` expects `string` for `id`, not `int`"+`
	app.show(mut ctx) // ERROR `+"`app.show` expects 2 arguments, got 1"+`
	app.declared(mut ctx)
	return app.index(mut ctx)
}

fn main() {
	mut app := App{}
	app.index()
}
`)
	verify(t, cache.New(vtest.Config()), filepath.Join(dir, "main.v"))
}

// TestBranchImports has modules that only a branch imports. V reads those that it takes like
// the rest of the file, and nothing of the others.
func TestBranchImports(t *testing.T) {
	dir := vtest.Write(t, `
-- main.v --
module main

$match @OS {
	'linux' {
		import os
	}
	$else {
		import missing
	}
}

$if linux {
	$if !windows {
		import rand
		import gone // ERROR cannot find module `+"`gone`"+`
	} $else {
		import rand
	}
} $else {
	import other
}

fn main() {
	println(os.args.len + rand.intn(1)!)
	println(os.nothing) // ERROR module `+"`os`"+` has no `+"`nothing`"+`
	gone.run()
	missing.run()
	other.run()
}
`)
	cfg := vtest.Config()
	cfg.Target = project.Target{OS: "linux", Arch: "amd64"}
	s, path := cache.New(cfg), filepath.Join(dir, "main.v")
	verify(t, s, path)
	for _, d := range s.Check(path).Diags() {
		if d.Severity != sema.Error {
			t.Errorf("%s", d.Msg)
		}
	}
}

// TestSeveralTypes gives a value that is one of several structs to who takes any of them.
func TestSeveralTypes(t *testing.T) {
	dir := vtest.Write(t, `
-- main.v --
interface Value {
	kind() int
}

interface Node {
	values []Value
}

struct Number {
	n int
}

fn (x Number) kind() int {
	return 1
}

struct List {
	values []Value
}

fn (x List) kind() int {
	return 2
}

struct Block {
	values []Value
}

fn (x Block) kind() int {
	return 3
}

fn same(a Node, b Node) bool {
	return a.values.len == b.values.len
}

fn equal(a Value, b Value) bool {
	return match a {
		Number { a.n == (b as Number).n }
		List, Block { same(a, b as Node) }
		else { false }
	}
}

fn main() {
	println(equal(Number{1}, List{}))
}
`)
	verify(t, cache.New(vtest.Config()), filepath.Join(dir, "main.v"))
}

// TestNeighbours has the files of several modules in a folder, which V builds together.
func TestNeighbours(t *testing.T) {
	dir := vtest.Write(t, `
-- circle.v --
module circle

pub fn area() int {
	return 1
}
-- main.v --
module main

import circle
import square

fn main() {
	println(circle.area() + square.area())
	println(square.nothing) // ERROR module `+"`square`"+` has no `+"`nothing`"+`
}
-- square.v --
module square

pub fn area() int {
	return 1
}
`)
	verify(t, cache.New(vtest.Config()), filepath.Join(dir, "main.v"))
}

// TestMissingModule uses a module that is not there, which is the only thing to say.
func TestMissingModule(t *testing.T) {
	dir := vtest.Write(t, `
-- main.v --
module main

import errno // ERROR cannot find module `+"`errno`"+`
import more { Thing, make } // ERROR cannot find module `+"`more`"+`

fn thing() Thing {
	return make()
}

fn f() ! {
	for key, value in errno.items() {
		println(key.len + value.len)
	}
	x := errno.table['a']!
	for k, v in x {
		println(k.starts_with('a'))
		println(v + 'a')
	}
	println(errno.einval)
	println(errno.get().str())
}

fn main() {
	f()!
}
`)
	verify(t, cache.New(vtest.Config()), filepath.Join(dir, "main.v"))
}

// TestSameName has a generic method named like a private field, a function named like
// a constant, and what a module lets others do with its private structs.
func TestSameName(t *testing.T) {
	dir := vtest.Write(t, `
-- v.mod --
Module {
	name: 'demo'
}
-- main.v --
module main

import win

struct App {
	x int
}

struct Holder {
	win.Base
}

fn main() {
	mut w := win.Window{}
	mut a := w.state[App]()
	println(a.x)
	println(w.list[0](3))
	b := w.wrap().state[App]()
	println(b.x)
	println(w.items[0].y)
	println(w.state) // ERROR field `+"`state`"+` is private
	h := Holder{}
	println(h.Base)
	println(win.reset() + win.reset)
	println(win.Env.make(3))
	println(win.Env.hidden()) // ERROR function `+"`win.hidden`"+` is private
	f := win.secret // only calls are refused
	println(f())
	println(win.secret()) // ERROR function `+"`win.secret`"+` is private
}
-- win/win.v --
module win

pub struct Item {
pub:
	y int
}

pub struct Window {
	state voidptr = unsafe { nil }
pub:
	list  []fn (int) int
	items []Item
}

pub fn (w &Window) state[T]() &T {
	return unsafe { &T(w.state) }
}

pub fn (w &Window) wrap() &Window {
	return unsafe { w }
}

struct Base {
pub mut:
	x int
}

fn secret() int {
	return 1
}

pub const reset = 'a'

pub fn reset() string {
	return reset
}

struct Env {
	x int
}

pub fn Env.make(i int) &Env {
	return &Env{i}
}

fn Env.hidden() int {
	return 1
}
`)
	s := cache.New(vtest.Config())
	verify(t, s, filepath.Join(dir, "main.v"))
	verify(t, s, filepath.Join(dir, "win", "win.v"))
}

// TestInnerFunction declares a function where V does not allow it, in code whose type is
// wanted and nothing else.
func TestInnerFunction(t *testing.T) {
	dir := vtest.Write(t, `
-- a.v --
module main

const size = if true {
	fn inner() {}
	1
} else {
	2
}

fn main() {
	println(size.str())
	x := [1].map(fn (n int) int {
		fn inner() {}
		return n
	})
	println(x.len.str())
}
`)
	s := cache.New(vtest.Config())
	path := filepath.Join(dir, "a.v")
	for _, d := range s.Check(path).Diags() {
		t.Errorf("reports %q", d.Msg)
	}
	use := s.Check(path).UseAt(strings.Index(s.File(path).Text(), "size.str"))
	if use == nil || s.World(s.Config.Target).TypeOf(use.Obj) == nil {
		t.Error("the constant has no type")
	}
}

// TestConstraints finds what a type parameter can be, as with any other type.
func TestConstraints(t *testing.T) {
	const src = `interface Named {
	name string
}

struct Foo {
	name string
}

struct Box[T Named] {
	a T
}

fn greet[T Named](a T) {
	println(a.name)
}

fn main() {
	greet(Foo{'a'})
	println(Box[Foo]{}.a)
}
`
	dir := vtest.Write(t, "-- a.v --\n"+src)
	s := cache.New(vtest.Config())
	path := filepath.Join(dir, "a.v")
	verify(t, s, path)
	for _, at := range []string{"Named] {", "Named](a"} {
		if use := s.Check(path).UseAt(strings.Index(src, at)); use == nil || use.Obj.Name != "Named" {
			t.Errorf("%q is not found", at)
		}
	}
}

// TestTypes checks the types that values with several ones have, with what V said of each.
func TestTypes(t *testing.T) {
	const program = `
type Pet = Item | int
type Same = Item
type Num = int
type Big = i64

struct Item {}

fn f(c bool, a32 i32, a64 i64, n int, f f32, d f64, b u8, r rune, num Num, big Big, item Item, same Same, pet Pet, text string) {
	x := `
	for code, want := range map[string]string{
		"if c { a32 } else { n }":                       "i32",
		"if c { n } else { a32 }":                       "int",
		"if c { 0 } else { a64 }":                       "int",
		"if c { a64 } else { 0 }":                       "i64",
		"if c { f } else { 1.0 }":                       "f32",
		"if c { 1.0 } else { f }":                       "f64",
		"if c { 0 } else { d }":                         "int",
		"if c { a64 } else { d }":                       "i64",
		"if c { b } else { r }":                         "rune",
		"if c { text[0] } else { ` ` }":                 "u8",
		"if c { 0 } else { num }":                       "Num",
		"if c { num } else { n }":                       "Num",
		"if c { item } else { same }":                   "Item",
		"if c { same } else { item }":                   "Same",
		"if c { item } else { pet }":                    "Pet",
		"if c { pet } else { item }":                    "Pet",
		"if c { none } else { 5 }":                      "?int",
		"if c { &item } else { voidptr(0) }":            "&Item",
		"if c { if c { a32 } else { n } } else { a64 }": "i32",
		"match n { 1 { a32 } 2 { a64 } else { n } }":    "i32",
		"if c { 'a' } else { exit(1) }":                 "string",
		"if c { n } else { text }":                      "unknown",
		"b - r":                                         "rune",
		"r - b":                                         "rune",
		"b + 1":                                         "u8",
		"b * n":                                         "int",
		"a64 * f":                                       "f32",
		"num * n":                                       "int",
		"num * 2":                                       "int",
		"5 * big":                                       "i64",
		"big / 5":                                       "i64",
		"big / big":                                     "Big",
		"-num":                                          "Num",
	} {
		if got := typeOfX(t, program[1:]+code+"\n\tprintln(x)\n}\n"); got != want {
			t.Errorf("%s: it is %s, not %s", code, got, want)
		}
	}
	for program, want := range map[string]string{
		"fn most[T]() T {\n\treturn T{}\n}\n\nfn f[T](v T) {\n\tx := most[T]()\n\tprintln(x)\n}\n":                                                                                                   "T",
		"fn f(byte string) {\n\tx := byte\n\tprintln(x)\n}\n":                                                                                                                                        "string",
		"fn f() {\n\tx := union {}\n\tprintln(x)\n}\n":                                                                                                                                               "union",
		"fn f() {\n\tbox := union { part: struct {} }\n\tx := box.part\n\tprintln(x)\n}\n":                                                                                                           "struct",
		"fn f(list []int) {\n\tg := fn (x typeof(list[0])) {\n\t\tprintln(x)\n\t}\n}\n":                                                                                                              "int",
		"type Opt[T] = Some(T) | Nothing\n\nfn f(o Opt[int]) {\n\tmatch o {\n\t\tOpt.Some(x) { println(x) }\n\t\telse {}\n\t}\n}\n":                                                                  "int",
		"type Shape = Round(int) | Nothing\n\nfn f(x Shape) {\n\tif x is Shape.Round {\n\t\tprintln(x)\n\t}\n}\n":                                                                                    "Shape",
		"@[translated]\nmodule main\n\nfn f(c bool) {\n\tx := if c { c } else { 42 }\n\tprintln(x)\n}\n":                                                                                             "int",
		"@[translated]\nmodule main\n\nfn f(c bool) {\n\tx := if c { c } else { 2.5 }\n\tprintln(x)\n}\n":                                                                                            "f64",
		"@[translated]\nmodule main\n\nfn f() {\n\tx := true + 2\n\tprintln(x)\n}\n":                                                                                                                 "int",
		"@[translated]\nmodule main\n\nfn f(c bool, a u8) {\n\tx := if c { a } else { a }\n\tprintln(x)\n}\n":                                                                                        "int",
		"@[translated]\nmodule main\n\nfn f(a u32, b i32) {\n\tx := b + a\n\tprintln(x)\n}\n":                                                                                                        "u32",
		"@[translated]\nmodule main\n\nenum Kind {\n\ta\n}\n\nfn f(c bool, k Kind) {\n\tx := if c { k } else { c }\n\tprintln(x)\n}\n":                                                               "int",
		"@[translated]\nmodule main\n\nenum Kind as u64 {\n\ta\n}\n\nfn f(c bool, k Kind) {\n\tx := if c { k } else { c }\n\tprintln(x)\n}\n":                                                        "u64",
		"fn f(mut list []int) {\n\tx := *list\n\tprintln(x)\n}\n":                                                                                                                                    "[]int",
		"fn of[T](m map[string]T) T {\n\treturn m['a']\n}\n\nfn f() {\n\tx := of({\n\t\t'a': 'b'\n\t})\n\tprintln(x)\n}\n":                                                                           "string",
		"struct List[T] {\n\titem T\n}\n\nfn one[T]() List[T] {\n\treturn List[T]{}\n}\n\nconst x = one[int]()\n\nfn f() {\n\tprintln(x)\n}\n":                                                       "List[int]",
		"fn may[T]() !T {\n\treturn T{}\n}\n\nconst x = may[int]() or { panic(err) }\n\nfn f() {\n\tprintln(x)\n}\n":                                                                                 "int",
		"$if some_flag ? {\n\tconst x = 1\n} $else {\n\tconst x = 2\n}\n\nfn f() {\n\tprintln(x)\n}\n":                                                                                               "int",
		"$if some_flag ? {\n\tconst x = 1\n} $else {\n\tconst x = ''\n}\n\nfn f() {\n\tprintln(x)\n}\n":                                                                                              "unknown",
		"struct C.stat {\n\tst_size int\n}\n\nfn C.stat(path &char, st &C.stat) int\n\nfn f() {\n\tx := C.stat{}\n\tprintln(x)\n}\n":                                                                 "C.stat",
		"struct C.stat {\n\tst_size int\n}\n\nfn C.stat(path &char, st &C.stat) int\n\nfn f(s &C.stat) {\n\tx := C.stat(c'a', s)\n\tprintln(x)\n}\n":                                                 "int",
		"fn f(ch chan int) {\n\tx := select {\n\t\t_ := <-ch { true }\n\t}\n\tprintln(x)\n}\n":                                                                                                       "bool",
		"struct Box[T] {\n\titem T\n}\n\nfn (b Box[T]) at(i int) T {\n\treturn b.item\n}\n\nfn f(b Box[string]) {\n\tx := b.at[string](0)\n\tprintln(x)\n}\n":                                        "string",
		"type Make[T] = fn (s string) T\n\nfn f[T](make Make[T]) {\n\tx := make[T]('')\n\tprintln(x)\n}\n":                                                                                           "T",
		"struct Box[T] {}\n\nfn (b Box[T]) size() int {\n\treturn 1\n}\n\nfn (b Box[T]) f() {\n\tx := size()\n\tprintln(x)\n}\n":                                                                     "int",
		"interface Has[T] {\n\tget() T\n}\n\nstruct One {}\n\nfn (o One) get() int {\n\treturn 1\n}\n\nfn of[T](h Has[T]) T {\n\treturn h.get()\n}\n\nfn f() {\n\tx := of(One{})\n\tprintln(x)\n}\n": "int",
		"fn pick[T](call fn (T) int, item T) {}\n\nfn f() {\n\tpick(|x| println(x), 'a')\n}\n":                                                                                                       "string",
		"fn of[T]() T {\n\treturn T{}\n}\n\nfn f() {\n\tx := of[[]string{}]()\n\tprintln(x)\n}\n":                                                                                                    "[]string",
		"fn f() {\n\tmut n := 1\n\tx := n++\n\tprintln(x)\n}\n":                                                                                                                                      "int",
		"fn f() {\n\tx := [1, 10].to_fixed_size()\n\tprintln(x)\n}\n":                                                                                                                                "[2]int",
		"type Some = int | string\n\nfn f(v Some) {\n\tmatch v {\n\t\tint, string {\n\t\t\tx := v\n\t\t\tprintln(x)\n\t\t}\n\t}\n}\n":                                                                "Some",
		"struct Box {\n\tlist ?[]int\n}\n\nfn f(b Box) {\n\tfor x in b.list {\n\t\tprintln(x)\n\t}\n}\n":                                                                                             "int",
		"type Rows = [][2]int\n\ntype Ref = &Rows\n\nfn f(r Ref) {\n\tfor x in r {\n\t\tprintln(x)\n\t}\n}\n":                                                                                        "&[2]int",
		"fn f[T](x T) {\n\t$if x is $map {\n\t\tprintln(x)\n\t}\n}\n":                                                                                                                                "T",
		"fn f[T](x T) {\n\t$for v in T.variants {\n\t\tif x is v {\n\t\t\tprintln(x)\n\t\t}\n\t}\n}\n":                                                                                               "T",
		"struct Node {\n\tup ?&Node\n}\n\nfn f(n Node) {\n\tif n.up == nil {\n\t} else {\n\t\tx := n.up\n\t\tprintln(x)\n\t}\n}\n":                                                                   "&Node",
		"struct A {}\n\nfn f() {\n\tmut x := ?A(none)\n\tif x == none {\n\t\tx = A{}\n\t\tprintln(x)\n\t}\n}\n":                                                                                      "A",
		"struct A {}\n\nfn f() {\n\tmut x := ?A(none)\n\tx = A{}\n\tprintln(x)\n}\n":                                                                                                                 "?A",
		"fn f(o ?int) {\n\tassert o != none\n\tx := o\n\tprintln(x)\n}\n":                                                                                                                            "?int",
		"fn f(o ?int) {\n\tassert o != none && true\n\tx := o\n\tprintln(x)\n}\n":                                                                                                                    "int",
		"enum Kind {\n\ta\n}\n\nfn f(k Kind) {\n\tx := k >>> 1\n\tprintln(x)\n}\n":                                                                                                                   "unknown",
		"struct A {}\n\nfn f() {\n\tx := $new(A)\n\tprintln(x)\n}\n":                                                                                                                                 "&A",
	} {
		if got := typeOfX(t, program); got != want {
			t.Errorf("%s: it is %s, not %s", program, got, want)
		}
	}
}

// typeOfX returns the type of the variable x that a program prints.
func typeOfX(t *testing.T, program string) string {
	t.Helper()
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+program), "main.v")
	in := cache.New(vtest.Config()).Check(path)
	u := in.UseAt(strings.LastIndex(program, "x)"))
	if u == nil || u.Obj == nil {
		return "nothing"
	}
	typ := u.Type
	if typ == nil {
		typ = in.World.TypeOf(u.Obj)
	}
	return sema.Format(sema.Settled(typ), in.Pkg)
}
