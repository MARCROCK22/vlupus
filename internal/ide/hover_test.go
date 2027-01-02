package ide_test

import (
	"fmt"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// Each comment `/*: text */` is what hovering over the name after it shows.
var hovers = map[string]string{
	"numbers of enums": `
const base = 40

type Big = int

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
	tens  = 010
	big   = Big(3)
	power = u64(2) ** 40
	here  = $if solaris { 1 } $else { 0 }
	next
}

enum Wide as u64 {
	high = 0xFFFF_FFFF_FFFF_FFF0
	next
	all  = ~u64(0)
	odd  = .high >> 1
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
	println(Color./*: Color.tens = 010 (10) */tens)
	println(Color./*: Color.big = Big(3) (3) */big)
	println(Color./*: Color.power = u64(2) ** 40 (1099511627776) */power)
	println(Color./*: Color.next = 1 */next)
	println(Wide./*: Wide.high = 0xFFFF_FFFF_FFFF_FFF0 (18446744073709551600) */high)
	println(Wide./*: Wide.next = 18446744073709551601 */next)
	println(Wide./*: Wide.all = ~u64(0) (18446744073709551615) */all)
	println(Wide./*: Wide.odd = .high >> 1 */odd)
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
	println(names./*: fn sorted(callback fn (string, string) int) []string */sorted())
}
`,
	"what the types of a constraint have": `
type Sized = string | []int

struct Pair[T Sized] {
	one T
}

fn size[T Sized](x T) int {
	return x./*: len int */len
}

fn (p Pair[T]) size() int {
	return p.one./*: len int */len
}
`,
	"methods of interfaces": `
interface Animal {
	/*: name string // field of Animal */name string
	say(what string) string
mut:
	/*: fn grow(by int) // method of Animal */grow(by int)
}

fn hear(a Animal) string {
	return a./*: fn say(what string) string // method of Animal */say('hi')
}
`,
	"a branch for a list and another type": `
struct Own {}

fn (o Own) any(x bool) bool { return x }

type Both = Own | []int | string

fn show(b Both, it int) bool {
	return match b {
		Own, []int { b./*: fn any(x bool) bool */any(it > 1) }
		string { false }
	}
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
		/*: mut x int */x = 3
	}
}
`,
	"what V does with literals, aliases and variadics": `
type Meters = f64

type Val = int | string

fn show(format &char, ...) int {
	return 0
}

fn (/*: n int */n int_literal) twice() int {
	return n * 2
}

fn fold[T, R](list []T, init R, f fn (acc R, elem T) R) R {
	return init
}

fn main() {
	list := [Meters(1)]
	p := &list[0]
	/*: first f64 */first := unsafe { p[0] }
	/*: same Meters */same := *p
	mut v := Val(1)
	if mut v is int {
		/*: mut v int */v += 2
		/*: mut v Val */v = 'a'
	}
	on := first > 1
	$if /*: on bool */on {
		/*: fn show(format &char, ...) int */show(c'a')
	}
	/*: total int */total := fold(['a'], 0, |/*: acc int */acc, /*: s string */s| acc + s.len)
}
`,
	"operations with numbers": `
type Meters = f64

type Ticks = i64

const second = Ticks(1000)
const small = 5

fn sums(t Ticks, b u8, n u32, i int, f f32, m Meters, c rune, l i64) {
	/*: x1 i64 */x1 := 24 * second
	/*: x2 Ticks */x2 := t + second
	/*: x3 u8 */x3 := b + 1
	/*: x4 int */x4 := b + 300
	/*: x5 u8 */x5 := b * small
	/*: x6 u32 */x6 := n + i
	/*: x7 f32 */x7 := f * i
	/*: x8 f64 */x8 := f * f64(2)
	/*: x9 Meters */x9 := m * 2
	/*: y1 f64 */y1 := m * 2.5
	/*: y2 rune */y2 := c + 1
	/*: y3 i64 */y3 := i + l
	/*: y4 u64 */y4 := l >>> 2
	/*: y5 i64 */y5 := i + t
	/*: y6 int */y6 := b - i
	/*: y7 int */y7 := &i - &i
}
`,
	"smart casts": `
struct Dog {
	age int
}

struct Cat {}

type Pet = Cat | Dog

fn (p Pet) name() string {
	return 'pet'
}

fn show(p Pet) {}

fn main() {
	mut p := Pet(Dog{})
	if mut p is Dog {
		println(/*: mut p Dog */p.age)
		println(/*: mut p Pet */p.name())
		show(/*: mut p Pet */p)
		println(/*: mut p Pet */p as Dog)
		/*: mut p Pet */p = Cat{}
	}
}
`,
	"smart casts of what is assigned": `
struct Dog {
mut:
	toy Toy
}

struct Ball {}

struct Stick {}

type Toy = Ball | Stick

type Pet = Dog | int

fn older(mut d Dog) Pet {
	return d
}

fn main() {
	mut p := Pet(Dog{Ball{}})
	if mut p is Dog && p.toy is Ball {
		println(p./*: mut toy Ball // field of Dog */toy)
		p.toy = Ball{}
		println(p./*: mut toy Ball // field of Dog */toy)
		p = Dog{Stick{}}
		println(/*: mut p Dog */p)
		println(p./*: mut toy Toy // field of Dog */toy)
		p = older(mut p)
		println(/*: mut p Dog */p)
		p = 1
		println(/*: mut p Pet */p)
	}
}
`,
	"smart casts by what a variable tells": `
struct Cat {
	age int
}

type Pet = Cat | int

fn same(a Pet, b Pet, mut m Pet) bool {
	both := a is Cat && b is Cat
	other := m is Cat
	if both {
		println(/*: a Cat */a)
	} else if other {
		println(/*: mut m Pet */m)
	}
	old := both && a.age > 9
	if old {
		println(/*: b Cat */b)
	}
	return both && /*: b Cat */b.age == 1
}

struct Owner {
	pet Pet
}

fn owned(o Owner, p &Owner) {
	cat := o.pet is Cat
	if cat {
		println(o./*: pet Cat // field of Owner */pet)
	}
	other := p.pet is Cat
	if other {
		println(p./*: pet Pet // field of Owner */pet)
	}
}
`,
	"copies, options and branches": `
interface Shape {
	area() int
	add(/*: sides []int */sides ...int)
}

struct Square {
	side int
}

fn (s Square) area() int {
	return s.side
}

fn (s Square) add(sides ...int) {}

struct App {
	/*: jobs [4]int // field of App */jobs [$d('jobs', 4)]int
}

interface Any {}

fn f(s Shape, v Any, o ?int, b bool, n i32) ?int {
	if s is Square {
		c := s
		println(/*: c &Square */c)
	}
	if v is []u8 {
		c := v
		println(/*: c []u8 */c)
	}
	e := JS.Error{}
	println(/*: e JS.Error */e)
	if o != none {
		println(/*: o ?int */o?)
		println(/*: o ?int */o or { 0 })
		println(/*: o int */o)
	}
	x := if b { 0 } else { n }
	println(/*: x int */x)
	y := match b {
		true { 0 }
		false { n }
	}
	println(/*: y int */y)
	assert o != none
	return /*: o ?int */o
}
`,
	"an option among the types of a sum": `
struct Bar {}

type Foo = ?Bar | ?string | Bar

fn main() {
	f := Foo(?Bar{})
	match f {
		?Bar {
			if i := /*: f ?Bar */f {
				println(/*: i Bar */i)
			}
		}
		else {}
	}
}
`,
	"an option that is filled": `
struct Foo {
	n int
}

fn f(foo ?Foo) {
	mut x := foo
	if x == none {
		println(/*: mut x ?Foo */x)
		x = Foo{}
		println(/*: mut x Foo */x)
	}
	println(/*: mut x ?Foo */x)
}
`,
	"a lambda in generic code": `
fn f[T](xs []T) []string {
	return xs.map(|x| /*: x T */x.name)
}
`,
	"values of an enum that differ in @": `
enum Word {
	type  = 1
	@type = 5
	next  = int(Word.@type) + 1
}

fn main() {
	println(Word./*: Word.next = int(Word.@type) + 1 (6) */next)
}
`,
	"fields that a struct has with a flag": `
$if big ? {
	struct Window {
		width int
	}
} $else {
	struct Window {}
}

$if big ? {
	fn show(w Window) {
		x := w.width
		println(/*: x int */x)
	}
}

fn main() {}
`,
	"types that something else tells": `
type Vec = Point[f64]

type Items = []int

enum Color {
	red
}

struct Point[T] {
	x T
}

fn (p Point[T]) - (o Point[T]) Point[T] {
	return Point[T]{p.x - o.x}
}

fn Point.new[T](x T) Point[T] {
	return Point[T]{x}
}

interface Shelf[T] {
	@type string
	get() T
}

fn rows[T](list [][]T) Point[T] {
	return Point[T]{list[0][0]}
}

fn most[T]() T {
	return T(9)
}

fn double[T](x T) T {
	top := most[T]()
	return if /*: top T */top < x { top } else { x }
}

fn change(mut list []int, shelf Shelf[int], a Vec, b Vec, small u64) {
	unsafe {
		mut copy := *list
		println(/*: mut copy []int */copy)
	}
	println(shelf./*: fn get() int // method of Shelf */get())
	println(shelf./*: @type string // field of Shelf */@type)
	diff := a - b
	println(/*: diff Point[f64] */diff)
	numbers := [0, small]
	println(/*: numbers []int */numbers)
	decimals := [1, 2.5, f32(3)]
	println(/*: decimals []f32 */decimals)
	three := Items{/*: pub mut len int // field of array */len: 3}
	made := Point.new[string]('a')
	println(/*: made Point[string] */made)
	all := rows([[1, 2], [3]])
	println(/*: all Point[int] */all)
	println(Color./*: fn from(input T) !Color */from(0)!)
}
`,
	"names and types as they are written": `
enum Status {
	fine  = 200
	moved = 303
}

enum Exit {
	@none = int(Status.moved)
	@type
}

struct Answer[T] {
	data T
	note string
}

struct Buffer {
	at &u8
}

union Bits {
	whole u32
}

interface Reader {
	read(mut /*: mut buf []u8 */buf []u8) int
}

const nothing = unsafe { nil }

fn answer[T](a Answer[T]) Answer[T] {
	return a
}

fn literals(shared_ voidptr, count int) {
	println(Exit./*: Exit.@none = int(Status.moved) (303) */@none)
	println(Exit./*: Exit.@type = 304 */@type)
	println(/*: const nothing voidptr = unsafe { nil } */nothing)
	made := answer(note: 'a', data: [count])
	println(/*: made Answer[[]int] */made)
	mixed := {
		'a': made
		'b': unknown_thing
	}
	println(/*: mixed map[string]Answer[[]int] */mixed)
	same := []typeof(count){}
	println(/*: same []int */same)
	field := &C.buffer(shared_).at
	println(/*: field &u8 */field)
	table := [..][..]int[[1, 2], [3, 4], [5, 6]]
	println(/*: table [3][2]int */table)
	rows := [struct {
		item: count
		name: 'b'
	}]
	println(/*: rows []struct */rows)
	println(rows[0]./*: item int */item)
}

struct C.buffer {
	at &u8
}
`,
	"values of SQL and of statements": `
struct Person {
	age  int
	name string
	tall ?f32
}

fn ask(db voidptr, c chan int) ! {
	total := sql db {
		select sum(age) from Person
	}!
	println(/*: total ?int */total)
	middle := sql db {
		select avg(age) from Person where age > 3
	}!
	println(/*: middle ?f64 */middle)
	top := sql db {
		select max(tall) from Person
	}!
	println(/*: top ?f64 */top)
	first := sql db {
		select min(name) from Person
	}!
	println(/*: first ?string */first)
	which := {
		age == 3
		name == 'b'
	}
	println(/*: which orm.QueryData */which)
	got := select {
		_ := <-c {}
	}
	println(/*: got bool */got)
	unsafe {
		mut at := &u8(db)
		before := at++
		println(/*: before &u8 */before)
	}
}
-- orm/orm.v --
module orm

pub struct QueryData {}
`,
	"fields of generic structs": `
struct Box[T] {
	item T
}

fn open[U](b Box[U]) U {
	return b./*: item U // field of Box */item
}

fn main() {
	b := Box{
		/*: item string // field of Box */item: 'a'
	}
	println(b./*: item string // field of Box */item)
	println(open(/*: item f64 // field of Box */item: 1.5))
	println(open[u8](/*: item u8 // field of Box */item: 1))
}
`,
	"loops over references to aliases": `
type Rows = [][2]int
type RowsRef = &Rows
type Table = map[string]Rows

fn sum(mut rows RowsRef, table &Table) {
	for row in rows {
		println(/*: row [2]int */row)
	}
	for mut row in rows {
		/*: mut row [2]int */row[0]++
	}
	for _, of in table {
		println(/*: of &Rows */of)
	}
}
`,
	"a value of an enum with the name of a method": `
enum Color {
	red
	blue
}

fn (c Color) red() bool {
	return c == .red
}

struct Pen {
	red Color
}

fn main() {
	x := Color.red
	println(/*: x fn (Color) bool */x)
	y := Color.blue
	println(/*: y Color */y)
	z := Pen{}.red
	println(/*: z Color */z)
}
`,
	"names that nothing declares": `
fn main() {
	println(/*: @FILE string */@FILE)
	println($typeof(1)./*: name string */name)
	println('${/*: @FN string */@FN}')
	println(C./*: EINTR int */EINTR)
	println(C./*: SIG_IGN voidptr */SIG_IGN)
	n := C.NULL
	println(/*: n voidptr */n)
	m := same(C.EINTR)
	println(/*: m int */m)
}

fn same[T](x T) T {
	return x
}
`,
	"a module imported for two flags": `
$if big ? {
	$if fast ? {
		import tools
	}
}

fn main() {
	$if big ? && fast ? {
		n := tools.size()
		println(/*: n int */n)
	}
}
-- tools/tools.v --
module tools

pub fn size() int {
	return 1
}
`,
	"an alias of another type with a flag": `
import tls

fn main() {
	c := tls.Conn{}
	$if other ? {
		println(c./*: pub size int // field of Conn */size)
	}
}
-- tls/tls_d_other.v --
module tls

import one

pub type Conn = one.Conn
-- tls/tls_notd_other.v --
module tls

import two

pub type Conn = two.Conn
-- one/one.v --
module one

pub struct Conn {
pub:
	size int
}
-- two/two.v --
module two

pub struct Conn {
pub:
	id int
}
`,
	"references to options, and what is taken for a fixed array": `
struct Item {
	id int
}

type Maybe = ?Item

type Tree = map[string]?Tree

type Any = int | string | []int

fn first(x Any) {
	kept := if x is int || x is string { x } else { Any(1) }
	println(/*: kept Any */kept)
}

fn main() {
	n := ?int(1)
	r := &n
	println(/*: r ?&int */r)
	m := ?Maybe(Item{1})
	println(/*: m Maybe */m)
	t := Tree(map[string]?Tree{})
	println(/*: t Tree */t)
	list := [1, 2, 3].to_fixed_size()
	println(/*: list [3]int */list)
	mut c := Item{2}
	p := unsafe { __addr(c.id) }
	println(/*: p &int */p)
}
`,
	"options in a loop, and a struct without a name": `
import tools

struct Test {
	names ?[]string
}

fn main() {
	t := Test{['a']}
	for name in t.names {
		println(/*: name string */name)
	}
	mut i := 10
	j := i--
	println(/*: j int */j)
	of := tools.Outer{}
	inner := of.inner
	println(/*: inner struct */inner)
}
-- tools/tools.v --
module tools

pub struct Outer {
pub:
	inner struct {
		size int
	}
}
`,
	"code for a flag in another file": `
fn main() {
	$if fast ? {
		mut p := Program.new()
		p.run()
		println(/*: mut p &Program */p./*: size int // field of Program */size)
	}
}
-- main_d_fast.v --
struct Program {
	size int
}

fn Program.new() &Program {
	return &Program{}
}

fn (mut p Program) run() {}
`,
	"calls with written type arguments": `
type Parse[T] = fn (s string) !T

struct Box[T] {
	item T
	rest ?T
}

fn (b Box[T]) get() T {
	return b.item
}

fn (b Box[T]) twice() T {
	x := b.get[T]()
	return /*: x T */x
}

fn run[T](s string, parse Parse[T]) !T {
	x := parse[T](s)!
	return /*: x T */x
}

fn main() {
	b := Box[?int]{}
	println(b./*: rest ?int // field of Box */rest)
}
`,
	"references to references, and the parts of a text": `
fn main() {
	n := 1
	p := &n
	pp := &p
	m := **pp
	println(/*: m int */m)
	$for part in 'a,b'.split(',') {
		println(/*: part string */part)
	}
}
`,
	"unions without a name": `
fn main() {
	u := union {
		a: 1
	}
	println(/*: u union */u)
}
`,
	"code for other platforms": `
$if macos && arm64 {
	struct Rect {
		size int
	}

	fn area(r Rect) int {
		return r.size
	}

	fn side() int {
		r := Rect{}
		return /*: fn area(r Rect) int */area(/*: r Rect */r) + r./*: size int // field of Rect */size
	}
}

fn main() {
	$if windows {
		x := 1
		println(/*: x int */x)
	}
}
`,
	"columns of sql": `
struct Person {
	name string @[sql: 'title']
	age  int
}

fn find(db int, age int) ! {
	rows := sql db {
		select from Person where /*: age int // field of Person */age > /*: age int */age && /*: name string // field of Person */title == '' order by /*: age int // field of Person */age
	}!
	println(rows)
}
`,
	"constants of types": `
struct User {}

const User.max_age = 150

fn main() {
	println(User./*: const User.max_age int = 150 */max_age)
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
				} else if got := strings.TrimPrefix(h.Code, "module builtin\n\n"); got != want {
					t.Errorf("got %q, want %q", got, want)
				}
			}
		})
	}
}

func TestHoverDeep(t *testing.T) {
	var b strings.Builder
	b.WriteString("interface I0 {\n\tsize() int\n}\n")
	for i := range 60 {
		fmt.Fprintf(&b, "interface I%d {\n\tI%d\n}\n", i+1, i)
	}
	b.WriteString("fn f(x I60) {\n\tx.size()\n}\n")
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+b.String()), "main.v")
	h := ide.Hover(cache.New(vtest.Config()), path, strings.LastIndex(b.String(), "size"))
	if h == nil || !strings.Contains(h.Code, "size() int") {
		t.Errorf("got %+v", h)
	}
}

// TestHoverDocsInside looks at what begins in the line of what it is in, or of the end of
// something else, which the comment above is about.
func TestHoverDocsInside(t *testing.T) {
	src := "module main\n\n// it is f\nfn f() { struct Inner {\n\t\ta int\n\t}\n}\n\n// it is P\npub struct P { size int }\n\nfn g() {\n\t// about g\n} struct Q {\n\tb int\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config())
	for name, want := range map[string]string{"f()": "it is f", "Inner": "", "P {": "it is P", "size": "", "Q {": ""} {
		h := ide.Hover(s, path, strings.Index(src, name))
		if h == nil {
			t.Errorf("no hover of %s", name)
		} else if h.Doc != want {
			t.Errorf("%s: got %q, want %q", name, h.Doc, want)
		}
	}
}

func TestHoverDocs(t *testing.T) {
	for name, tt := range map[string]struct{ above, after, want string }{
		"lines":                  {"// it is x\n// and more", "", "it is x\nand more"},
		"after an empty line":    {"// about another\n\n// it is x", "", "it is x"},
		"above attributes":       {"// it is x\n@[deprecated]\n@[export: 'x']", "", "it is x"},
		"beside":                 {"", " // it is x", "it is x"},
		"a block":                {"/* it is x */", "", "it is x"},
		"a block with stars":     {"/**\n * it is x:\n *   - one\n *\n * two\n */", "", "it is x:\n  - one\n\ntwo"},
		"a block without stars":  {"/*\n\tit is x:\n\t* one\n\t\ttwo\n*/", "", "it is x:\none\n\ttwo"},
		"a heading above":        {"/*\nTools\n*/\n// it is x", "", "it is x"},
		"lines above a block":    {"// it is x\n/*\nand more\n*/", "", "it is x\nand more"},
		"only a heading":         {"/*********\n* Tools\n*********/", "", ""},
		"code that has no end":   {"// it is x\n// ```v\n// x()", "", "it is x\n```v\nx()\n```"},
		"code that has its end":  {"// ```v\n// x()\n// ```\n// it is x", "", "```v\nx()\n```\nit is x"},
		"an example":             {"// it is x\n// Example: assert x(2 * 3) == a_b_c\n// and more", "", "it is x\nExample:\n```v\nassert x(2 * 3) == a_b_c\n```\nand more"},
		"an example in code":     {"// Example: `x()`", "", "Example: `x()`"},
		"a line of code":         {"// ```x()``` is x", "", "```x()``` is x"},
		"the comment of another": {"const y = 1 // it is y", "", ""},
	} {
		t.Run(name, func(t *testing.T) {
			src := "module main\n\n" + tt.above + "\nfn x() {}" + tt.after + "\n"
			path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
			h := ide.Hover(cache.New(vtest.Config()), path, strings.Index(src, "fn x")+3)
			if h == nil {
				t.Fatal("no hover")
			}
			if h.Doc != tt.want {
				t.Errorf("got %q, want %q", h.Doc, tt.want)
			}
		})
	}
}
