package ide_test

import (
	"path/filepath"
	"regexp"
	"slices"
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

fn (b Box[/*>o*/T]) own[/*o*/T](x /*>o*/T) {}

fn first[/*f*/T /*>n*/Named, /*u*/U](list []/*>f*/T, other /*>u*/U) !/*>f*/T {
	x := /*>f*/T(list[0])
	return x
}
`,
	"named arguments for an element": `
struct Item {
	/*n*/name string
}

fn main() {
	mut a := []Item{}
	a.insert(0, /*>n*/name: 'b')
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
	"columns in sql": `
import time

enum Height {
	small
	/*l*/tall
}

struct /*b*/Base {
	/*w*/author string
}

struct /*p*/Person {
	Base
	/*i*/id     int    @[primary; sql: 'other']
	/*n*/name   string @[sql: 'title']
	/*a*/age    int
	/*h*/height Height
	/*y*/city   int
}

struct /*q*/City {
	/*c*/id  int
	/*d*/name string
}

fn plain(db int, /*x*/name string, /*z*/age int) ! {
	rows := sql db {
		select from /*>p*/Person where /*>n*/name == /*>x*/name && (/*>a*/age > /*>a*/age + /*>z*/age || /*>h*/height == ./*>l*/tall) order by /*>a*/age desc limit /*>z*/age
		select /*>i*/id, /*>n*/name from Person where /*>i*/other == 1 and /*>n*/title like 'a%'
		select sum(/*>a*/age) from Person where /*>a*/age in [1, /*>z*/age] && /*>w*/author == 'b' && /*>b*/Base./*>w*/author != 'c'
		select from Person where /*>none*/nothing == 1
	}!
	println(rows)
}

fn joined(db int) ! {
	rows := sql db {
		select from Person left join /*>q*/City on /*>p*/Person./*>y*/city == /*>q*/City./*>c*/id where /*>q*/City./*>d*/name == 'x' && /*>i*/id == 1
	}!
	println(rows)
}

fn set(db int, /*v*/age int, /*r*/rows []Person, /*o*/one Person) ! {
	sql db {
		update Person set /*>a*/age = /*>a*/age * 2 + /*>v*/age, /*>n*/name = /*>o*/one./*>n*/name where /*>i*/id == /*>o*/one./*>i*/id
		update Person set /*>a*/age = /*>v*/age where /*>i*/id == 1
		update Person set /*>n*/name = /*>r*/rows./*>n*/name where /*>i*/id == /*>r*/rows./*>i*/id
		delete from Person where /*>w*/author == 'a'
		insert /*>o*/one into Person
	}!
}

fn dynamic(db int, /*t*/name ?string, some bool) ! {
	/*f*/filter := {
		if /*k*/title := /*>t*/name {
			/*>n*/name == /*>k*/title
		},
		if some {
			/*>h*/height == ./*>l*/tall
		},
		/*>a*/age > 3
	}
	/*e*/changes := {
		if some {
			/*>a*/age = 3
		}
	}
	rows := sql db {
		dynamic select from Person where /*>f*/filter order by /*>i*/id
	}!
	println(rows)
	old := sql db {
		dynamic select from Person where if some {
			/*>a*/age > 3
		}, /*>n*/name == 'a' order by /*>i*/id
	}!
	println(old)
	sql db {
		dynamic update Person set /*>e*/changes where /*>i*/id == 1
		dynamic update Person set {
			if some {
				/*>h*/height == ./*>l*/tall
			}
		} where /*>i*/id == 1
	}!
}

fn by[T](db int, /*m*/value string) ! {
	$for /*g*/field in T.fields {
		rows := sql db {
			select from Person where /*>g*/field.name == /*>m*/value
		}!
		println(rows)
	}
}
`,
	"sql": `
struct /*u*/User {
	/*n*/name string
}

struct Pet {
	/*o*/owner string
}

fn find(db int) ! {
	users := sql db {
		create table /*>u*/User
		select from /*>u*/User where /*>n*/name in (select owner from Pet)
	}!
	println(users[0]./*>n*/name)
	first := sql db {
		select from Pet
	} or { [] }
	println(first[0]./*>o*/owner)
	/*c*/count := sql db {
		select count from Pet where /*>o*/owner == 'a'
	}!
	println(/*>c*/count + 1)
}
`,
	"assembly": `
fn main() {
	/*a*/a := 1
	mut /*b*/b := 0
	/*rax*/rax := 2
	asm amd64 {
		mov rax, /*>a*/a
		mov other, rax
		; =r (/*>b*/b)
		; r (/*>a*/a)
		  r (/*>rax*/rax) as other
		; rax
	}
}
`,
	"parameters without a body": `
interface Shape {
	scale(/*f*//*>f*/factor int) int
}

fn C.write(/*fd*//*>fd*/fd int) int

type Handler = fn (/*k*//*>k*/kind int) int
`,
	"structs without a name": `
struct App {
	/*m*/mouse struct {
		/*x*//*>x*/x int
		/*in*/inner union {
			/*y*/y int
		}
	}
}

fn at(p struct { /*l*/left int }) int {
	return p./*>l*/left
}

fn main() {
	app := App{
		/*>m*/mouse: struct {
			/*>x*/x: 1
		}
	}
	println(app./*>m*/mouse./*>x*/x)
	println(app.mouse./*>in*/inner./*>y*/y)
}
`,
	"fields that embed": `
struct Base {
	/*n*/n int
}

struct Middle {
	/*b*/Base
}

struct Top[T] {
	/*m*/Middle
	list []T
}

fn main() {
	mut t := &Top[int]{
		/*>m*/Middle: Middle{}
	}
	println(t./*>m*/Middle./*>b*/Base./*>n*/n)
	t./*>b*/Base = Base{}
}
`,
	"values of the enum that is around": `
enum Color {
	/*r*/red
	/*b*/blue
}

type Name = Color
type Paint = Color | int

fn pick(n int, c Color, all map[string]Name) ?Color {
	println((if n == 1 { ./*>r*/red } else { ./*>b*/blue }) == c)
	println((match n { 1 { ./*>r*/red } else { ./*>b*/blue } }) != c)
	mut paints := map[int]Paint{}
	paints[n] = match n {
		1 { Color./*>r*/red }
		else { ./*>b*/blue }
	}
	for _, x in &all {
		println(x == ./*>r*/red)
	}
	return match text(n) {
		'a' { ./*>r*/red }
		else { ./*>b*/blue }
	} or { return none }
}

fn text(n int) ?string {
	return none
}
`,
	"parameters called like a word of types": `
fn C.kill(/*c*//*>c*/thread u32, sig int) int

fn wait(/*t*//*>t*/thread int) {}
`,
	"declared with a flag that nobody gives": `
$if trace ? {
	fn size() int { return 1 }
	struct Box { x int }
	fn (b Box) get() int { return b.x }
} $else {
	fn /*f*/size() int { return 2 }
	struct /*s*/Box { /*x*/x int }
	fn (b Box) /*g*/get() int { return b.x }
}

fn main() {
	b := /*>s*/Box{ /*>x*/x: /*>f*/size() }
	println(b./*>g*/get())
}
`,
	"methods for some arguments of a type": `
struct List[T] {
	items []T
}

fn (l List[T]) /*any*/first() string { return 'any' }

fn (l List[int]) /*int*/first() string { return 'int' }

fn (l List[[]T]) /*lists*/first() string { return 'lists' }

fn main() {
	println(List[int]{}./*>int*/first())
	println(List[string]{}./*>any*/first())
	println(List[[]int]{}./*>lists*/first())
}
`,
	"a field that only one type of a sum has": `
struct Dog {
	/*n*/name string
	/*a*/age int
}

struct Fish {
	/*b*/age int
}

type Pet = Dog | Fish

fn show(p Pet) {
	println(p./*>n*/name)
	println(p./*>a*/age)
}
`,
	"methods of a literal": `
fn (n int) /*i*/twice() int { return n * 2 }

fn (n int_literal) /*l*/twice() int { return n * 2 }

fn main() {
	n := 1
	println(n./*>i*/twice() + (1)./*>l*/twice())
}
`,
	"a method without its receiver": `
struct Box {
	n int
}

fn (b Box) /*g*/get() int { return b.n }

fn main() {
	f := Box./*>g*/get
	println(f(Box{}))
}
`,
	"values written with and without @": `
enum Kind {
	/*a*/type
	/*b*/@type
}

fn main() {
	mut k := Kind./*>a*/type
	k = ./*>b*/@type
	println(k == Kind./*>b*/@type || k == ./*>a*/type)
}
`,
	"a type and a function of C with the same name": `
struct C./*t*/stat {
	/*s*/st_size u64
}

fn C./*f*/stat(path &char, buf &C./*>t*/stat) int

fn (s &C.stat) /*m*/size() u64 {
	return s./*>s*/st_size
}

fn main() {
	mut st := C./*>t*/stat{}
	C./*>f*/stat(c'a', &st)
	println(st./*>s*/st_size + st./*>m*/size())
}
`,
	"names such as u1": `
const /*u*/u1 = 'a'

fn main() {
	println(/*>u*/u1)
}
`,
	"a closure with the type parameters around it": `
struct Point {}

fn each[/*t*/T](x T) {
	f := fn [x] [/*>t*/T](y /*>t*/T) /*>t*/T { return x }
	g := fn [/*u*/U](y /*>u*/U) {}
	println(f(x))
	g(x)
}
`,
	"a value given when it is built": `
struct Box {
	/*n*/n int
}

fn main() {
	box := $d('box', Box{})
	println(box./*>n*/n)
}
`,
	"what a cast interface refers to": `
interface Item {}

struct Box {
	/*n*/n int
}

fn show(item Item) {
	if item is Box {
		copy := *item
		println(copy./*>n*/n)
	}
}
`,
	"the length of an array": `
enum Color {
	/*r*/red
}

struct Pair {
	a int
}

const /*n*/n = 2

type /*l*/List = [/*>n*/n]int

fn main() {
	println([int(Color./*>r*/red)]int{})
	println([sizeof(Pair)]u8{})
	println([/*>n*/n * 2]u8{})
}
`,
	"parameters of lambdas that compare": `
struct Point {
	/*x*/x int
}

fn main() {
	mut points := []Point{}
	points.sort_with_compare(|a, b| a./*>x*/x - b./*>x*/x)
}
`,
	"a branch for several types": `
struct Dog {
	/*n*/name string
}

struct Cat {
	name string
}

struct Fish {
	age int
}

type Pet = Cat | Dog | Fish

interface Item {
	/*id*/id int
}

struct A { id int }
struct B { id int }

fn show(p Pet, i Item) {
	match p {
		Dog, Cat { println(p./*>n*/name) }
		Fish {}
	}
	if i is A || i is B {
		println(i./*>id*/id)
	}
}
`,
	"what a type parameter is": `
interface Named {
	/*n*/name string
	/*g*/greet() string
}

struct Dog {
	/*d*/name string
	/*a*/age int
}

fn show[K, T Named](k K, x T, list []T) {
	println(x./*>n*/name + x./*>g*/greet())
	println(k.name)
	$if T is Dog {
		println(x./*>a*/age)
		println(list[0]./*>d*/name)
	}
}
`,
	"what the type parameter of a receiver is": `
interface Named {
	/*n*/name string
}

struct Box[T Named] {
	item T
}

fn (b Box[T]) show() string {
	return b.item./*>n*/name
}

fn (b Box[V]) other(more V) string {
	first := more
	return first./*>n*/name + b.item./*>n*/name
}

fn of[T Named](b Box[T]) string {
	return b.item./*>n*/name
}
`,
	"elements of what is not known": `
fn show[T](x T) {
	println(x.items./*it*/filter(/*>it*/it != 0))
	println(x.items./*n*/map(/*>n*/it.name).len)
	mut list := x.items.clone()
	list./*ab*/sort(/*>ab*/a.n < /*>ab*/b.n)
}
`,
	"a branch for a list and another type": `
struct Own {}

fn (o Own) /*o*/any(x bool) bool { return x }

type Both = Own | []int | string

fn show(b Both, it int) bool {
	return match b {
		Own, []int { b./*>o*/any(it > 1) }
		string { false }
	}
}
`,
	"a branch for several lists": `
struct Base {
	/*n*/name string
}

struct Dog {
	Base
}

struct Cat {
	Base
}

type Pets = []Cat | []Dog

fn show(p Pets) {
	match p {
		[]Dog, []Cat { println(p[0]./*>n*/name) }
	}
}
`,
	"a branch where one type has the method": `
struct Dog {}

struct Cat {}

type Pet = Cat | Dog

fn (c Cat) say() string { return 'cat' }

fn (p Pet) /*s*/say() string { return 'pet' }

fn show(p Pet) {
	match p {
		Dog, Cat { println(p./*>s*/say()) }
	}
}
`,
	"what an if leaves behind": `
struct Dog {
	/*a*/age int
}

struct Cat {
	/*b*/age string
	/*n*/name string
}

struct Fish {}

type Pet = Cat | Dog | Fish

fn show(pet Pet, mut other Pet) {
	if pet is Dog {
		println('dog')
	} else if pet is Cat {
		return
	} else {
		assert false
	}
	println(pet./*>a*/age)
	if other is Dog {
		other = Cat{}
	} else {
		return
	}
	println(other./*>n*/name)
}
`,
	"values of several branches": `
struct Dog {
	/*n*/name string
}

type Pet = Dog

struct Failure {
	/*r*/reason string
}

fn (f Failure) msg() string { return f.reason }

fn (f Failure) code() int { return 1 }

fn both() (int, !Dog) { return 1, Dog{} }

fn find() ?Dog { return Dog{} }

fn show(n int, dog Dog, pet Pet) {
	_, a := match n {
		1 { both() }
		else { 2, error('') }
	}
	if x := a {
		println(x./*>n*/name)
	}
	b := if n == 1 { dog } else { pet }
	println(b./*>n*/name)
	c := if n == 1 { find() or { panic('') } } else { find() or { panic('') } }
	println(c./*>n*/name)
}
`,
	"elements of a fixed array": `
struct Cell {
	/*v*/value int
}

type Cells = [2]Cell

fn main() {
	cells := &Cells{}
	println(cells[0]./*>v*/value)
	list := [Cell{1}, Cell{2}]!
	println(list.map(it).reverse()[0]./*>v*/value)
}
`,
	"a method with type arguments of a type of C": `
struct C.counter {
	value int
}

type Counter = C.counter

fn (c Counter) /*o*/only[T](x T) int { return c.value }

fn main() {
	c := Counter{}
	println(c./*>o*/only[int](1))
}
`,
	"a constant for a flag": `
$if some_flag ? {
	struct Box {
		/*n*/n int
	}

	const box = Box{}

	fn size() int { return box./*>n*/n }
}
`,
	"literals of structs without a name": `
fn main() {
	a := struct {
		/*n*//*>n*/n: 1
	}
	println(a./*>n*/n)
	b := union {/*m*/n: 2}
	println(unsafe { b./*>m*/n })
}
`,
	"values that depend on a flag": `
struct Box {
	/*n*/n int
}

const box = $if some_flag ? { 1 } $else { Box{} }

fn main() {
	println(box./*>n*/n)
}
`,
	"fields of a known type": `
struct Box {
	/*n*/n int
}

struct Pair {
	box Box
}

fn main() {
	pair := Pair{}
	$for field in Pair.fields {
		$if field.typ is Box {
			println(pair.$(field.name)./*>n*/n)
		}
	}
}
`,
	"zero values": `
struct Box {
	/*n*/n int
}

fn main() {
	println($zero(Box)./*>n*/n)
	println($new(Box)./*>n*/n)
}
`,
	"what a parameter refers to": `
struct Box {
	/*n*/n int
}

fn set(mut list []Box) {
	mut copy := unsafe { *list }
	println(copy[0]./*>n*/n)
}
`,
	"a type that names a parameter": `
struct Box {
	/*n*/n int
}

fn main() {
	x := 1
	f := fn (x Box) typeof(x) { return x }
	println(f(Box{})./*>n*/n + x)
}
`,
	"a type with one that names a parameter": `
struct Box {
	/*n*/n int
}

fn main() {
	f := fn (x Box) []typeof(x) { return [x] }
	println(f(Box{})[0]./*>n*/n)
}
`,
	"a variant of a type": `
fn name[T](x T) string {
	$for /*v*/variant in T.variants {
		if x is /*>v*/variant {
			return 'one'
		}
	}
	return ''
}
`,
	"a constant with the name of the module": `
struct Record {
	/*f*/answer string
	/*o*/other  string
}

const /*m*/main = Record{}
const /*c*/answer = 42

fn f() string {
	println(main./*>c*/answer)
	return main./*>o*/other
}
`,
	"a method of an alias": `
struct App {}

type Alias = App

fn (a App) /*m*/one(x int) int {
	return x
}

fn main() {
	f := Alias./*>m*/one
	println(f(App{}, 1))
}
`,
	"a type argument that looks like a value": `
struct /*u*/User {}

fn decode[T](s string) T {
	return T{}
}

fn main() {
	println(decode[map[string]/*>u*/User{}]('').len)
}
`,
	"a type parameter that is an option": `
struct Time {
	/*n*/n int
}

fn f[T](x T) {
	$if T is ?Time {
		if y := x {
			println(y./*>n*/n)
		}
	}
}
`,
	"an enum inside of itself": `
enum Offset {
	/*b*/base = 100
	same = ./*>b*/base
	plus = ./*>b*/base + 2
}

fn main() {
	$for item in Offset.values {
		println(item.value == ./*>b*/base)
	}
}
`,
	"a const called byte": `
const /*b*/byte = f64(8)

fn half() f64 {
	println(sizeof(/*>b*/byte))
	return /*>b*/byte / 2
}
`,
	"the elements of several lists": `
struct Shape {
	/*n*/name string
}

struct Circle {
	Shape
}

struct Square {
	Shape
}

type Shapes = []Circle | []Square

fn show(list Shapes) {
	match list {
		[]Circle, []Square {
			for x in list {
				println(x./*>n*/name)
			}
		}
	}
}
`,
	"a value after what a struct embeds": `
struct Button {
	width int
}

enum Color {
	/*r*/red
}

struct Colored {
	Button
	color Color
}

fn main() {
	println(Colored{Button{1}, ./*>r*/red})
}
`,
	"options that are an alias": `
struct Desc {
	/*w*/width int
}

type Options = Desc

fn run(desc &Options) {}

fn main() {
	run(/*>w*/width: 1)
}
`,
	"a name of another language": `
struct C.Window {}

fn f(w JS./*>none*/Window) {}
`,
	"the error of the last guard": `
fn may(n int) !int {
	return n
}

fn main() {
	may(1) or /*or*/{
		if x := may(2) {
			println(x)
		} else if /*>or*/err.msg() == '' {
			println(/*>or*/err)
		} else {
			println(/*>or*/err)
		}
		if y := may(3) {
			println(y)
		} else if z := may(4) {
			println(z)
		} else /*else*/{
			println(/*>else*/err)
		}
	}
}
`,
	"names in the conditions of sql": `
enum Height {
	/*s*/small
}

struct /*u*/User {
	/*n*/name   string
	/*h*/height Height
}

fn find(db int) ! {
	users := sql db {
		select from User where /*>h*/height == Height./*>s*/small && /*>u*/User./*>n*/name == 'a'
	}!
	println(users[0].name)
	some := sql db {
		select /*>n*/name, /*>h*/height from User
	}!
	println(some[0]./*>h*/height)
}
`,
	"typeof as a type": `
fn main() {
	/*x*/x := 1
	list := []typeof(/*>x*/x){}
	println(list)
}
`,
	"va_arg": `
struct Box {
	/*n*/n int
}

fn C.va_arg(voidptr, voidptr) voidptr

fn show(list voidptr) {
	b := C.va_arg(&Box, list)
	println(b./*>n*/n)
}
`,
	"for a platform that is not this one": `
$if haiku {
	const /*c*//*>c*/size = 1

	struct /*s*//*>s*/Box {
		/*f*//*>f*/x int
	}

	fn (b Box) /*g*//*>g*/get() int { return b.x }

	fn /*o*//*>o*/open() {}
}
`,
	"declared once for each platform": `
$if some_flag ? {
	fn /*one*//*>one*/size() int { return 1 }
	struct /*s*//*>s*/Box { /*x*//*>x*/x int }
	fn (b Box) /*m*//*>m*/get() int { return b.x }
} $else {
	fn /*two*//*>two*/size() int { return 2 }
	struct /*r*//*>r*/Box { /*y*//*>y*/y int }
	fn (b Box) /*g*//*>g*/get() int { return b.y }
}
`,
}

func TestDefinitionInBuiltin(t *testing.T) {
	src := "fn f(a string, b []string, c map[string]int) ?string {\n\tstring_ := map[string]bool{}\n}\n" +
		"fn g(m voidptr) {\n\tunsafe {\n\t\tx := &map(m)\n\t\t_ = (&map(x)).clone()\n\t}\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config())
	for _, name := range []string{"string", "map"} {
		for _, m := range regexp.MustCompile(`\b`+name+`\b`).FindAllStringIndex(src, -1) {
			l := ide.Definition(s, path, m[0])
			if len(l) != 1 || filepath.Base(l[0].File.Path) != name+".v" || l[0].Span.Text(l[0].File.Text()) != name {
				t.Errorf("the %s at %d leads to %v", name, m[0], l)
			}
		}
	}
	if l := ide.Definition(s, path, strings.Index(src, "int")); l != nil {
		t.Errorf("int leads to %v", l)
	}
	if l := ide.Definition(s, path, strings.Index(src, "clone")); len(l) != 1 || !strings.HasPrefix(filepath.Base(l[0].File.Path), "map") {
		t.Errorf("clone leads to %v", l)
	}
}

// TestDefinitionElsewhere asks about the name after /*>*/, which has to lead to a line of
// another file.
func TestDefinitionElsewhere(t *testing.T) {
	for _, tt := range []struct{ name, archive, file, line string }{
		{"a field of string", "-- main.v --\nfn f(p &u8) string {\n\treturn unsafe { string{str: p, /*>*/len: 1} }\n}\n", "string.v", "len int"},
		{"a file inside the program", "-- main.v --\nfn main() {\n\tf := $embed_file('main.v')\n\tprintln(f./*>*/len)\n}\n", "embed_file.v", "len  int"},
		{"a type of C that an imported module imports", "-- a/a.v --\nmodule a\n\nimport b\n\npub fn f() { b.f() }\n-- b/b.v --\nmodule b\n\npub struct C.thing {}\n\npub fn f() {}\n-- main.v --\nimport a\n\nfn f(x &C./*>*/thing) { a.f() }\n", "b.v", "pub struct C.thing {}"},
		{"a type of JavaScript with the name of one of C", "-- a/a.v --\nmodule a\n\npub struct C.thing {}\n\npub fn f() {}\n-- b/b.v --\nmodule b\n\npub interface JS.thing {}\n\npub fn f() {}\n-- main.v --\nimport a\nimport b\n\nfn f(x JS./*>*/thing) {\n\ta.f()\n\tb.f()\n}\n", "b.v", "pub interface JS.thing {}"},
		{"a field with an @ next to one of C", "-- main.v --\nstruct C.Record {\n\ttype u32\n}\n\nstruct Escaped {\n\t@type int\n}\n\nstruct Plain {\n\ttype string\n}\n\nstruct Exact {\n\tEscaped\n\tC.Record\n}\n\nstruct Mixed {\n\tPlain\n\tC.Record\n}\n\nfn f(x Exact) int {\n\treturn x./*>*/@type\n}\n", "main.v", "@type int"},
		{"a field of C next to one of V without an @", "-- main.v --\nstruct C.Record {\n\ttype u32\n}\n\nstruct Escaped {\n\t@type int\n}\n\nstruct Plain {\n\ttype string\n}\n\nstruct Exact {\n\tEscaped\n\tC.Record\n}\n\nstruct Mixed {\n\tPlain\n\tC.Record\n}\n\nfn f(x Mixed) u32 {\n\treturn x./*>*/@type\n}\n", "main.v", "type u32"},
		{"a value for a field with an @ next to one of C", "-- main.v --\nstruct C.Record {\n\ttype u32\n}\n\nstruct Escaped {\n\t@type int\n}\n\nstruct Plain {\n\ttype string\n}\n\nstruct Exact {\n\tEscaped\n\tC.Record\n}\n\nstruct Mixed {\n\tPlain\n\tC.Record\n}\n\nfn f() Exact {\n\treturn Exact{ /*>*/@type: 1 }\n}\n", "main.v", "@type int"},
		{"a flag that an option sets", "-- a_d_ownership.v --\nmodule a\n\nfn made() int { return 1 }\n-- a_test.v --\n// vtest vflags: -ownership\nmodule a\n\nfn test_made() {\n\tassert /*>*/made() == 1\n}\n", "a_d_ownership.v", "fn made() int { return 1 }"},
		{"a function of C that an imported module imports", "-- a/a.v --\nmodule a\n\nimport b\n\npub fn f() { b.f() }\n-- b/b.v --\nmodule b\n\nfn C.thing() int\n\npub fn f() {}\n-- main.v --\nimport a\n\nfn f() int {\n\ta.f()\n\treturn C./*>*/thing()\n}\n", "b.v", "fn C.thing() int"},
		{"replaced for C in its own file", "-- b.c.v --\nfn size() int { return 2 }\n-- b.v --\nfn size() int { return 1 }\n\nfn main() {\n\tprintln(/*>*/size())\n}\n", "b.c.v", "fn size() int { return 2 }"},
		{"replaced for C", "-- a.v --\nfn size() int { return 1 }\n-- b.c.v --\nfn size() int { return 2 }\n-- main.v --\nfn main() {\n\tprintln(/*>*/size())\n}\n", "b.c.v", "fn size() int { return 2 }"},
		{"a part of a text", "-- main.v --\nfn main() {\n\t$for part in 'a/b'.split('/') {\n\t\tprintln(part./*>*/len)\n\t}\n}\n", "string.v", "len int"},
		{"whether a channel is open", "-- main.v --\nfn f(c chan int) string {\n\topen := select {\n\t\t_ := <-c {}\n\t}\n\treturn open./*>*/str()\n}\n", "string.v", "pub fn (b bool) str() string {"},
		{"the parameter of a lambda", "-- main.v --\nfn f[T](x T, g fn (x T) string) string {\n\treturn g(x)\n}\n\nfn main() {\n\tprintln(f(1, |x| x./*>*/str()))\n}\n", "string.v", "pub fn (n int) str() string {"},
		{"a method for pointers", "-- left/left.v --\nmodule left\n\npub struct C.Box {}\n\npub fn make() C.Box { return C.Box{} }\n\npub fn (b C.Box) hex() string { return 'value' }\n-- right/right.v --\nmodule right\n\npub struct C.Box {}\n\npub fn (b &C.Box) hex() string { return 'pointer' }\n-- main.v --\nimport left\nimport right\n\nfn main() {\n\tb := left.make()\n\tp := &b\n\tprintln(p./*>*/hex())\n}\n", "right.v", "pub fn (b &C.Box) hex() string { return 'pointer' }"},
		{"the length of a list", "-- main.v --\nfn f() []int {\n\treturn []int{/*>*/len: 3}\n}\n", "array.v", "len  int // length of the array in elements."},
		{"the text of what is not known", "-- main.v --\nfn f[T](x T) int {\n\treturn x.str()./*>*/len\n}\n", "string.v", "len int"},
		{"a text and something not known", "-- main.v --\nfn f[T](x T) int {\n\treturn ('a' + x.name)./*>*/len\n}\n", "string.v", "len int"},
		{"a method of byteptr", "-- main.v --\nfn f(p &u8) string {\n\treturn unsafe { p./*>*/vstring() }\n}\n", "string.v", "pub fn (p byteptr) vstring() string {"},
		{"a method of &u8", "-- main.v --\nfn f(p byteptr) string {\n\treturn unsafe { p./*>*/vstring_literal() }\n}\n", "string.v", "pub fn (p &u8) vstring_literal() string {"},
		{"declared in two files", "-- a.v --\nfn size() int { return 1 }\n-- b.v --\nfn size() int { return 2 }\n\nfn f() int { return /*>*/size() }\n", "b.v", "fn size() int { return 2 }"},
		{"a function for JavaScript", "-- a.c.v --\nfn size() int { return 1 }\n-- a.js.v --\nfn size() int { return 2 }\n-- main.js.v --\nfn main() {\n\tprintln(/*>*/size())\n}\n", "a.js.v", "fn size() int { return 2 }"},
		{"a type for another system", "-- lib/lib.v --\nmodule lib\n-- lib/lib_qnx.c.v --\nmodule lib\n\npub enum Code { a }\n-- main.v --\nimport lib\n\nfn f() {\n\t$if qnx {\n\t\tprintln(lib.Code./*>*/a)\n\t}\n}\n", "lib_qnx.c.v", "pub enum Code { a }"},
		{"a function for programs without a system", "-- a_d_freestanding.v --\nfn size() int { return 1 }\n-- main.v --\nfn f() int {\n\t$if freestanding {\n\t\treturn /*>*/size()\n\t}\n\treturn 2\n}\n", "a_d_freestanding.v", "fn size() int { return 1 }"},
		{"a module called like a function of os", "-- exists/exists.v --\nmodule exists\n\npub fn here() {}\n-- main.vsh --\nimport exists\n\nexists./*>*/here()\n", "exists.v", "pub fn here() {}"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			dir := vtest.Write(t, tt.archive)
			s := cache.New(vtest.Config())
			for _, f := range vtest.Split(tt.archive) {
				before, _, ok := strings.Cut(f.Text, "/*>*/")
				if !ok {
					continue
				}
				l := ide.Definition(s, filepath.Join(dir, f.Name), len(before)+len("/*>*/"))
				if len(l) != 1 {
					t.Fatalf("got %v", l)
				}
				src := l[0].File.Text()
				line, _, _ := strings.Cut(src[strings.LastIndexByte(src[:l[0].Span.Pos()], '\n')+1:], "\n")
				if got := strings.TrimSpace(line); filepath.Base(l[0].File.Path) != tt.file || got != tt.line {
					t.Errorf("leads to %s: %s", l[0].File.Path, got)
				}
			}
		})
	}
}

// TestDefinitionForJavaScript looks into the builtin that V has for it.
func TestDefinitionForJavaScript(t *testing.T) {
	src := "fn f(n JS.Number) {}\n"
	dir := vtest.Write(t, "-- v/vlib/builtin/js/js.js.v --\nmodule builtin\n\npub interface JS.Number {}\n-- main.js.v --\n"+src)
	cfg := vtest.Config()
	cfg.VRoot = filepath.Join(dir, "v")
	s, path, at := cache.New(cfg), filepath.Join(dir, "main.js.v"), strings.Index(src, "Number")
	if l := ide.Definition(s, path, at); len(l) != 1 || filepath.Base(l[0].File.Path) != "js.js.v" {
		t.Errorf("leads to %v", l)
	}
	if l := ide.References(t.Context(), s, []string{dir}, path, at); len(l) != 2 {
		t.Errorf("%d places, not 2: %v", len(l), l)
	}
}

// TestTypeDefinition asks where the types without a name are declared.
func TestTypeDefinition(t *testing.T) {
	src := "struct A {\n\tsize struct { x int }\n\tdata union { b int }\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config())
	for name, want := range map[string]string{"size": "struct", "data": "union"} {
		if l := ide.TypeDefinition(s, path, strings.Index(src, name)); len(l) != 1 || l[0].Span.Text(src) != want {
			t.Errorf("the type of %s is at %v, not at `%s`", name, l, want)
		}
	}
}

// TestDefinitions asks about a name that several types have in a branch for all of them.
func TestDefinitions(t *testing.T) {
	src := "struct A { name string }\nstruct B { name string }\nstruct C { n int }\ntype Any = A | B | C\n\nfn f(x Any) {\n\tmatch x {\n\t\tA, B { println(x.name) }\n\t\tC {}\n\t}\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config())
	at := strings.Index(src, "x.name") + len("x.")
	var got []int
	for _, l := range ide.Definition(s, path, at) {
		got = append(got, l.Span.Pos())
	}
	if want := []int{strings.Index(src, "name"), strings.Index(src, "B {") + len("B { ")}; !slices.Equal(got, want) {
		t.Errorf("got %v, not %v", got, want)
	}
	for _, off := range []int{strings.Index(src, "name"), at} {
		if out, err := ide.Rename(t.Context(), s, []string{filepath.Dir(path)}, path, off, "title"); err != nil || len(out.Edits[s.File(path)]) != 3 || len(out.Doubts) != 0 {
			t.Errorf("renaming them from %d gives %v, %v", off, out, err)
		}
	}
}

// TestDefinition asks where the name after each /*>x*/ is declared, which is after /*x*/.
// Nothing declares the one after /*>none*/.
func TestDefinition(t *testing.T) {
	mark := regexp.MustCompile(`/\*(>?)(\w+)\*/`)
	marks := regexp.MustCompile(`^(/\*>?\w+\*/)*`)
	for name, src := range definitions {
		t.Run(name, func(t *testing.T) {
			path := filepath.Join(vtest.Write(t, "-- main.v --"+src), "main.v")
			s := cache.New(vtest.Config())
			src := strings.TrimPrefix(src, "\n")
			places := map[string]int{}
			all := mark.FindAllStringSubmatchIndex(src, -1)
			for _, m := range all {
				m[1] += len(marks.FindString(src[m[1]:])) // where the name begins
				if m[2] == m[3] {
					places[src[m[4]:m[5]]] = m[1]
				}
			}
			for _, m := range all {
				if m[2] == m[3] {
					continue
				}
				got := -1
				if l := ide.Definition(s, path, m[1]); len(l) > 0 && l[0].File.Path == path {
					got = l[0].Span.Pos()
				}
				want, ok := places[src[m[4]:m[5]]]
				if !ok && src[m[4]:m[5]] == "none" {
					want = -1
				}
				if got != want {
					t.Errorf("%q leads to %d, not to %d", src[m[0]:min(m[1]+10, len(src))], got, want)
				}
			}
		})
	}
}
