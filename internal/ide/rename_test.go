package ide_test

import (
	"context"
	"fmt"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// marked writes the files of an archive, and returns where the mark `|` was. They are the
// installation of V too if they have one.
func marked(t *testing.T, archive string) (s *cache.Snapshot, root, path string, off int) {
	t.Helper()
	var name, src string
	for _, f := range vtest.Split(archive) {
		for i := range f.Text {
			if f.Text[i] == '|' && f.Text[i-1] != ' ' {
				name, off = f.Name, i
				f.Text = f.Text[:i] + f.Text[i+1:]
				break
			}
		}
		src += "-- " + f.Name + " --\n" + f.Text
	}
	root = vtest.Write(t, src)
	cfg := vtest.Config()
	if strings.Contains(src, "-- vlib/builtin/") {
		cfg.VRoot = root
	}
	return cache.New(cfg), root, filepath.Join(root, filepath.FromSlash(name)), off
}

// column is what a rename tells about a field that is a column of some tables.
func column(name string, tables ...string) string {
	return fmt.Sprintf("\n! `%[1]s` is also a column of `%[2]s`: in a database that already exists it keeps that name, and the queries with the new one fail. "+
		"Change it there too, or write @[sql: '%[1]s'] after the field.", name, strings.Join(tables, "`, `"))
}

// asTable is what a rename tells about a struct that is a table.
func asTable(name string) string {
	return fmt.Sprintf("\n! `%s` is also the table `%[2]s`: in a database that already exists it keeps that name, and the queries with the new one fail. "+
		"Change it there too, or write @[table: '%[2]s'] before the struct.", name, strings.ToLower(name))
}

// TestRename renames what the cursor `|` marks. The outcome is the lines that change,
// or the reason not to. Lines after `?` are places that the user is told to look at,
// and those after `!` what else they are told.
func TestRename(t *testing.T) {
	for _, tt := range []struct{ name, src, to, want string }{
		{"embedded field hidden", `
-- main.v --
struct A { x| int }
struct B {
	A
	y int
}
fn main() {
	b := B{A: A{x: 10}, y: 20}
	println(b.x)
}
`, "y", "no longer mean the same in main.v:8"},
		{"type parameter", `
-- main.v --
struct Box[T] { item T }
fn (b Box[T|]) get(other []T) T { return T(b.item) }
fn first[T](list []T) T { return list[0] }
`, "U", "main.v:1: struct Box[U] { item U }\nmain.v:2: fn (b Box[U]) get(other []U) U { return U(b.item) }"},
		{"parameter that calls name", `
-- main.v --
import geo
fn main() {
	println(geo.move(y: 2, x: 1))
	x := geo.move(1, 2)
	println(x)
}
-- geo/geo.v --
module geo
pub fn move(x| int, y int) int { return x - y }
fn back() int { return move(x: 1, y: 2) }
`, "from", "geo.v:2: pub fn move(from int, y int) int { return from - y }\ngeo.v:3: fn back() int { return move(from: 1, y: 2) }\nmain.v:3: 	println(geo.move(y: 2, from: 1))"},
		{"function called while compiling", `
-- main.v --
fn che|ck(n int) { assert n > 1 }
$check(2)
fn main() { $check(3) }
`, "test", "main.v:1: fn test(n int) { assert n > 1 }\nmain.v:2: $test(2)\nmain.v:3: fn main() { $test(3) }"},
		{"constant of a type", `
-- main.v --
struct User { age int }
const User.max| = 150
const User.half = User.max / 2
const max = 3
type Account = User
fn (u User) ok() bool { return u.age <= User.max && max > 2 }
fn most[T]() int { return T.max }
fn main() { println([User.max]int{}.len + Account.max + most[User]()) }
`, "limit", `main.v:2: const User.limit = 150
main.v:3: const User.half = User.limit / 2
main.v:6: fn (u User) ok() bool { return u.age <= User.limit && max > 2 }
main.v:8: fn main() { println([User.limit]int{}.len + Account.limit + most[User]()) }
? main.v:7`},
		{"constant of a type called as another", `
-- main.v --
struct User {}
const User.max| = 150
const User.min = 1
`, "min", "`min` already exists"},
		{"constant of a type called as what V tells", `
-- main.v --
struct User {}
const User.max| = 150
`, "idx", "`idx` is what V tells of every type"},
		{"type parameter called as a word", `
-- main.v --
fn first[T|](list []T) T { return list[0] }
`, "Item", "a capital letter"},
		{"type parameter called as another", `
-- main.v --
fn first[K, V|](list map[K]V, k K) V { return list[k] }
`, "K", "`K` already exists"},
		{"embedded method hidden", `
-- main.v --
struct A {}
struct B { A }
fn (a A) hi|() int { return 1 }
fn (b B) yo() int { return 2 }
fn main() { println(B{}.hi()) }
`, "yo", "no longer mean the same in main.v:5"},
		{"field of one of several variants", `
-- main.v --
struct A { x| int }
struct B { x int }
struct C {}
type Sum = A | B | C
fn f(s Sum) int {
	return match s {
		A, B { s.x }
		C { 0 }
	}
}
`, "y", "main.v:1: struct A { y int }\nmain.v:2: struct B { y int }\nmain.v:7: \t\tA, B { s.y }"},
		{"local hides constant", `
-- main.v --
const limit = 5
fn main() {
	a| := 1
	println(limit + a)
}
`, "limit", "`limit` already exists"},
		{"constant hidden by local", `
-- main.v --
const limit| = 5
fn main() {
	a := 1
	println(limit + a)
}
`, "a", "no longer mean the same in main.v:4"},
		{"variable and function", `
-- main.v --
fn total() int { return 1 }
fn main() {
	a| := 1
	println(a + total())
}
`, "total", "no longer mean the same in main.v:4"},
		{"constant named like a function", `
-- main.v --
const same| = 3
fn same() int { return same + 1 }
fn main() {
	println(same() + same)
}
`, "limit", "main.v:1: const limit = 3\nmain.v:2: fn same() int { return limit + 1 }\nmain.v:4: \tprintln(same() + limit)"},
		{"function named like a constant", `
-- main.v --
const same = 3
fn same|() int { return same + 1 }
fn main() {
	println(same() + same)
}
`, "limit", "main.v:2: fn limit() int { return same + 1 }\nmain.v:4: \tprintln(limit() + same)"},
		{"printing", `
-- main.v --
struct User {}
fn (u User) str|() string { return 'U' }
fn main() { println(User{}) }
`, "show", "meaning of its own"},
		{"iterator", `
-- main.v --
struct Count {}
fn (mut c Count) next|() ?int { return none }
fn main() { for x in Count{} { println(x) } }
`, "advance", "meaning of its own"},
		{"next of a parser", `
-- main.v --
struct Parser {}
fn (mut p Parser) next|() int { return 1 }
`, "advance", "main.v:2: fn (mut p Parser) advance() int { return 1 }"},
		{"test", `
-- main_test.v --
fn test_one|() {}
`, "one", "start with `test_`"},
		{"builtin function", "\n-- main.v --\nfn helper|() {}\n", "println", "provided by the language"},
		{"builtin type for a function", "\n-- main.v --\nfn helper|() {}\n", "string", "type of the language"},
		{"builtin type", "\n-- main.v --\nstruct P| {}\n", "IError", "provided by the language"},
		{"function called as one of C", "\n-- main.v --\nfn C.stat(p &char) i32\nfn stat|(p string) i32 { return C.stat(p.str) }\n-- a_windows.c.v --\nfn C.stat(p &char) i32\n", "look", "main.v:2: fn look(p string) i32 { return C.stat(p.str) }"},
		{"enum value called as another with an escape", "\n-- main.v --\nenum Level {\n\tnone = 1\n\t@none| = 2\n}\n", "quiet", "main.v:3: \tquiet = 2"},
		{"module name", "\n-- main.v --\nimport os\nfn main() {\n\ta| := 1\n\tprintln(os.args.len + a)\n}\n", "os", "a module that main.v imports"},
		{"own module", "\n-- lib.v --\nmodule lib\nconst a| = 1\n", "lib", "name of the module"},
		{"own module for a local", "\n-- lib.v --\nmodule lib\nfn f() {\n\ta| := 1\n\tprintln(a)\n}\n", "lib", "name of the module"},
		{"to str", `
-- main.v --
struct User {}
fn (u User) show|() string { return 'U' }
fn main() { println(User{}.show()) }
`, "str", "main.v:2: fn (u User) str() string { return 'U' }\nmain.v:3: fn main() { println(User{}.str()) }\n! V gives `str` a meaning of its own and may call it by itself."},
		{"to init", "\n-- main.v --\nfn setup|() {}\nfn main() {}\n", "init", "main.v:1: fn init() {}\n! V gives `init` a meaning of its own and may call it by itself."},
		{"to a test", "\n-- main_test.v --\nfn helper|() {}\nfn test_a() {}\n", "test_b", "main_test.v:1: fn test_b() {}\n! V gives `test_b` a meaning of its own and may call it by itself."},
		{"to an interface", `
-- main.v --
interface Speaker { speak() string }
struct Dog {}
fn (d Dog) speak() string { return 'woof' }
struct Rock {}
fn (r Rock) talk|() string { return '...' }
`, "speak", "main.v:5: fn (r Rock) speak() string { return '...' }\n! With this name `Rock` implements `main.Speaker`."},
		{"interface method", `
-- main.v --
interface Speaker { speak|() string }
struct Dog {}
fn (d Dog) speak() string { return 'woof' }
`, "talk", "main.v:1: interface Speaker { talk() string }\nmain.v:3: fn (d Dog) talk() string { return 'woof' }"},
		{"interface of several programs", `
-- v.mod --
Module {}
-- out/out.v --
module out
pub interface Writer { write() int }
-- disk/disk.v --
module disk
pub struct File {}
pub fn (f File) write|() int { return 1 }
-- net/net.v --
module net
import out
struct Conn {}
fn (c Conn) write() int { return 2 }
pub fn open() out.Writer { return Conn{} }
-- app/app.v --
module main
import disk
import out
fn main() { println(out.Writer(disk.File{}).write()) }
`, "put", `app.v:4: fn main() { println(out.Writer(disk.File{}).put()) }
disk.v:3: pub fn (f File) put() int { return 1 }
net.v:4: fn (c Conn) put() int { return 2 }
out.v:2: pub interface Writer { put() int }`},
		{"method of an interface like that of a type of a module", `
-- main.v --
import strings
interface Sink {
mut:
	write_string|(s string)
}
fn end(mut s Sink) { s.write_string('') }
fn main() {
	mut b := strings.new_builder(1)
	b.write_string('')
}
`, "put", "main.v:4: \tput(s string)\nmain.v:6: fn end(mut s Sink) { s.put('') }"},
		{"type parameter of a sum type that a function looks for", `
-- main.v --
struct None {}
type Maybe[T] = None | T
fn (m Maybe[T]) get[T]() T { return m as T }
fn has[T|](m Maybe[T]) bool {
	return match m {
		T { true }
		else { false }
	}
}
fn some[T](v T) Maybe[T] { return Maybe[T](v) }
-- more.v --
fn lacks[T](m Maybe[T]) bool { return m !is T }
`, "V", `main.v:2: type Maybe[V] = None | V
main.v:3: fn (m Maybe[V]) get[V]() V { return m as V }
main.v:4: fn has[V](m Maybe[V]) bool {
main.v:6: 		V { true }
more.v:1: fn lacks[V](m Maybe[V]) bool { return m !is V }`},
		{"type parameter of a type with the name of one in another program", `
-- bench.v --
module main
struct Kind[T] { val T }
fn main() {}
-- kind_test.v --
module main
struct Kind[T|] { val T }
fn test_kind() { assert Kind[int]{}.val == 0 }
`, "V", "kind_test.v:2: struct Kind[V] { val V }"},
		{"field that V takes in place of its struct", `
-- main.v --
type Opt = None | Some
type Res = Err | Ok
struct None {}
struct Err {}
struct Ok {}
struct Some { value| Res }
fn main() {
	r := Opt(Some{ value: Ok{} })
	if r is Some { println(Res(r)) }
}
`, "held", "there would be an error in main.v:9"},
		{"flag of a test", `
-- log_d_trace.v --
module log
fn trace|() int { return 1 }
-- log_test.v --
// vtest vflags: -d trace
module log
fn test_trace() { assert trace() == 1 }
`, "track", "log_d_trace.v:2: fn track() int { return 1 }\nlog_test.v:3: fn test_trace() { assert track() == 1 }"},
		{"one letter", "\n-- main.v --\nenum Color| { red }\n", "C", "single capital letters"},
		{"underscore", "\n-- main.v --\nstruct A { vv| int }\n", "_v", "start with `_`"},
		{"name of C", "\n-- main.v --\nimport os\nfn main() {\n\ta| := os.args\n\tprintln(a)\n}\n", "os__a", "start with `os__`"},
		{"later variable", `
-- main.v --
fn main() {
	if true {
		a| := 1
		println(a)
	}
	b := 2
	println(b)
}
`, "b", "main.v:3: \t\tb := 1\nmain.v:4: \t\tprintln(b)"},
		{"earlier variable", `
-- main.v --
fn main() {
	b := 2
	if true {
		a| := 1
		println(a + b)
	}
}
`, "b", "`b` already exists"},
		{"variable of a closure", `
-- main.v --
fn main() {
	x| := 1
	f := fn () int {
		y := 2
		return y
	}
	println(f() + x)
}
`, "y", "main.v:2: \ty := 1\nmain.v:7: \tprintln(f() + y)"},
		{"captured variable", `
-- main.v --
fn main() {
	x| := 1
	f := fn [x] () int {
		y := 2
		return y + x
	}
	println(f())
}
`, "y", "`y` already exists"},
		{"variable to a constant", "\n-- main.v --\nconst abc = 1\nfn main() {\n\tfor i| in 0 .. 2 { println(i) }\n}\n", "abc", "already exists"},
		{"constant to a variable", "\n-- main.v --\nconst abc| = 1\nfn main() {\n\tfor i in 0 .. 2 { println(i) }\n}\n", "i", "already the name of a constant"},
		{"platform files", `
-- a_windows.c.v --
fn os_name() string { return 'w' }
fn both() string { return os_name() }
-- a_nix.c.v --
fn os_name() string { return 'n' }
fn both() string { return os_name() }
-- main.v --
fn main() { println(os_|name()) }
`, "system", `a_nix.c.v:1: fn system() string { return 'n' }
a_nix.c.v:2: fn both() string { return system() }
a_windows.c.v:1: fn system() string { return 'w' }
a_windows.c.v:2: fn both() string { return system() }
main.v:1: fn main() { println(system()) }`},
		{"file for the other platforms", `
-- a_default.c.v --
fn os_|name() string { return 'd' }
-- a_linux.c.v --
fn os_name() string { return 'l' }
-- main.v --
fn main() { println(os_name()) }
`, "system", `a_default.c.v:1: fn system() string { return 'd' }
a_linux.c.v:1: fn system() string { return 'l' }
main.v:1: fn main() { println(system()) }`},
		{"platform fields", `
-- a_windows.c.v --
struct Term { width int }
-- a_nix.c.v --
struct Term { width int }
fn (t Term) size() int { return t.width }
-- main.v --
fn main() { println(Term{}.wi|dth) }
`, "cols", `a_nix.c.v:1: struct Term { cols int }
a_nix.c.v:2: fn (t Term) size() int { return t.cols }
a_windows.c.v:1: struct Term { cols int }
main.v:1: fn main() { println(Term{}.cols) }`},
		{"fields and methods of what an alias is in each platform", `
-- a_windows.c.v --
struct Select { id int }
fn (s Select) wait() {}
type Loop = Select
-- a_nix.c.v --
struct Poll { id| int }
fn (p Poll) wait() { println(p.id) }
type Loop = Poll
-- main.v --
fn f(l Loop) int { return l.id }
`, "number", `a_nix.c.v:1: struct Poll { number int }
a_nix.c.v:2: fn (p Poll) wait() { println(p.number) }
a_windows.c.v:1: struct Select { number int }
main.v:1: fn f(l Loop) int { return l.number }`},
		{"method of what an alias is in each platform", `
-- a_windows.c.v --
struct Select {}
fn (s Select) wait() {}
type Loop = Select
-- a_nix.c.v --
struct Poll {}
fn (p Poll) wait() {}
type Loop = Poll
-- main.v --
fn f(l Loop) { l.wait|() }
`, "poll", `a_nix.c.v:2: fn (p Poll) poll() {}
a_windows.c.v:2: fn (s Select) poll() {}
main.v:1: fn f(l Loop) { l.poll() }`},
		{"platform branches", `
-- main.v --
$if windows {
	fn plat() int { return 1 }
} $else {
	fn plat() int { return 2 }
}
fn main() { println(pl|at()) }
`, "system", `main.v:2: 	fn system() int { return 1 }
main.v:4: 	fn system() int { return 2 }
main.v:6: fn main() { println(system()) }`},
		{"two programs", `
-- one.v --
fn helper|() {}
fn main() { helper() }
-- two.v --
fn helper() {}
fn main() { helper() }
`, "aid", "one.v:1: fn aid() {}\none.v:2: fn main() { aid() }"},
		{"sql", `
-- main.v --
struct Person { age int }
fn find(db int) {
	min| := 3
	rows := sql db { select from Person where age > min limit min }!
	println(rows)
}
fn other() { min := 1 println(min) }
`, "least", "main.v:3: \tleast := 3\nmain.v:4: \trows := sql db { select from Person where age > least limit least }!"},
		{"like a word of sql", `
-- main.v --
struct Person { age int }
fn find(db int) {
	limit| := 3
	rows := sql db { select from Person limit limit }!
	println(rows)
}
`, "most", "main.v:3: \tmost := 3\nmain.v:4: \trows := sql db { select from Person limit most }!"},
		{"field like a column of who knows what", `
-- main.v --
struct Person { age| int }
fn find(db int) {
	rows := sql db { select from Nobody where age > 3 }!
	println(rows)
}
`, "years", "main.v:1: struct Person { years int }\n? main.v:3"},
		{"variable called as one of a query before it", `
-- main.v --
struct Person { age int }
fn find(db int) {
	some := [1].map(sql db { select from Person where age == it }!)
	it| := 2
	rows := sql db { select from Person where age == it }!
	println('${some} ${rows}')
}
`, "wanted", "main.v:4: \twanted := 2\nmain.v:5: \trows := sql db { select from Person where age == wanted }!"},
		{"column called as a statement of sql", `
-- main.v --
struct Event { create| int }
fn find(db int) {
	sql db { create table Event }!
	rows := sql db { select from Event where create > 3 }!
	println(rows)
}
`, "made", "main.v:1: struct Event { made int }\nmain.v:4: \trows := sql db { select from Event where made > 3 }!" + column("create", "Event")},
		{"names that are also words of sql", `
-- main.v --
struct Event { limit| int }
fn find(db int) {
	rows := sql db { select from Event where limit > 3 limit 5 }!
	some := sql db {
		select from Event order by limit limit 5
	}!
	println('${rows} ${some}')
}
`, "most", "main.v:1: struct Event { most int }\nmain.v:3: \trows := sql db { select from Event where most > 3 limit 5 }!\nmain.v:5: \t\tselect from Event order by most limit 5" + column("limit", "Event")},
		{"method called as an aggregate of sql", `
-- main.v --
struct Event { age int }
fn (e Event) sum|() int { return e.age }
fn find(db int, e Event) {
	total := sql db { select sum(age) from Event }!
	rows := sql db { select from Event where age > e.sum() }!
	println('${total} ${rows}')
}
`, "total", "main.v:2: fn (e Event) total() int { return e.age }\nmain.v:5: \trows := sql db { select from Event where age > e.total() }!"},
		{"field of two structs with the same table", `
-- main.v --
@[table: 'users'; index: 'id, age']
struct User { age| int }
@[table: 'users']
struct Part { age int }
struct Users { age int }
struct Other { age int }
`, "years", "main.v:2: struct User { years int }\n? main.v:1\n? main.v:4\n? main.v:5"},
		{"field of a key of several columns", `
-- main.v --
@[unique_key: 'scope, key']
struct Config { scope string key| string }
`, "word", "main.v:2: struct Config { scope string word string }\n? main.v:1"},
		{"text in sql", `
-- main.v --
struct Person { name string }
fn find(db int) {
	first| := 'a'
	one := sql db { select from Person where name == 'first' }!
	two := sql db { select from Person where name == '${first}' }!
	println('${one} ${two}')
}
`, "last", "main.v:3: \tlast := 'a'\nmain.v:5: \ttwo := sql db { select from Person where name == '${last}' }!"},
		{"sql field", `
-- main.v --
struct Person { age| int }
fn find(db int) {
	rows := sql db { select from Person where age > 3 }!
	println(rows)
}
`, "years", "main.v:1: struct Person { years int }\nmain.v:3: \trows := sql db { select from Person where years > 3 }!" + column("age", "Person")},
		{"column of sql", `
-- main.v --
struct Person { age int }
struct City { age int }
fn find(db int, age int) {
	rows := sql db { select from Person where age| > age order by age }!
	sql db { update Person set age = age + 1 where age == 1 }!
	println(rows)
	other := sql db { select from City where age > 3 }!
	println(other)
}
`, "years", "main.v:1: struct Person { years int }\nmain.v:4: \trows := sql db { select from Person where years > age order by years }!\nmain.v:5: \tsql db { update Person set years = years + 1 where years == 1 }!" + column("age", "Person")},
		{"column of an embedded struct", `
-- main.v --
import other
struct Person { other.Base }
struct City { other.Base }
fn main() {
	sql db {
		create table City
		insert p into Person
	}!
}
-- other/other.v --
module other
pub struct Base { pub: made| int }
fn all() { x := sql db { select from Base }! }
`, "born", "other.v:2: pub struct Base { pub: born int }" + column("Base.made", "City", "Person") + column("made", "Base")},
		{"column of a struct inside one that is embedded", `
-- main.v --
struct Deep { made| int }
struct Base { Deep }
struct Person { Base }
fn main() { x := sql db { select from Person }! }
`, "born", "main.v:1: struct Deep { born int }"},
		{"columns of many tables", `
-- main.v --
struct Base { made| int }
struct A1 { Base }
struct A2 { Base }
struct A3 { Base }
struct A4 { Base }
struct A5 { Base }
fn main() {
	sql db {
		create table A5
		create table A4
		create table A3
		create table A2
		create table A1
		drop table A1
	}!
}
`, "born", "main.v:1: struct Base { born int }\n! `Base.made` is also a column of `A1`, `A2`, `A3` and 2 more: in a database that already exists it keeps that name, " +
			"and the queries with the new one fail. Change it there too, or write @[sql: 'Base.made'] after the field."},
		{"column in the query of another file", `
-- main.v --
import people as p
fn main() { x := sql db { select from p.Person[int] where id == 1 }! }
-- people/people.v --
module people
pub struct Person[T] { pub: id int
	town| T }
`, "city", "people.v:3: \tcity T }" + column("town", "Person")},
		{"column of a table that is joined", `
-- main.v --
struct City { name| string }
struct Person { town int }
fn main() { x := sql db { select from Person join City on Person.town == City.id }! }
`, "called", "main.v:1: struct City { called string }" + column("name", "City")},
		{"column of a query that is built", `
-- main.v --
import orm
struct City { name| string }
fn main() { q := orm.new_query[City](db) }
`, "called", "main.v:2: struct City { called string }" + column("name", "City")},
		{"another row as a column", `
-- main.v --
struct City { id int }
struct Person { town| City }
fn main() { x := sql db { select from Person }! }
`, "city", "main.v:2: struct Person { city City }" + column("town", "Person")},
		{"rows of another table", `
-- main.v --
struct Pet { person int }
struct Person { pets| []Pet @[fkey: 'person'] }
fn main() { x := sql db { select from Person }! }
`, "animals", "main.v:2: struct Person { animals []Pet @[fkey: 'person'] }"},
		{"column of the rows of another table", `
-- main.v --
struct Pet { person| int }
struct Person { pets []Pet @[fkey: 'owner'] }
fn main() { x := sql db { select from Person }! }
`, "owner", "main.v:1: struct Pet { owner int }" + column("person", "Pet")},
		{"column of the row that another one has", `
-- main.v --
struct City { name| string }
struct Base { town ?City }
struct Person { Base }
fn main() { x := sql db { select from Person }! }
`, "called", "main.v:1: struct City { called string }" + column("name", "City")},
		{"field of a struct that is left out of a table", `
-- main.v --
struct City { name| string }
struct Person { town City @[skip] }
fn main() { x := sql db { select from Person }! }
`, "called", "main.v:1: struct City { called string }"},
		{"field that is not a column", `
-- main.v --
struct Person { age| int @[skip] }
fn main() { x := sql db { select from Person }! }
`, "years", "main.v:1: struct Person { years int @[skip] }"},
		{"field that a line in sql leaves out", `
-- main.v --
struct Person { age| int @[sql: '-'] }
fn main() { x := sql db { select from Person }! }
`, "years", "main.v:1: struct Person { years int @[sql: '-'] }"},
		{"column with its name written", `
-- main.v --
struct Person { age| int @[sql: 'age'] }
fn main() { x := sql db { select from Person where age > 3 }! }
`, "years", "main.v:1: struct Person { years int @[sql: 'age'] }\nmain.v:2: fn main() { x := sql db { select from Person where years > 3 }! }"},
		{"column with its type written", `
-- main.v --
struct Person { age| int @[sql: serial] }
fn main() { x := sql db { select from Person }! }
`, "years", "main.v:1: struct Person { years int @[sql: serial] }" + column("age", "Person")},
		{"field of a struct that is not a table", `
-- main.v --
struct Person { age| int }
struct City { person int }
fn main() { x := sql db { select from City where person == 1 }! }
`, "years", "main.v:1: struct Person { years int }"},
		{"method of a table", `
-- main.v --
struct Person { age int }
fn (p Person) old|() bool { return p.age > 80 }
fn main() { x := sql db { select from Person }! }
`, "aged", "main.v:2: fn (p Person) aged() bool { return p.age > 80 }"},
		{"column in the queries inside of another", `
-- main.v --
struct Person { age| int  town int }
struct City { age int }
fn main() {
	x := sql db { select from Person where town in (select age from City where age > 1) && age > 2 }!
	y := sql db { select from City where age in (select age from Person where age > 1 group by age having age > 2) }!
	z := sql db { select age from City where age > 1 union select age from Person where age > 2 }!
}
`, "years", "main.v:1: struct Person { years int  town int }\n" +
			"main.v:4: \tx := sql db { select from Person where town in (select age from City where age > 1) && years > 2 }!\n" +
			"main.v:5: \ty := sql db { select from City where age in (select years from Person where years > 1 group by years having years > 2) }!\n" +
			"main.v:6: \tz := sql db { select age from City where age > 1 union select years from Person where years > 2 }!" + column("age", "Person")},
		{"struct that is a table", `
-- main.v --
struct Person| { age int }
struct City { age int }
fn main() {
	x := sql db { select from Person where age > 1 }!
	y := sql db { select from City }!
}
`, "User", "main.v:1: struct User { age int }\nmain.v:4: \tx := sql db { select from User where age > 1 }!" + asTable("Person")},
		{"struct that is a table in another file", `
-- main.v --
import people as p
fn main() { sql db { create table p.Person[int] }! }
-- people/people.v --
module people
pub struct Person|[T] { pub: id int }
`, "User", "main.v:2: fn main() { sql db { create table p.User[int] }! }\npeople.v:2: pub struct User[T] { pub: id int }" + asTable("Person")},
		{"struct that is a table of a query that is built", `
-- main.v --
import orm
struct City| { name string }
fn main() { q := orm.new_query[City](db) }
`, "Town", "main.v:2: struct Town { name string }\nmain.v:3: fn main() { q := orm.new_query[Town](db) }" + asTable("City")},
		{"struct of the rows of another table", `
-- main.v --
struct Pet| { person int }
struct Person { pets []Pet @[fkey: 'person'] }
fn main() { x := sql db { select from Person }! }
`, "Animal", "main.v:1: struct Animal { person int }\nmain.v:2: struct Person { pets []Animal @[fkey: 'person'] }" + asTable("Pet")},
		{"struct whose table has its name written", `
-- main.v --
@[table: 'people']
struct Person| { age int }
fn main() { x := sql db { select from Person }! }
`, "User", "main.v:2: struct User { age int }\nmain.v:3: fn main() { x := sql db { select from User }! }"},
		{"struct whose table is called the same", `
-- main.v --
struct UserRow| { age int }
fn main() { x := sql db { select from UserRow }! }
`, "Userrow", "main.v:1: struct Userrow { age int }\nmain.v:2: fn main() { x := sql db { select from Userrow }! }"},
		{"struct that is not a table", `
-- main.v --
struct Person| { age int }
struct City { mayor int }
fn main() { x := sql db { select from City where mayor == Person{}.age }! }
`, "User", "main.v:1: struct User { age int }\nmain.v:3: fn main() { x := sql db { select from City where mayor == User{}.age }! }"},
		{"struct that a table embeds", `
-- main.v --
struct Base| { made int  kept int @[sql: 'kept']  left int @[skip] }
struct Person { Base }
struct City { Base }
fn main() { sql db { create table Person create table City }! }
`, "Common", "main.v:1: struct Common { made int  kept int @[sql: 'kept']  left int @[skip] }\nmain.v:2: struct Person { Common }\nmain.v:3: struct City { Common }\n" +
			"! `Base.made` is also a column of `City`, `Person`, with the name of the struct: in a database that already exists it keeps it, " +
			"and the queries with the new one fail. Change it there too, or write @[sql: 'Base.made'] after the field."},
		{"struct with many fields that a table embeds", `
-- main.v --
struct Base| { made int  kept int  left int  seen int }
struct Person { Base }
fn main() { sql db { create table Person create table Base }! }
`, "Common", "main.v:1: struct Common { made int  kept int  left int  seen int }\nmain.v:2: struct Person { Common }\nmain.v:3: fn main() { sql db { create table Person create table Common }! }" + asTable("Base") +
			"\n! `Base.kept`, `Base.left`, `Base.made` and 1 more are also columns of `Person`, with the name of the struct: in a database that already exists they keep it, " +
			"and the queries with the new one fail. Change them there too, or write their names after the fields, as @[sql: 'Base.kept']."},
		{"other name of a struct, that a table embeds", `
-- main.v --
struct Base { made int }
type Other| = Base
struct Person { Other }
fn main() { x := sql db { select from Person }! }
`, "Common", "main.v:2: type Common = Base\nmain.v:3: struct Person { Common }\n" +
			"! `Other.made` is also a column of `Person`, with the name of the struct: in a database that already exists it keeps it, " +
			"and the queries with the new one fail. Change it there too, or write @[sql: 'Other.made'] after the field."},
		{"struct that a table embeds with another name", `
-- main.v --
struct Base| { made int }
type Other = Base
struct Person { Other }
fn main() { x := sql db { select from Person }! }
`, "Common", "main.v:1: struct Common { made int }\nmain.v:2: type Other = Common"},
		{"struct inside of one that a table embeds", `
-- main.v --
struct Deep| { made int }
struct Base { Deep }
struct Person { Base }
fn main() { x := sql db { select from Person }! }
`, "Low", "main.v:1: struct Low { made int }\nmain.v:2: struct Base { Low }"},
		{"field with another name in sql", `
-- main.v --
struct Person { age| int @[sql: 'column'] }
fn find(db int) {
	rows := sql db { select from Person where age > 3 order by column }!
	println(rows)
}
`, "years", "main.v:1: struct Person { years int @[sql: 'column'] }\nmain.v:3: \trows := sql db { select from Person where years > 3 order by column }!"},
		{"like the variable that a column is compared with", `
-- main.v --
struct Person { age| int }
fn find(db int, years int) {
	rows := sql db { select from Person where age > years }!
	println(rows)
}
`, "years", "main.v:1: struct Person { years int }\nmain.v:3: \trows := sql db { select from Person where years > years }!" + column("age", "Person")},
		{"assembly", `
-- main.v --
fn main() {
	a| := 1
	mut b := 0
	asm amd64 {
		mov rax, a
		; =r (b)
		; r (a)
	}
	println(b)
}
`, "input", "main.v:2: \tinput := 1\nmain.v:5: \t\tmov rax, input\nmain.v:7: \t\t; r (input)"},
		{"variable called as what assembly has", `
-- main.v --
fn main() {
	mut c| := 0
	n := 3
	asm amd64 {
		mov c, 5
		; +r (c)
		; c (n)
	}
	asm volatile amd64 raw {
		"movl $5, %[c]"
		; "+r" (c)
	}
	asm volatile amd64 raw {
		"movl $5, %[c]"
		; [c] "+r" (n)
	}
}
`, "count", "main.v:11: \t\t; \"+r\" (count)\nmain.v:2: \tmut count := 0\nmain.v:5: \t\tmov count, 5\nmain.v:6: \t\t; +r (count)\n? main.v:10"},
		{"template with a name after a dollar", `
-- page.txt --
age: $age of ${age}
@for _ in age { $age }
user@@age
-- main.v --
fn page(age| []int) string {
	return $tmpl('page.txt')
}
`, "ages", "main.v:1: fn page(ages []int) string {\n? page.txt:1\n? page.txt:2"},
		{"template with a condition", `
-- page.txt --
@if hidden { <p>hidden</p> }
@if hidden { <p>@{hidden}</p> }
-- main.v --
fn page(hidden| bool) string {
	return $tmpl('page.txt')
}
`, "off", "main.v:1: fn page(off bool) string {\n? page.txt:1\n? page.txt:2\n? page.txt:2"},
		{"template", `
-- page.txt --
<b title="greeting">Hello</b>
@greeting @{app.title}
-- main.v --
struct App { title string }
fn page(app App) string {
	greeting| := 'hi'
	return $tmpl('page.txt')
}
fn other() { greeting := 1 println(greeting) }
`, "salute", "main.v:3: \tsalute := 'hi'\n? page.txt:2"},
		{"included template", `
-- v.mod --
Module {}
-- templates/index.html --
@include 'header'
-- templates/header.html --
<h1>@{app.title}</h1>
-- shop/shop.v --
module shop
pub struct App { pub: title| string }
-- web/web.v --
module web
import shop
fn (app &shop.App) index() int { return $veb.html() }
-- other/other.v --
module other
fn index(app int) int { return $veb.html() }
`, "name", "shop.v:2: pub struct App { pub: name string }\n? header.html:1"},
		{"offset", `
-- main.v --
struct Foo {
	a int
	b| int
}
fn main() { println(__offsetof(Foo, b)) }
`, "c", "main.v:3: \tc int\nmain.v:5: fn main() { println(__offsetof(Foo, c)) }"},
		{"field of a sum type", `
-- main.v --
struct Circle { r| int }
struct Square { r int }
struct Other { r int }
type Shape = Circle | Square
fn main() {
	s := Shape(Circle{1})
	println(s.r + Other{}.r)
}
`, "radius", `main.v:1: struct Circle { radius int }
main.v:2: struct Square { radius int }
main.v:7: 	println(s.radius + Other{}.r)`},
		{"alias of a module", `
-- main.v --
import os as system
fn first() string { return system.args[0] }
fn main() { println(sys|tem.args.len) }
`, "sys", "main.v:1: import os as sys\nmain.v:2: fn first() string { return sys.args[0] }\nmain.v:3: fn main() { println(sys.args.len) }"},
		{"alias like the module", "\n-- main.v --\nimport os as system|\nfn main() { println(system.args) }\n", "os", "take away the `as`"},
		{"alias like a variable", "\n-- main.v --\nimport os as system|\nfn main() {\n\ta := system.args\n\tprintln(a)\n}\n", "a", "`a` already exists"},
		{"module without an alias", "\n-- main.v --\nimport os|\nfn main() { println(os.args) }\n", "system", "named after their directory"},
		{"label", `
-- main.v --
fn main() {
	outer|: for i in 0 .. 3 {
		for {
			if i == 1 { continue outer }
			break outer
		}
	}
	outer: for { break outer }
}
`, "rows", "main.v:2: \trows: for i in 0 .. 3 {\nmain.v:4: \t\t\tif i == 1 { continue rows }\nmain.v:5: \t\t\tbreak rows"},
		{"label to go to", `
-- main.v --
fn main() {
	f := fn () {
		unsafe { goto done }
		done:
	}
	f()
	unsafe { goto do|ne }
	done:
}
`, "end", "main.v:7: \tunsafe { goto end }\nmain.v:8: \tend:"},
		{"label like another", "\n-- main.v --\nfn main() {\n\ta|: for { break a }\n\tb: for { break b }\n}\n", "b", "`b` already exists"},
		{"field of a variant only", `
-- main.v --
struct Circle { r| int }
struct Square { r int }
type Shape = Circle | Square
fn main() {
	println(Circle{1}.r + Square{2}.r)
}
`, "radius", "main.v:1: struct Circle { radius int }\nmain.v:5: \tprintln(Circle{1}.radius + Square{2}.r)"},
		{"private type in another module", `
-- main.v --
import csv
fn read(r csv.Reader) {}
fn main() { read(csv.open()) }
-- csv/csv.v --
module csv
struct Reader| {}
pub fn open() Reader { return Reader{} }
`, "Source", "csv.v:2: struct Source {}\ncsv.v:3: pub fn open() Source { return Source{} }\nmain.v:2: fn read(r csv.Source) {}"},
		{"method of a C type with an alias", `
-- main.v --
struct C.Counter { value int }
type Counter = C.Counter
fn (c C.Counter) read|() int { return c.value }
fn (c Counter) read() int { return c.value + 100 }
fn f(a C.Counter, b Counter) int { return a.read() + b.read() }
`, "get", "main.v:3: fn (c C.Counter) get() int { return c.value }\nmain.v:5: fn f(a C.Counter, b Counter) int { return a.get() + b.read() }"},
		{"method for another backend", `
-- main.v --
import lib
fn main() { lib.Pipe{}.close(1) }
-- lib/pipe.v --
module lib
pub struct Pipe {}
pub fn (p Pipe) close(code int) {}
pub interface Closer { close() }
pub struct Other {}
pub fn (o Other) close() {}
-- lib/pipe.js.v --
module lib
pub struct Pipe {}
pub fn (p Pipe) close|() {}
`, "end", "main.v:2: fn main() { lib.Pipe{}.end(1) }\npipe.js.v:3: pub fn (p Pipe) end() {}\npipe.v:3: pub fn (p Pipe) end(code int) {}\npipe.v:4: pub interface Closer { end() }\npipe.v:6: pub fn (o Other) end() {}"},
		{"method of builtin like that of an interface", `
-- main.v --
interface Cloner { copy() Cloner }
fn main() { println([1].copy()) }
-- vlib/builtin/builtin.v --
module builtin
pub struct array {}
pub fn (a array) copy|() array { return a }
pub fn println(s string) {}
`, "twin", "builtin.v:3: pub fn (a array) twin() array { return a }\nmain.v:2: fn main() { println([1].twin()) }"},
		{"module in the folder of the program", `
-- foo.v --
module foo
pub struct Foo| {}
-- main.v --
module main
import foo { Foo }
fn main() { println(Foo{}) }
`, "Bar", "foo.v:2: pub struct Bar {}\nmain.v:2: import foo { Bar }\nmain.v:3: fn main() { println(Bar{}) }"},
		{"constant named like its module", `
-- main.v --
struct Record { answer string }
const main = Record{ answer: 'field' }
const answer| = 42
fn main() { println(main.answer + answer) }
`, "result", "main.v:3: const result = 42\nmain.v:4: fn main() { println(main.result + result) }"},
		{"members that V provides", `
-- main.v --
struct List { len| int }
fn main() {
	a := []int{len: 3}
	c := chan int{cap: 1}
	println(List{ len: a.len + c.len }.len)
}
`, "size", "main.v:1: struct List { size int }\nmain.v:5: \tprintln(List{ size: a.len + c.len }.size)"},
		{"method that a flag enum has too", `
-- main.v --
@[flag]
enum Mode { read write }
struct List {}
fn (l List) has|(x int) bool { return x > 0 }
fn main() { println(List{}.has(1) && Mode.read.has(.read)) }
`, "holds", "main.v:4: fn (l List) holds(x int) bool { return x > 0 }\nmain.v:5: fn main() { println(List{}.holds(1) && Mode.read.has(.read)) }"},
		{"field in a generic function", `
-- main.v --
import lib
struct Digest { size| int }
fn main() { println(lib.double(Digest{ size: 1 })) }
-- lib/lib.v --
module lib
pub fn double[H](h H) int { return h.size * 2 }
pub fn other(s string) int { return s.size }
`, "bytes", "main.v:2: struct Digest { bytes int }\nmain.v:3: fn main() { println(lib.double(Digest{ bytes: 1 })) }\n? lib.v:2"},
		{"method in a generic function next to it", `
-- main.v --
struct Clock {}
fn (c Clock) stop|() {}
struct Timer {}
fn (t Timer) stop() {}
fn (t Timer) again() { t.stop() }
fn call[T](x T) { x.stop() }
`, "halt", "main.v:2: fn (c Clock) halt() {}\n? main.v:6"},
		{"name of a type in a generic function", `
-- main.v --
struct User { name| string }
fn show[T](x T) string { return T.name + typeof(x).name }
fn main() { println(show(User{})) }
`, "title", "main.v:1: struct User { title string }"},
		{"field next to a method of the embedded struct", `
-- main.v --
interface Coded { code| () int }
struct Base {}
fn (b Base) code() int { return 1 }
struct Failure { Base
	code string }
fn main() { println(Coded(Failure{ code: 'x' }).code()) }
`, "number", "main.v:1: interface Coded { number () int }\nmain.v:3: fn (b Base) number() int { return 1 }\nmain.v:6: fn main() { println(Coded(Failure{ code: 'x' }).number()) }"},
		{"test kept in a variable", `
-- main.v --
type Kind = Enum | Struct
struct Enum { is_flag| bool }
struct Struct {}
fn f(a Kind) bool {
	is_enum := a is Enum
	return is_enum && a.is_flag
}
`, "flags", "main.v:2: struct Enum { flags bool }\nmain.v:6: \treturn is_enum && a.flags"},
		{"method of a sum type for several variants", `
-- main.v --
type Kind = Enum | Struct | Union
struct Enum { name string }
struct Struct { name string }
struct Union {}
fn (k Kind) name|() string { return 'kind' }
fn f(k Kind) string {
	match k {
		Enum, Struct { return k.name() }
		else { return k.name() }
	}
}
`, "text", "main.v:5: fn (k Kind) text() string { return 'kind' }\nmain.v:8: \t\tEnum, Struct { return k.text() }\nmain.v:9: \t\telse { return k.text() }"},
		{"method of a sum type that a variant has too", `
-- main.v --
type Kind = Enum | Struct | Union
struct Enum {}
struct Struct {}
struct Union {}
fn (k Kind) name|() string { return 'kind' }
fn (e Enum) name() string { return 'enum' }
fn f(k Kind) string {
	if k is Enum || k is Struct {
		return k.name()
	}
	match k {
		Enum, Struct { return k.name() }
		else { return '' }
	}
}
`, "text", "main.v:12: \t\tEnum, Struct { return k.text() }\nmain.v:5: fn (k Kind) text() string { return 'kind' }\nmain.v:6: fn (e Enum) text() string { return 'enum' }\nmain.v:9: \t\treturn k.text()"},
		{"method in another file than its type", `
-- shape/json.v --
module shape
pub fn (s Shape) encode|() string { return '' }
-- shape/shape.v --
module shape
pub struct Shape {}
-- web/web.v --
module web
pub interface Encoder { encode() string }
-- main.v --
import shape
import web
fn main() { println(web.Encoder(shape.Shape{}).encode()) }
`, "text", "json.v:2: pub fn (s Shape) text() string { return '' }\nmain.v:3: fn main() { println(web.Encoder(shape.Shape{}).text()) }\nweb.v:2: pub interface Encoder { text() string }"},
		{"method of a sum type after a test that goes on with the loop", `
-- main.v --
type Kind = Enum | Struct
struct Enum {}
struct Struct {}
fn (k Kind) name|() string { return 'kind' }
fn (e Enum) name() string { return 'enum' }
fn f(list []Kind) string {
	for k in list {
		if k !is Enum { continue }
		println(k.name())
	}
	k := list[0]
	if k !is Enum { for {} }
	println(k.name())
	if k !is Enum { return '' }
	return k.name()
}
`, "text", "main.v:13: \tprintln(k.text())\nmain.v:4: fn (k Kind) text() string { return 'kind' }\nmain.v:9: \t\tprintln(k.text())"},
		{"what $embed_file gives", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/v/embed_file/embed_file.v --
module embed_file
pub struct EmbedFileData {}
pub fn (d EmbedFileData) to_bytes|() int { return 1 }
-- main.v --
fn main() { println($embed_file('main.v').to_bytes()) }
`, "bytes", "embed_file.v:3: pub fn (d EmbedFileData) bytes() int { return 1 }\nmain.v:1: fn main() { println($embed_file('main.v').bytes()) }"},
		{"field that the compiler gives a value", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/v/embed_file/embed_file.v --
module embed_file
pub struct EmbedFileData { len| int }
-- vlib/v/parser/parser.v --
module parser
fn embed() []string { return ['embed_file.EmbedFileData', 'len'] }
`, "size", "looks for `len` by its name, in parser.v:2"},
		{"method of an interface that builtin has only for a flag", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/builtin/ownership_d_ownership.v --
module builtin
interface OwnershipDrop { release() }
-- main.v --
struct File {}
fn (f File) release|() {}
`, "close", "main.v:2: fn (f File) close() {}\nownership_d_ownership.v:2: interface OwnershipDrop { close() }"},
		{"function called as a command of the compiler", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/arrays/diff/diff.v --
module diff
pub fn diff|() int { return 1 }
-- vlib/v/help/help.v --
module help
// The code in C has it as diff__diff.
const topics = ['repeat', 'diff']
`, "compare", "diff.v:2: pub fn compare() int { return 1 }"},
		{"field that the compiler has in C", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/v/reflection/reflection.v --
module reflection
pub struct Function { args| []int }
-- vlib/v/gen/c/reflection.v --
module c
fn made(args string) string { return '(reflection__Function){.mod = 1, .args = ${args}}' }
`, "params", "looks for `args` by its name, in reflection.v:2"},
		{"field that the compiler has in C after a constant", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/v/reflection/reflection.v --
module reflection
pub struct Type { idx| int }
-- vlib/v/gen/c/reflection.v --
module c
const prefix = 'reflection__'
fn made(idx int) string { return 'add((${prefix}Type){.name = 1, .idx = ${idx}})' }
`, "index", "looks for `idx` by its name, in reflection.v:3"},
		{"function that the compiler looks for with its types", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/orm/orm.v --
module orm
pub fn new_query|[T](x T) {}
-- vlib/v/transform/orm.v --
module transform
fn query(of string) string { return 'orm.new_query_T_${of}' }
`, "ask", "looks for `new_query` by its name, in orm.v:2"},
		{"field of builtin that the compiler has in C", `
-- vlib/builtin/builtin.v --
module builtin
pub struct SliceIndex { is_range| bool }
-- vlib/v/gen/c/array.v --
module c
fn (mut g Gen) slice() {
	ct := g.typ('SliceIndex')
	g.write('(${ct}){.is_range = true}')
}
`, "ranged", "looks for `is_range` by its name, in array.v:4"},
		{"field in $__offsetof", `
-- main.v --
struct Point { x int y| int }
fn main() { println($__offsetof(Point, y)) }
`, "z", "main.v:1: struct Point { x int z int }\nmain.v:2: fn main() { println($__offsetof(Point, z)) }"},
		{"fields that a branch for several variants reads", `
-- main.v --
type Kind = List | Maybe | Struct
struct Item {}
fn (i Item) id() int { return 1 }
struct List { elem| Item }
struct Maybe { elem Item }
struct Struct {}
fn f(k Kind) int {
	return match k {
		List, Maybe { k.elem.id() }
		else { 0 }
	}
}
`, "item", "main.v:4: struct List { item Item }\nmain.v:5: struct Maybe { item Item }\nmain.v:9: \t\tList, Maybe { k.item.id() }"},
		{"field where a branch for several variants reads it", `
-- main.v --
type Kind = List | Maybe | Struct
struct List { elem int }
struct Maybe { elem int }
struct Struct { elem int }
fn f(k Kind) int {
	return match k {
		List, Maybe { k.elem| }
		Struct { k.elem }
	}
}
`, "item", "main.v:2: struct List { item int }\nmain.v:3: struct Maybe { item int }\nmain.v:7: \t\tList, Maybe { k.item }"},
		{"variable in the width of a text", `
-- main.v --
fn show(x f64) {
	wide| := 8
	println('${x:(wide).(wide - 5)f} ${x:0(wide)d}')
}
`, "width", "main.v:2: \twidth := 8\nmain.v:3: \tprintln('${x:(width).(width - 5)f} ${x:0(width)d}')"},
		{"field that another struct takes", `
-- conf/conf.v --
module conf
pub struct Config { pub: wide| int, name string }
-- main.v --
import conf
struct Window { wide int, name string, open bool }
-- open.v --
import conf
fn open(c conf.Config) Window {
	return Window{
		...c
		name: 'main'
	}
}
`, "width", "conf.v:2: pub struct Config { pub: width int, name string }\nmain.v:2: struct Window { width int, name string, open bool }"},
		{"field that is given apart from another struct", `
-- main.v --
struct Config { wide int, name| string }
struct Window { wide int, name string }
fn open(c &Config) Window { return Window{ ...c, name: 'main' } }
`, "title", "main.v:1: struct Config { wide int, title string }"},
		{"field of structs without a name", `
-- main.v --
fn show(a struct { name string age int }) { println(a.age) }
fn main() {
	a := struct { name: 'x', age|: 1 }
	show(a)
}
`, "years", "main.v:1: fn show(a struct { name string years int }) { println(a.years) }\nmain.v:3: \ta := struct { name: 'x', years: 1 }"},
		{"method that is called without its receiver in generic code", `
-- main.v --
struct Decoder {}
fn (mut d Decoder) decode|[T](mut val T) {
	$if T.indirections != 0 {
	} $else $if T is $struct {
		decode(mut val.val)
	}
}
`, "read", "main.v:2: fn (mut d Decoder) read[T](mut val T) {\nmain.v:5: \t\tread(mut val.val)"},
		{"struct that a generic function finds embedded", `
-- main.v --
struct Base| { id int }
struct App { Base }
fn reset[T](mut app T) { app.Base = Base{} }
`, "Core", "main.v:1: struct Core { id int }\nmain.v:2: struct App { Core }\nmain.v:3: fn reset[T](mut app T) { app.Base = Core{} }\n? main.v:3"},
		{"type parameter of a sum type and of its methods", `
-- tree/tree.v --
module tree
struct Empty {}
struct Node[T] { value T }
pub type Tree[T] = Empty | Node[T]
fn one[T](t Tree[T]) bool { return t is Empty }
-- tree/size.v --
module tree
pub fn (t Tree[T|]) size[T]() int { return if t is Node[T] { 1 } else { 0 } }
fn (n Node[T]) get() T { return n.value }
`, "V", "size.v:2: pub fn (t Tree[V]) size[V]() int { return if t is Node[V] { 1 } else { 0 } }\ntree.v:4: pub type Tree[V] = Empty | Node[V]"},
		{"type parameter of an interface and of its methods", `
-- main.v --
interface Iter[T|] { next() ?T }
fn (mut i Iter[T]) count[T]() int { return if i.next() == none { 0 } else { 1 } }
fn (i Iter[U]) first() U { return i.next() or { panic(err) } }
`, "V", "main.v:1: interface Iter[V] { next() ?V }\nmain.v:2: fn (mut i Iter[V]) count[V]() int { return if i.next() == none { 0 } else { 1 } }"},
		{"type parameter of a type with methods for two platforms", `
-- box/box.v --
module box
pub struct Box[T|] { value T }
-- box/box_windows.c.v --
module box
pub fn (b Box[T]) get() T { return b.value }
-- box/box_default.c.v --
module box
pub fn (b Box[T]) get() ?T { return b.value }
`, "V", "box.v:2: pub struct Box[V] { value V }\nbox_default.c.v:2: pub fn (b Box[V]) get() ?V { return b.value }\nbox_windows.c.v:2: pub fn (b Box[V]) get() V { return b.value }"},
		{"type that a test declares in two branches", `
-- main_test.v --
$if fast ? {
	enum Mode { slow quick }
} $else {
	enum Mode| { slow good }
}
fn test_mode() { assert Mode.slow == .slow }
`, "Speed", "main_test.v:2: \tenum Speed { slow quick }\nmain_test.v:4: \tenum Speed { slow good }\nmain_test.v:6: fn test_mode() { assert Speed.slow == .slow }"},
		{"type parameter with the name of C", `
-- main.v --
struct Box[T] { value T }
fn (b Box[T|]) get() T { return b.value }
`, "C", "does not always take `C`"},
		{"type parameter that the receiver has too", `
-- main.v --
struct Box[T] { value T }
fn (b Box[T|]) get[T]() T { return b.value }
fn main() { println(Box[int]{1}.get()) }
`, "V", "main.v:1: struct Box[V] { value V }\nmain.v:2: fn (b Box[V]) get[V]() V { return b.value }"},
		{"method that an interface finds through the alias of a reference", `
-- main.v --
interface Mixed { address|() int label() string }
struct Record { n int }
fn (r &Record) address() int { return r.n }
type RecordPtr = &Record
fn (r RecordPtr) label() string { return '' }
fn f(p RecordPtr) int { return Mixed(p).address() }
`, "place", "main.v:1: interface Mixed { place() int label() string }\nmain.v:3: fn (r &Record) place() int { return r.n }\nmain.v:6: fn f(p RecordPtr) int { return Mixed(p).place() }"},
		{"method that an interface finds through the alias of a reference, from the method", `
-- main.v --
interface Mixed { address() int label() string }
struct Record { n int }
fn (r &Record) address|() int { return r.n }
type RecordPtr = &Record
fn (r RecordPtr) label() string { return '' }
fn f(p RecordPtr) int { return Mixed(p).address() }
`, "place", "main.v:1: interface Mixed { place() int label() string }\nmain.v:3: fn (r &Record) place() int { return r.n }\nmain.v:6: fn f(p RecordPtr) int { return Mixed(p).place() }"},
		{"field of an interface next to a method", `
-- main.v --
interface Block { size| int }
struct Cipher { size int }
fn (c Cipher) size() int { return 16 }
fn f(b Block) int { return b.size }
fn main() { println(f(Cipher{})) }
`, "width", "main.v:1: interface Block { width int }\nmain.v:2: struct Cipher { width int }\nmain.v:4: fn f(b Block) int { return b.width }"},
		{"function of a module that a file next to the program declares", `
-- c.v --
module c
pub fn greet|() {}
-- main.v --
import c
fn main() { c.greet() }
`, "hello", "c.v:2: pub fn hello() {}\nmain.v:2: fn main() { c.hello() }"},
		{"type with its name in C", `
-- log/log.v --
module log
pub struct Logger| {}
-- main.v --
import log
pub struct C.log__Logger {}
fn main() { println(log.Logger{}) }
`, "Writer", "log.v:2: pub struct Writer {}\nmain.v:3: fn main() { println(log.Writer{}) }\n? main.v:2"},
		{"private type with its name in C in code that does not import it", `
-- log/log.v --
module log
struct Logger| {}
-- main.v --
struct C.log__Logger {}
`, "Writer", "log.v:2: struct Writer {}\n? main.v:1"},
		{"function only for another platform", `
-- a_haiku.c.v --
fn trace|() {}
-- main.v --
fn main() { trace() }
`, "follow", "a_haiku.c.v:1: fn follow() {}\n? main.v:1"},
		{"function of a program only for the other platforms", `
-- a_default.c.v --
fn trace|() {}
-- a_nix.c.v --
fn other() {}
-- a_windows.c.v --
fn other() {}
-- main.v --
fn main() { trace() }
`, "follow", "a_default.c.v:1: fn follow() {}\n? main.v:1"},
		{"type of a module with two paths, with its name in C", `
-- v.mod --
Module { name: 'v' }
-- vlib/builtin/builtin.v --
module builtin
-- vlib/log/log.v --
module log
pub struct Logger| {}
pub struct C.log__Logger {}
`, "Writer", "log.v:2: pub struct Writer {}\n? log.v:3"},
		{"method of a type that is of another module for each platform", `
-- v.mod --
Module {}
-- one/one.v --
module one
pub struct Clip {}
pub fn (c Clip) wipe() {}
-- two/two.v --
module two
pub struct Clip {}
pub fn (c Clip) wipe() {}
-- clip/clip_android.c.v --
module clip
import two
pub type Clip = two.Clip
-- clip/clip_darwin.v --
module clip
pub struct Clip {}
fn (c Clip) wipe|() {}
-- clip/clip_default.c.v --
module clip
import one
pub type Clip = one.Clip
-- clip/clip.v --
module clip
pub fn (c Clip) clear() { c.wipe() }
`, "drop_all", `clip.v:2: pub fn (c Clip) clear() { c.drop_all() }
clip_darwin.v:3: fn (c Clip) drop_all() {}
one.v:3: pub fn (c Clip) drop_all() {}
two.v:3: pub fn (c Clip) drop_all() {}`},
		{"type that is an alias for other platforms", `
-- clip_darwin.v --
module clip
pub struct Clip| {}
-- clip_default.c.v --
module clip
pub type Clip = string
-- clip.v --
module clip
pub fn (c Clip) clear() {}
`, "Board", "clip.v:2: pub fn (c Board) clear() {}\nclip_darwin.v:2: pub struct Board {}\nclip_default.c.v:2: pub type Board = string"},
		{"global with the name that lists give to what they hold", `
-- main.v --
__global it| = 99
struct R {}
fn (r R) any(f fn () bool) bool { return f() }
fn main() { println([1].all(R{}.any(fn () bool { return it == 99 }) && it == 1)) }
`, "top", "main.v:1: __global top = 99\nmain.v:4: fn main() { println([1].all(R{}.any(fn () bool { return top == 99 }) && it == 1)) }"},
		{"constant called as a flag", `
-- main.v --
const little_endian| = 1
fn main() {
	$if little_endian { println(little_endian) }
}
`, "little", "main.v:1: const little = 1\nmain.v:3: \t$if little_endian { println(little) }"},
		{"type whose name is asked for", `
-- page/page.v --
module page
pub struct Raw| {}
fn a[T](x T) bool { return typeof(x).name == 'page.Raw' }
fn b[T]() bool { return T.name in ['page.Raw', 'Raw', 'draw.Raw'] }
fn c() string { return 'page.Raw' }
`, "Html", "page.v:2: pub struct Html {}\n? page.v:3\n? page.v:4"},
		{"method that lists have too in generic code", `
-- main.v --
struct Cache {}
fn (c Cache) clear|() {}
fn reset[T](mut x T) {
	$if T.unaliased_typ is $map || T is $array_dynamic {
		x.clear()
	} $else {
		x.clear()
	}
}
`, "empty", "main.v:2: fn (c Cache) empty() {}\n? main.v:7"},
		{"method of an alias of a list in generic code", `
-- main.v --
type Names = []string
fn (n Names) wipe|() {}
fn reset[T](mut x T) {
	$if T.unaliased_typ is $array_dynamic {
		x.wipe()
	}
}
`, "empty", "main.v:2: fn (n Names) empty() {}\n? main.v:5"},
		{"method for some values of a type", `
-- main_test.v --
struct List[T] {}
fn (l List[T]) first|() string { return 'any' }
fn (l List[int]) first() string { return 'int' }
fn test_int() { assert List[int]{}.first() == 'int' }
`, "head", "main_test.v:2: fn (l List[T]) head() string { return 'any' }\nmain_test.v:3: fn (l List[int]) head() string { return 'int' }\nmain_test.v:4: fn test_int() { assert List[int]{}.head() == 'int' }"},
		{"field of a global called like its module", `
-- a/a.v --
module a
struct R { value| int }
__global a = R{ value: 7 }
const value = 42
fn f() int { return a.value + value }
`, "n", "a.v:2: struct R { n int }\na.v:3: __global a = R{ n: 7 }\na.v:5: fn f() int { return a.n + value }"},
		{"field of the variants of a sum type inside of another", `
-- main.v --
type Any = Left | Right
type Left = A | B
type Right = C | D
struct A { x int }
struct B { x int }
struct C { x| int }
struct D { x int }
fn f(a Any) int { return a.x }
`, "y", "main.v:4: struct A { y int }\nmain.v:5: struct B { y int }\nmain.v:6: struct C { y int }\nmain.v:7: struct D { y int }\nmain.v:8: fn f(a Any) int { return a.y }"},
		{"field of a variant next to a sum type", `
-- main.v --
type Any = C | Left
type Left = A | B
struct A { x int }
struct B { x int }
struct C { x| int }
fn f(a Any) int { return a.x }
`, "y", "main.v:3: struct A { y int }\nmain.v:4: struct B { y int }\nmain.v:5: struct C { y int }\nmain.v:6: fn f(a Any) int { return a.y }"},
		{"field of a variant next to the sum type that reads it", `
-- main.v --
type Any = C | Left
type Left = A | B
struct A { x| int }
struct B { x int }
struct C { x int }
fn f(a Any) {
	assert a is Left
	assert a.x == 0
}
`, "y", "main.v:3: struct A { y int }\nmain.v:4: struct B { y int }\nmain.v:8: \tassert a.y == 0"},
		{"field of two of the three variants of what is in an array", `
-- main.v --
type Shape = Circle | Ring | Square
struct Circle { radius| int }
struct Ring { radius int }
struct Square { side int }
fn f(shapes []Shape) { println(shapes[0].radius) }
`, "width", "main.v:2: struct Circle { width int }\n? main.v:5"},
		{"method after a field of several variants", `
-- main.v --
type Kind = List | Maybe | Struct
struct Item {}
fn (i Item) id|() int { return 1 }
struct List { elem Item }
struct Maybe { elem Item }
struct Struct {}
fn f(k Kind) int {
	return match k {
		List, Maybe { k.elem.id() }
		else { 0 }
	}
}
`, "number", "main.v:3: fn (i Item) number() int { return 1 }\nmain.v:9: \t\tList, Maybe { k.elem.number() }"},
		{"variable of a template whose path is made of others", `
-- main.v --
import os
const dir = 'pages'
const file = dir + os.path_separator + 'hi.txt'
fn hi() string {
	value| := 'hi'
	path := os.join_path(dir, ('ho.txt'))
	return $tmpl(file) + $tmpl(path)
}
-- pages/hi.txt --
@value
-- pages/ho.txt --
@value
`, "text", "main.v:5: \ttext := 'hi'\n? hi.txt:1\n? ho.txt:1"},
		{"function called as one that the compiler of V calls itself", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/os/os.v --
module os
pub fn quoted|(s string) string { return s }
-- vlib/v/builder/cc.v --
module builder
import os
fn cc(file string) string { return 'cc ${os.quoted(file)}' }
`, "escaped", "cc.v:3: fn cc(file string) string { return 'cc ${os.escaped(file)}' }\nos.v:2: pub fn escaped(s string) string { return s }"},
		{"constant in a condition for the compiler", `
-- main.v --
const quiet| = true
fn main() {
	$if !quiet { println('hi') }
}
`, "silent", "main.v:1: const silent = true\nmain.v:3: \t$if !silent { println('hi') }"},
		{"method of a C struct that another module has for pointers", `
-- left/left.v --
module left
pub struct C.Counter { value int }
pub fn make() C.Counter { return C.Counter{} }
pub fn (c C.Counter) hex|() string { return 'value' }
-- right/right.v --
module right
pub struct C.Counter { value int }
pub fn (c &C.Counter) hex() string { return 'pointer' }
-- main.v --
import left
import right
fn main() {
	value := left.make()
	println((&value).hex())
	println(value.hex())
}
`, "base", "left.v:4: pub fn (c C.Counter) base() string { return 'value' }\nmain.v:6: \tprintln(value.base())"},
		{"method that a generic alias of an array has too", `
-- vlib/builtin/array.v --
module builtin
pub struct array { len int }
pub fn (a array) reset() {}
-- main.v --
interface Hash { sum() int reset() }
struct Digest {}
fn (d Digest) sum() int { return 1 }
fn (d Digest) reset|() {}
type Values[T] = []T
`, "clear", "main.v:1: interface Hash { sum() int clear() }\nmain.v:4: fn (d Digest) clear() {}"},
		{"method called by a text", `
-- main.v --
struct Page {}
fn (p Page) show|() string { return 'show' }
fn main() {
	name := 'show'
	println(Page{}.$name())
}
fn other() { println('show') }
`, "draw", "main.v:2: fn (p Page) draw() string { return 'show' }\n? main.v:4"},
		{"method with the name of a type", `
-- main.v --
struct Any { value int }
fn (a Any) bool|() bool { return a.value == 1 }
struct Decoder {}
fn (d Decoder) decode[T](value T) bool { return bool(value) }
`, "truth", "main.v:2: fn (a Any) truth() bool { return a.value == 1 }"},
		{"function that only JavaScript has", `
-- hl/hl.v --
module hl
pub fn ready() {}
-- hl/hl.js.v --
module hl
pub fn log|() {}
-- main.v --
import hl
fn main() { hl.log() }
`, "show", "hl.js.v:2: pub fn show() {}\n? main.v:2"},
		{"function only for the other platforms", `
-- hl/hl_default.c.v --
module hl
pub fn log|() {}
-- hl/hl_nix.c.v --
module hl
pub fn ready() {}
-- hl/hl_windows.c.v --
module hl
pub fn ready() {}
-- main.v --
import hl
fn main() { hl.log() }
`, "show", "hl_default.c.v:2: pub fn show() {}\n? main.v:2"},
		{"function of a type that generic code calls", `
-- main.v --
struct Point {}
fn Point.parse|(s string) Point { return Point{} }
fn read[T](s string) T { return T.parse(s) }
fn main() { read[Point]('') }
`, "load", "main.v:2: fn Point.load(s string) Point { return Point{} }\n? main.v:3"},
		{"field with which the ORM relates a struct", `
-- main.v --
struct Parent {
	kids []Child @[fkey: 'parent_id']
	pets []Pet   @[fkey: 'parent_id']
}
struct Child { parent_id| int }
struct Pet { parent_id int }
`, "owner_id", "main.v:5: struct Child { owner_id int }\n? main.v:2"},
		{"struct that the ORM relates", `
-- main.v --
struct Team| { id int }
struct Player { team_id int @[references: 'Team(id)'] }
`, "Club", "main.v:1: struct Club { id int }\n? main.v:2"},
		{"names in the conditions of a dynamic select", `
-- main.v --
struct User { name| string }
struct Request { wanted ?string }
fn find(db int, req Request) {
	where := {
		if x := req.wanted { name == x }
	}
	rows := sql db { dynamic select from User where where }!
}
`, "nick", "main.v:1: struct User { nick string }\nmain.v:5: \t\tif x := req.wanted { nick == x }" + column("name", "User")},
		{"value of an enum that a text names", `
-- main.v --
enum Color { red| green }
fn main() { println(Color.from('red') or { Color.green } == .red) }
fn say() string { return 'red' }
`, "pink", "main.v:1: enum Color { pink green }\nmain.v:2: fn main() { println(Color.from('red') or { Color.green } == .pink) }\n? main.v:2"},
		{"field that a $for looks for", `
-- main.v --
struct Point { name| string }
fn has[T]() bool {
	$for f in T.fields {
		if f.name == 'name' { return true }
	}
	return false
}
fn main() { println(has[Point]()) }
`, "label", "main.v:1: struct Point { label string }\n? main.v:4"},
		{"field with the name of an attribute", `
-- main.v --
struct Point { name| string }
fn attr[T](attrs map[string]string) string {
	mut out := ''
	$for f in T.fields {
		if f.name in ['x', 'name'] || 'name' != f.name { out += attrs['name'] }
		match f.name {
			'name', 'y' { out += 'name' }
			else {}
		}
	}
	return out
}
fn main() { println(attr[Point]({'name': 'a'})) }
`, "label", "main.v:1: struct Point { label string }\n? main.v:5\n? main.v:5\n? main.v:7"},
		{"field with the name of a value", `
-- main.v --
enum Color { red green }
struct Paint { red| int }
fn main() { println(Color.from('red')!) }
`, "pink", "main.v:2: struct Paint { pink int }"},
		{"page of veb that has the address of its name", `
-- v.mod --
Module {}
-- main.v --
import veb
struct App {}
struct Context { veb.Context }
fn (mut a App) index|() veb.Result { return ctx.text('hi') }
@['/me']
fn (mut a App) user() veb.Result { return ctx.text(veb.url_for[App]('index') or { '' }) }
-- veb/veb.v --
module veb
pub struct Result {}
pub struct Context {}
pub fn (mut c Context) text(s string) Result { return Result{} }
pub fn url_for[A](handler string) ?string { return none }
`, "home", "main.v:4: fn (mut a App) home() veb.Result { return ctx.text('hi') }\n? main.v:6\n! veb takes the address of this page from its name: `/` is now `/home`."},
		{"page of veb with an address", `
-- v.mod --
Module {}
-- main.v --
import veb
struct App {}
struct Context { veb.Context }
@['/me'; get]
fn (mut a App) user|() veb.Result { return ctx.text('hi') }
-- veb/veb.v --
module veb
pub struct Result {}
pub struct Context {}
pub fn (mut c Context) text(s string) Result { return Result{} }
`, "account", "main.v:5: fn (mut a App) account() veb.Result { return ctx.text('hi') }"},
		{"method of an alias of a C struct", `
-- main.v --
struct C.Counter { value int }
type Counter = C.Counter
fn (c Counter) read|() int { return c.value }
fn main() {
	read := Counter{}.read
	println(read())
}
`, "get", "main.v:3: fn (c Counter) get() int { return c.value }\nmain.v:5: \tread := Counter{}.get"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			s, root, path, off := marked(t, tt.src)
			r, err := ide.Rename(context.Background(), s, []string{root}, path, off, tt.to)
			if err != nil {
				if !strings.Contains(err.Error(), tt.want) {
					t.Errorf("got the error %v\nwant %s", err, tt.want)
				}
				return
			}
			var got []string
			for f, edits := range r.Edits {
				src := f.Text()
				for _, e := range slices.Backward(edits) {
					src = src[:e.Span.P] + e.New + src[e.Span.E:]
				}
				was := strings.Split(f.Text(), "\n")
				for i, line := range strings.Split(src, "\n") {
					if line != was[i] {
						got = append(got, fmt.Sprintf("%s:%d: %s", filepath.Base(f.Path), i+1, line))
					}
				}
			}
			slices.Sort(got)
			for _, d := range r.Doubts {
				line, _ := d.File.Lines().Position(d.Span.Pos())
				got = append(got, fmt.Sprintf("? %s:%d", filepath.Base(d.File.Path), line+1))
			}
			for _, n := range r.Notes {
				got = append(got, "! "+n)
			}
			if s := strings.Join(got, "\n"); s != tt.want {
				t.Errorf("got\n%s\nwant\n%s", s, tt.want)
			}
		})
	}
}

// TestStays asks for a new name for what the cursor marks, which has to go on with its own.
// The reason is known before there is a new one.
func TestStays(t *testing.T) {
	for _, tt := range []struct{ name, src, why string }{
		{"field of a C struct", "\n-- main.v --\nstruct C.tm { tm_sec| int }\nfn main() { println(C.tm{}.tm_sec) }\n", "is a name of C"},
		{"field of a struct without a name in one of C", `
-- main.v --
struct C.Deep { inner struct { size| int } }
fn f(d C.Deep) int { return d.inner.size }
`, "`size` is a name of C"},
		{"field of an interface that a list is used as", `
-- main.v --
interface Sized { len| int }
fn main() { println(Sized([1]).len) }
`, "goes with the one of `builtin.array`, and `len` is declared outside of this project"},
		{"field of an interface that a map is used as", `
-- main.v --
interface Sized { len| int }
fn main() { println(Sized({'a': 1}).len) }
`, "goes with the one of `builtin.map`, and `len` is provided by the language"},
		{"method of an interface that a type of a module is used as elsewhere", `
-- main.v --
interface Sink {
mut:
	write_string|(s string)
}
fn end(mut s Sink) {}
fn main() {}
-- more.v --
import strings
fn done() {
	mut b := strings.new_builder(1)
	end(mut b)
}
`, "goes with the one of `strings.Builder`, and `write_string` is declared outside of this project"},
		{"error outside of the project", `
-- main.v --
struct NotFound {}
fn (e NotFound) msg|() string { return 'not found' }
fn (e NotFound) code() int { return 404 }
`, "goes with the one of `builtin.IError`, and `msg` is declared outside of this project"},
		{"method that the compiler looks for", `
-- vlib/builtin/array.v --
module builtin
pub struct array {}
pub fn (a array) filter|() array { return a }
-- vlib/v/checker/checker.v --
module checker
fn special(typ string, name string) bool { return typ == 'array' && name in ['map', 'filter'] }
`, "the compiler of V looks for `filter` by its name, in checker.v:2"},
		{"type that the compiler writes in C", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/time/time.v --
module time
pub struct Time| {}
-- vlib/v/gen/gen.v --
module gen
const now = 'time__Time now;'
`, "the compiler of V looks for `Time` by its name, in gen.v:2"},
		{"field that the compiler reads from a global", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/builtin/closure/closure.v --
module closure
struct Closure { get_data| fn () voidptr }
__global g_closure = Closure{}
-- vlib/v/gen/gen.v --
module gen
const call = 'ctx = closure__g_closure.get_data();'
`, "the compiler of V looks for `get_data` by its name, in gen.v:2"},
		{"field that the compiler reads through a pointer", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/sync/channels.v --
module sync
pub struct Channel { cap| u32 }
-- vlib/v/gen/gen.v --
module gen
fn gen(known []string) string { return if 'sync.Channel' in known { 'int__str(ch->cap)' } else { '' } }
`, "the compiler of V looks for `cap` by its name, in gen.v:2"},
		{"method of a number that the compiler calls", `
-- vlib/builtin/int.v --
module builtin
pub fn (n u128) str_base|(base int) string { return '' }
-- vlib/v/gen/gen.v --
module gen
const call = 'u128__str_base(n, 16)'
`, "the compiler of V looks for `str_base` by its name, in gen.v:2"},
		{"field that the compiler reads from a variable", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/strconv/strconv.v --
module strconv
pub struct Dec64 { m| u64 }
-- vlib/v/gen/gen.v --
module gen
fn gen() []string { return ['strconv__Dec64 d = decimal(mant);', 'u64 m = d.m;'] }
`, "the compiler of V looks for `m` by its name, in gen.v:2"},
		{"method that the compiler puts after its type", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/orm/orm.v --
module orm
pub struct Builder {}
pub fn (b Builder) query|() int { return 1 }
-- vlib/v/transform/orm.v --
module transform
fn call(method string) string { return 'orm.Builder.${method}' }
fn all() string {
	return call('query')
}
`, "the compiler of V looks for `query` by its name, in orm.v:4"},
		{"method that the compiler puts after its type from a field", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/orm/orm.v --
module orm
pub struct Builder {}
pub fn (b Builder) sum|() int { return 1 }
-- vlib/v/transform/orm.v --
module transform
struct Query { kind string }
fn call(method string) string { return 'orm.Builder.${method}' }
fn kind_of(word string) string { return if word in ['sum', 'avg'] { word } else { '' } }
fn all(word string) string {
	kind := kind_of(word)
	q := Query{ kind: kind }
	return call(q.kind)
}
`, "the compiler of V looks for `sum` by its name, in orm.v:4"},
		{"method that the compiler puts after its type from a variable", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/orm/orm.v --
module orm
pub struct Builder {}
pub fn (b Builder) insert|() int { return 1 }
-- vlib/v/transform/orm.v --
module transform
fn call(method string) string { return 'orm.Builder.${method}' }
fn all(many bool) string {
	name := if many {
		'insert_many'
	} else {
		'insert'
	}
	return call(name)
}
`, "the compiler of V looks for `insert` by its name, in orm.v:7"},
		{"function that the compiler puts after its module", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/orm/orm.v --
module orm
pub fn create|[T]() int { return 1 }
-- vlib/v/transform/orm.v --
module transform
fn call(helper string) string { return 'orm.${helper}_T_int' }
fn all() string { return call('create') }
`, "the compiler of V looks for `create` by its name, in orm.v:3"},
		{"method that a list has in the same branch", `
-- main.v --
type Some = []int | Match
struct Match {}
fn (m Match) any|(x bool) bool { return x }
fn f(s Some, x bool) bool {
	return match s {
		[]int, Match { s.any(x) }
	}
}
`, "`any` goes with the one of `builtin.array`, and"},
		{"method that destroys a value", `
-- main.v --
struct Signal { done chan int }
fn (mut s Signal) drop|() { s.done <- 1 }
`, "`drop` has a meaning of its own"},
		{"constant that the compiler works out", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/os/os.v --
module os
pub const path_separator| = '/'
-- vlib/v/parser/parser.v --
module parser
fn value(base string, name string) string { return if base == 'os' && name == 'path_separator' { '/' } else { '' } }
`, "the compiler of V looks for `path_separator` by its name, in parser.v:2"},
		{"function that the compiler calls in templates", `
-- vlib/builtin/builtin.v --
module builtin
-- vlib/veb/escape.v --
module veb
pub fn filter|(s string) string { return s }
-- vlib/v/parser/tmpl.v --
module parser
const before = '\${veb.filter('
`, "the compiler of V looks for `filter` by its name, in tmpl.v:2"},
		{"error that the compiler looks for", `
-- main.v --
struct NotFound {}
fn (e NotFound) msg|() string { return 'not found' }
-- vlib/builtin/builtin.v --
module builtin
pub interface IError { msg() string }
-- vlib/v/gen/gen.v --
module gen
const method = 'IError.msg'
`, "goes with the one of `builtin.IError`, and the compiler of V looks for `msg`"},
		{"method with a template", `
-- main.v --
import veb
struct App {}
fn (mut a App) about|() veb.Result { return $veb.html() }
-- templates/about.html --
<p>About</p>
-- veb/veb.v --
module veb
pub struct Result {}
`, "`about` is also the name of its template, about.html"},
		{"field of an attribute in a condition for the compiler", `
-- main.v --
@[attribute]
struct Label { name| string }
@[Label('big')]
struct Box {}
fn main() {
	$for attr in Box.attributes {
		$if attr is Label {
			$if attr.name == 'big' { println(attr.name) }
		}
	}
}
`, "a `$if` can only ask for the `name`, `arg`, `has_arg`, `kind` of an attribute, as in main.v:8"},
		{"context of a web application", `
-- main.v --
import veb
struct App {}
struct Context| { veb.Context }
fn (mut a App) index() veb.Result { return ctx.text('hi') }
-- veb/veb.v --
module veb
pub struct Result {}
pub struct Context {}
pub fn (c Context) text(s string) Result { return Result{} }
`, "`Context` has a meaning of its own"},
		{"page of veb", `
-- main.v --
import veb
struct Context { veb.Context }
fn (mut c Context) html|(s string) veb.Result { return veb.Result{} }
-- veb/veb.v --
module veb
pub struct Result {}
pub struct Context {}
`, "`html` has a meaning of its own"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			s, root, path, off := marked(t, tt.src)
			_, _, before := ide.Renameable(context.Background(), s, []string{root}, path, off)
			_, err := ide.Rename(context.Background(), s, []string{root}, path, off, "other")
			if before == nil || !strings.Contains(before.Error(), tt.why) {
				t.Errorf("got the error %v\nwant %s", before, tt.why)
			}
			if err == nil || before != nil && err.Error() != before.Error() {
				t.Errorf("the rename says %v", err)
			}
			// Without time to look at the project the name can be taken for a good one.
			over, cancel := context.WithCancel(context.Background())
			cancel()
			span, name, early := ide.Renameable(over, s, []string{root}, path, off)
			project := strings.Contains(tt.why, "goes with the one of") || strings.Contains(tt.why, "looks for") || strings.Contains(tt.why, "of an attribute")
			if early == nil && (!project || name == "" || span.Text(s.File(path).Text()) != name) || early != nil && early.Error() != before.Error() {
				t.Errorf("without time it says %q, %v", name, early)
			}
		})
	}
}

// TestReferencesFromDeclaration asks from the declaration for what other files can use
// although it does not say that it is public.
func TestReferencesFromDeclaration(t *testing.T) {
	for _, tt := range []struct {
		name, src string
		n         int
	}{
		{"C function", `
-- main.v --
import lib
fn main() { C.getpid() }
-- lib/lib.v --
module lib
fn C.getpid|() int
pub fn id() int { return C.getpid() }
`, 3},
		{"function of builtin for another system", `
-- vlib/builtin/env.v --
module builtin
fn find|(key string) string { return key }
-- vlib/builtin/bare/env.v --
module builtin
fn get(key string) string { return find(key) }
-- vlib/os/env.v --
module os
fn find(key string) string { return key }
`, 2},
		{"code that a test reads", `
-- lib/lib.v --
module lib
pub fn id|() int { return 1 }
-- lib/testdata/a.v --
import lib
fn main() { lib.id() }
`, 2},
		{"field that a branch for several variants reads", `
-- main.v --
type Kind = List | Maybe
struct List { elem| int }
struct Maybe { elem int }
fn f(k Kind) int { return match k { List, Maybe { k.elem } } }
`, 2},
	} {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			s, root, path, off := marked(t, tt.src)
			if got := ide.References(context.Background(), s, []string{root}, path, off); len(got) != tt.n {
				t.Errorf("got %d references, want %d", len(got), tt.n)
			}
		})
	}
}
