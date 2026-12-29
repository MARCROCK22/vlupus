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
`, "U", "main.v:2: fn (b Box[U]) get(other []U) U { return U(b.item) }"},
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
`, "y", "main.v:1: struct A { y int }\n? main.v:7"},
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
		{"sql field", `
-- main.v --
struct Person { age| int }
fn find(db int) {
	rows := sql db { select from Person where age > 3 }!
	println(rows)
}
`, "years", "main.v:1: struct Person { years int }\nmain.v:3: \trows := sql db { select from Person where years > 3 }!"},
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
`, "years", "main.v:1: struct Person { years int }\nmain.v:4: \trows := sql db { select from Person where years > age order by years }!\nmain.v:5: \tsql db { update Person set years = years + 1 where years == 1 }!"},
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
`, "years", "main.v:1: struct Person { years int }\nmain.v:3: \trows := sql db { select from Person where years > years }!"},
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
	} {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			var name, src string
			off := -1
			for _, f := range vtest.Split(tt.src) {
				for i := range f.Text {
					if f.Text[i] == '|' && f.Text[i-1] != ' ' {
						name, off = f.Name, i
						f.Text = f.Text[:i] + f.Text[i+1:]
						break
					}
				}
				src += "-- " + f.Name + " --\n" + f.Text
			}
			root := vtest.Write(t, src)
			path := filepath.Join(root, filepath.FromSlash(name))
			r, err := ide.Rename(context.Background(), cache.New(vtest.Config()), []string{root}, path, off, tt.to)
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
