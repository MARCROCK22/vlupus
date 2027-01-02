package sema_test

import (
	"fmt"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"strings"
	"testing"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestCycles checks types that contain each other, which code can do for a moment
// while it is being written. It must neither crash nor take long.
func TestCycles(t *testing.T) {
	var b strings.Builder
	b.WriteString(`module main

struct Aa {
	Bb
}

struct Bb {
	Aa
	x int
}

type Loop = Loop
type Ping = Pong
type Pong = Ping
type Sum = Sum | int
type Tree = Node | int

struct Node {
	Tree
}

interface Ii {
	Jj
	run()
}

interface Jj {
	Ii
}

interface Link {
	next() Link
	other(l Link) Chain
}

interface Chain {
	next() Chain
	link() Link
}

struct Ring {}

fn (r Ring) next() Ring { return r }
fn (r Ring) other(l Link) Rope { return Rope{} }

struct Rope {}

fn (r Rope) next() Rope { return r }
fn (r Rope) link() Ring { return Ring{} }

fn joined(l Link) Chain { return Rope{} }

struct Gen[T] {
	Gen[Gen[T]]
	v T
}

const one = two
const two = one

fn use(i Ii, n int) {}

fn main() {
	a := Aa{}
	println(a.x + a.y)
	mut l := Loop(1)
	println(l.z)
	p := Ping(1)
	println(p.z)
	s := Sum(1)
	println(s.z)
	t := Tree(1)
	println(t.z)
	if s is Aa {
		println(s.q)
	}
	match t {
		Node { println(t.z) }
	}
	g := Gen[int]{}
	println(g.z)
	use(a, one)
	use(l, two)
	use(g, g)
	l = p
	l = t
	println(a == a)
}
`)
	// Twenty sum types and structs, each made of all the others.
	const n = 20
	for i := range n {
		var sums, embeds []string
		for j := range n {
			if j != i {
				sums = append(sums, fmt.Sprintf("Many%d", j))
				embeds = append(embeds, fmt.Sprintf("\tEmb%d", j))
			}
		}
		fmt.Fprintf(&b, "type Many%d = %s\n", i, strings.Join(sums, " | "))
		fmt.Fprintf(&b, "struct Emb%d {\n%s\n}\n", i, strings.Join(embeds, "\n"))
	}
	b.WriteString("fn many(m Many0, e Emb0) {\n\tprintln(m.z)\n\tprintln(e.z)\n\tuse(m, e)\n\tif m is Aa {}\n\tmatch m { Aa {} }\n\tmut q := m\n\tq = 1\n\tq = 'a'\n\tq = e\n\tmany(e, m)\n}\n")
	dir := vtest.Write(t, "-- a.v --\n"+b.String())
	s := cache.New(vtest.Config())
	path := filepath.Join(dir, "a.v")
	start := time.Now()
	in := s.Check(path)
	if in == nil {
		t.Fatal("not checked")
	}
	if took := time.Since(start); took > time.Second {
		t.Errorf("checking took %v", took)
	}
	asked := map[*sema.Object]bool{}
	for d := range in.All() {
		if d.Obj != nil && d.Obj.Kind.IsType() {
			if asked[d.Obj] {
				continue
			}
			asked[d.Obj] = true
			in.World.Members(in.Pkg, in.Unit, in.World.TypeOf(d.Obj))
			for u := range in.All() {
				if u.Def && u.Obj != nil && u.Obj.Kind == sema.InterfaceObj {
					in.World.Implements(in.Pkg, d.Obj, u.Obj)
				}
			}
		} else if d.Type != nil {
			in.World.Members(in.Pkg, in.Unit, d.Type)
		}
	}
}

// TestNamesItself has declarations that ask what they are to tell what they are: that is what
// there is after typing a dot in one.
func TestNamesItself(t *testing.T) {
	for _, src := range []string{
		"type Expr = []Expr. | int",
		"type Expr = Expr.x | int",
		"type Expr = ?Expr.x",
		"type Expr = []Expr.x",
		"type Expr = fn (Expr.a) Expr.b",
		"type Aa = map[string]Bb.c\ntype Bb = []Aa.d | int",
		"type Shape = Circle(Shape.Circle) | Square\n\nfn f(s Shape) {\n\tif s is Shape.Circle {\n\t\tprintln(s)\n\t}\n}",
		"struct Node {\n\tnext []Node.x\n}",
		"interface Reader {\n\tnext Reader.x\n\tread(r Reader.y) Reader.z\n}",
		"enum Color {\n\tred = Color.green\n\tgreen = Color.red\n}",
		"struct User {\n\tUser\n\tname string\n}\n\nfn f(db int) {\n\tx := sql db { select from User where nam == 1 }!\n\tprintln(x)\n}",
		"struct User {\n\tBase\n}\n\nstruct Base {\n\tUser\n\tname string\n}\n\nfn f(db int) {\n\tx := sql db { select from User where nam == 1 }!\n\tprintln(x)\n}",
	} {
		dir := vtest.Write(t, "-- main.v --\nmodule main\n\n"+src+"\n")
		s := cache.New(vtest.Config())
		if in := s.Check(filepath.Join(dir, "main.v")); in == nil {
			t.Errorf("not checked:\n%s", src)
		} else {
			in.Diags()
		}
	}
}

// TestNamesItselfInside has types that are lists, pointers and so on of themselves: following
// what is inside of them must end.
func TestNamesItselfInside(t *testing.T) {
	for _, of := range []string{"&%s", "[]%s", "[2]%s", "map[string]%s", "?%s", "!%s", "chan %s", "fn () %s", "fn () []%s", "fn (%s)"} {
		src := "type Aa = " + fmt.Sprintf(of, "Aa") + "\ntype Bb = " + fmt.Sprintf(of, "Bb") + `

interface Ii {
	f(x Aa) Aa
}

struct Ss {}

fn (s Ss) f(x Bb) Bb {
	return x
}

fn use(mut a Aa, b Bb) {
	println(a.x)
	println(a.str())
	for x in a {
		println(x)
	}
	match a {
		Bb {}
		else {}
	}
	if a is int {}
	c := a as int
	a << [nothing]
	a = b
}
`
		dir := vtest.Write(t, "-- main.v --\nmodule main\n\n"+src)
		in := cache.New(vtest.Config()).Check(filepath.Join(dir, "main.v"))
		in.Diags()
		w, a, b := in.World, in.World.TypeOf(in.Pkg.Lookup("Aa")), in.World.TypeOf(in.Pkg.Lookup("Bb"))
		w.Implements(in.Pkg, in.Pkg.Lookup("Ss"), in.Pkg.Lookup("Ii"))
		w.Fits(in.Pkg, a, b)
		w.Members(in.Pkg, in.Unit, a)
	}
}

// TestTypesOfThemselves uses such types in all the ways that there are: none can go on for ever.
func TestTypesOfThemselves(t *testing.T) {
	uses := strings.Split(strings.TrimSpace(`
x := Aa(b); println(x)
x := Bb(a); println(x)
x := []Aa(b); println(x)
x := [Aa(b), a]; println(x)
x := {'a': a, 'b': b}; println(x)
x := &a; println(*x == a)
x := &Aa(b); println(x)
x := &Aa(&b); println(x)
x := unsafe { &Aa(voidptr(&b)) }; println(x)
x := ?Aa(a); println(x or { b })
x := ?Aa(b); if y := x { println(y) }
x := a as Bb; println(x)
x := (a); println(x == b)
x := a == b; println(x)
x := a[0]; println(x)
x := a[0][0][0]; println(x)
x := a['a']; println(x)
x := a[0..1]; println(x)
x := a or { b }; println(x)
x := a + b; println(x)
x := *a; println(x)
x := **a; println(x)
x := <-a; println(x)
x := a(b); println(x)
x := a()()(); println(x)
x := a?; println(x)
x := a in b; println(x)
x := [a] in [b]; println(x)
x := if n > 1 { a } else { b }; println(x)
x := match n { 1 { a } else { b } }; println(x)
x := if n > 1 { &a } else { &b }; println(x)
x := if n > 1 { a } else { none }; println(x)
x := fn [a] () Aa { return a }; println(x())
x := [1, 2].map(a); println(x)
x := [1, 2].map(fn [b] (i int) Aa { return b }); println(x)
x := a.map(it); println(x)
x := a.filter(it == b); println(x)
x := a.clone(); println(x)
x := a.len; println(x)
x := []Aa{len: 2, init: b}; println(x)
x := [2]Aa{init: b}; println(x)
x := map[string]Aa{}; println(x['a'] == b)
x := chan Aa{cap: 1}; x <- b
x := Ss{a}; println(x.a == b)
x := Ss{a: b}; println(x)
x := Gg[Aa]{b}; println(x)
x := Gg{b}; println(x.item == a)
x := Su(a); println(x is Aa)
x := Su(b); match x { Aa { println(x) } else {} }
x := Ii(a); println(x)
x := Ii(Ss{b}); println(x)
x := gg(a); println(x == b)
x := gg[Aa](b); println(x)
x := dump(a); println(x == b)
x := '${a} ${b}'; println(x)
x := typeof(a).name; println(x)
x := sizeof(a) + sizeof(Aa); println(x)
x, y := a, b; println(x == y)
x := [a, b]!; println(x)
shared x := a; lock x { println(x) }
mut x := a; x = b; println(x)
mut x := [a]; x << b; println(x)
mut x := [a]; x << [b]; println(x)
mut x := [[a]]; x << [b]; println(x)
mut x := Su(a); x = b; println(x)
mut x := Ss{a}; x.a = b; println(x)
a = b
a = [b]
a = &b
a = {'a': b}
a = none
a << b
a << [b]
a[0] = b
a['a'] = b
a <- b
a++
for x in a { println(x) }
for i, x in a { println(x == b) }
for mut x in a { x = b }
for x in a { for y in x { for z in y { println(z) } } }
if a is Bb { println(a) }
if a != none { println(a) }
if x := a { println(x == b) }
match a { b { println(1) } else { println(2) } }
assert a == b
defer { println(a) }
spawn println(a)
take(a)
take(b)
take(&a)
take([a])
change(mut a)
several(a, b)
several(...a)
dump(b)
_ = give(a)
_ = give(b) or { a }
println(a)
println([a])
println(a.x)
println(a.str())
println(a.hex())
println(b.a.b)
$for f in Aa.fields { println(f.name) }
$if Aa is $array { println(1) }
unsafe { free(a) }
sql a { select from Aa }!
return`), "\n")
	for _, of := range []string{"&%s", "[]%s", "[2]%s", "map[string]%s", "?%s", "chan %s", "fn () %s", "fn (%s)", "[]?%s", "?[]%s", "&[]%s", "[]&%s", "[][2]%s",
		"map[string][]%s", "map[string]?%s", "[]%s | int", "?%s | int", "&%s | int", "thread %s"} {
		for _, to := range []string{of, "[]%s", "map[string]%s", "?%s", "&%s", "[2]%s"} {
			b := &strings.Builder{}
			fmt.Fprintf(b, "module main\n\ntype Aa = "+of+"\ntype Bb = "+to+"\ntype Su = Aa | Bb | int\n", "Aa", "Bb")
			b.WriteString("\ninterface Ii {\n\ta Aa\n}\n\nstruct Ss {\nmut:\n\ta Aa\n}\n\nstruct Gg[T] {\n\titem T\n}\n\nfn gg[T](x T) T {\n\tmut y := x\n\ty = T(x)\n\tprintln('${y} ${x}')\n\treturn y\n}\n" +
				"\nfn take(a Aa) {}\n\nfn change(mut a Aa) {}\n\nfn several(a ...Aa) {}\n\nfn give(a Aa) !Aa {\n\treturn a\n}\n\nconst ca = Aa(cb)\nconst cb = Bb(ca)\n")
			for i, use := range uses {
				fmt.Fprintf(b, "\nfn use%d(mut a Aa, b Bb, n int) {\n\t%s\n}\n", i, strings.ReplaceAll(use, "; ", "\n\t"))
			}
			path, done := filepath.Join(vtest.Write(t, "-- main.v --\n"+b.String()), "main.v"), make(chan bool)
			go func() {
				in := cache.New(vtest.Config()).Check(path)
				in.Diags()
				for _, e := range in.Unit.File.Errors() { // nothing is looked at then
					t.Errorf("%s for %s and %s", e.Msg, of, to)
				}
				close(done)
			}()
			select {
			case <-done:
			case <-time.After(20 * time.Second):
				stacks := make([]byte, 1<<20)
				t.Fatalf("it does not end for\n%s\n%s", b, stacks[:runtime.Stack(stacks, true)])
			}
		}
	}
}

// TestUnknownConstants has constants of which nothing is known, each made of the one before
// twice: they must not be read again for each way there is to them.
func TestUnknownConstants(t *testing.T) {
	var b strings.Builder
	for i := 60; i > 0; i-- {
		fmt.Fprintf(&b, "const a%d = a%d + a%d\n", i, i-1, i-1)
	}
	dir := vtest.Write(t, "-- main.v --\nmodule main\n\n"+b.String()+"const a0 = nothing()\n\nfn main() {\n\tprintln(a60)\n}\n")
	start := time.Now()
	cache.New(vtest.Config()).Check(filepath.Join(dir, "main.v")).Diags()
	if took := time.Since(start); took > time.Second {
		t.Errorf("checking took %v", took)
	}
}

// TestEnumsOfEachOther has enums whose values are made of those of others, up to of themselves.
func TestEnumsOfEachOther(t *testing.T) {
	var b strings.Builder
	for i := range 60 { // each one asks for the next twice, and the last for the first
		fmt.Fprintf(&b, "enum E%d {\n\ta = int(E%d.a) + int(E%d.a)\n\tb = 7\n}\n\n", i, (i+1)%60, (i+1)%60)
	}
	dir := vtest.Write(t, `-- main.v --
module main

enum One {
	a = 1
	b = int(Two.y)
	c
}

enum Two {
	x = 5
	y = int(One.a) + 2
}

`+b.String())
	in := cache.New(vtest.Config()).Check(filepath.Join(dir, "main.v"))
	for _, x := range []struct {
		enum  string
		value int
		want  int64
		known bool
	}{
		{"Two", 1, 3, true}, {"One", 1, 3, true}, {"One", 2, 4, true}, {"Two", 1, 3, true},
		{"E0", 0, 0, false}, {"E0", 1, 7, true}, {"E59", 0, 0, false}, {"E30", 1, 7, true},
	} {
		o := in.World.MembersOf(in.Pkg.Lookup(x.enum))[x.value]
		n, _, ok := in.World.Number(o)
		if ok != x.known || ok && n != x.want {
			t.Errorf("%s.%s is %d, %v; want %d, %v", x.enum, o.Name, n, ok, x.want, x.known)
		}
	}
}

// TestLongCode has a lot of what is looked for in all of a function or of an enum.
func TestLongCode(t *testing.T) {
	check := func(src string) (int, time.Duration) {
		dir := vtest.Write(t, "-- main.v --\nmodule main\n\n"+src)
		start := time.Now()
		diags := cache.New(vtest.Config()).Check(filepath.Join(dir, "main.v")).Diags()
		return len(diags), time.Since(start)
	}
	variables := func(prefix string) string {
		var b strings.Builder
		for i := range 8000 {
			fmt.Fprintf(&b, "\t%s%d := %d\n", prefix, i, i)
		}
		return "fn main() {\n" + b.String() + "}\n"
	}
	_, least := check(variables("_x"))
	if n, took := check(variables("x")); n != 8000 || took > 8*least {
		t.Errorf("%d unused variables in %v, want 8000 in about %v", n, took, least)
	}
	var enum, fields strings.Builder
	for i := range 4000 {
		fmt.Fprintf(&enum, "\ts%d = %d\n", i, i+1)
	}
	for i := range 2000 {
		fmt.Fprintf(&fields, "\tf%d [Size.s%d]int\n", i, i+2000)
	}
	if _, took := check("enum Size {\n" + enum.String() + "}\n\nstruct Sizes {\n" + fields.String() + "}\n"); took > 8*least {
		t.Errorf("the sizes took %v, want about %v", took, least)
	}
}

// A stack that overflows cannot be recovered, so long and deep code must not make
// the checker go too far down.
func TestDeepCode(t *testing.T) {
	defer debug.SetMaxStack(debug.SetMaxStack(256 << 20))
	n := 30_000
	for name, src := range map[string]string{
		"fields":   "x := a" + strings.Repeat(".a", n),
		"calls":    "x := a" + strings.Repeat("(1)", n),
		"methods":  "x := 'a'" + strings.Repeat(".str()", n),
		"indexes":  "x := a" + strings.Repeat("[0]", n),
		"sums":     "x := 1" + strings.Repeat(" + 1", n),
		"strings":  "x := 'a'" + strings.Repeat(" + 'b'", n),
		"parens":   "x := " + strings.Repeat("(", n) + "1" + strings.Repeat(")", n),
		"nested":   "x := " + strings.Repeat("f(", n),
		"arrays":   "x := " + strings.Repeat("[", n) + "1" + strings.Repeat("]", n),
		"and":      "if a is A" + strings.Repeat(" && a is A", n) + " {}",
		"or":       "x := f()" + strings.Repeat(" or { f() }", n),
		"blocks":   strings.Repeat("if true {\n", n),
		"else":     "if true {\n}" + strings.Repeat(" else if true {\n}", n),
		"closures": strings.Repeat("x := fn () {\n", n),
		"types":    "x := " + strings.Repeat("[]", n) + "int{}",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			root := t.TempDir()
			path := filepath.Join(root, "main.v")
			s := cache.New(vtest.Config()).WithOpen(path, "module main\n\ntype A = B | int\n\nstruct B {\n\ta &B\n}\n\nfn f() ?int {\n\treturn 1\n}\n\nfn g(a A) {\n\t"+src+"\n}\n", 1)
			start := time.Now()
			if s.Check(path) == nil {
				t.Fatal("not checked")
			}
			if d := time.Since(start); d > 10*time.Second {
				t.Errorf("took %v", d)
			}
		})
	}
}

// TestGrowingTypes checks a generic type that doubles at every step.
func TestGrowingTypes(t *testing.T) {
	root := t.TempDir()
	path := filepath.Join(root, "main.v")
	s := cache.New(vtest.Config()).WithOpen(path, `module main

struct Gen[T, U] {
	a &Gen[Gen[T, U], Gen[U, T]] = unsafe { nil }
}

fn (g Gen[T, U]) mix[X](x X) Gen[X, Gen[T, U]] {
	return Gen[X, Gen[T, U]]{}
}

fn main() {
	g := Gen[int, string]{}
	_ = g`+strings.Repeat(".a", 200)+strings.Repeat(".mix(g)", 200)+`
}
`, 1)
	start := time.Now()
	s.Check(path)
	if d := time.Since(start); d > 2*time.Second {
		t.Errorf("took %v", d)
	}
}

// TestLongChains checks code whose parts are one inside of the other many times, of values that are
// known and of some that are not. Reading a part twice at each step would never end.
func TestLongChains(t *testing.T) {
	const times = 60
	around := func(before, x, after string) string {
		return strings.Repeat(before, times) + x + strings.Repeat(after, times)
	}
	for _, head := range []string{"Ch{}", "v", "t", "some", "some()", "[v]"} {
		for _, link := range []string{".n", ".add(1)", ".add[int](1)", ".add(1)!", ".add(1)?", ".add(1) or { v }", "[0]", "[1..]", ".map(it)", ".filter(|x| x.n > 1)", " as Ch", " is Ch", " + v", ".type_name()"} {
			longChain(t, head+strings.Repeat(link, times))
		}
	}
	for _, x := range []string{"1", "v", "some"} {
		for _, part := range [][2]string{
			{"id(", ")"}, {"some(", ")"}, {"some.add(", ")"}, {"[1].map(", ")"}, {"id(|x| ", ")"}, {"Ch{n: ", "}"}, {"Some{n: ", "}"}, {"[", "]"},
			{"if v.ok { ", " } else { 2 }"}, {"match v { 1 { ", " } else { 2 } }"}, {"unsafe { ", " }"}, {"some() or { ", " }"}, {"fn () int { return ", " }()"},
		} {
			longChain(t, around(part[0], x, part[1]))
		}
	}
}

func longChain(t *testing.T, x string) {
	path := filepath.Join(t.TempDir(), "main.v")
	s := cache.New(vtest.Config()).WithOpen(path, `module main

type Su = Ch | int

struct Ch {
	n  int
	ok bool
}

fn (c Ch) add[T](a T) Ch {
	return c
}

fn id[T](a T) T {
	return a
}

fn g[T](t T, v Ch) {
	r := `+x+`
	println(r)
}

fn main() {
	v := Ch{}
	t := Su(v)
	if t is Ch {
		r := `+x+`
		println(r)
	}
	g(1, v)
}
`, 1)
	done := make(chan bool)
	go func() {
		s.Check(path)
		close(done)
	}()
	select {
	case <-done:
	case <-time.After(20 * time.Second):
		t.Fatalf("it does not end with %.60s", x)
	}
}
