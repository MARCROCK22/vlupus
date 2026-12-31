package main

import (
	"fmt"
	"math/rand/v2"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// piece is a part of a random program that has nothing to do with the others: what is wrong in
// it says nothing about them, and all its names end in its number.
type piece struct {
	kind  string
	lines []pieceLine
	open  *openPiece // nil if it does not begin with one
}

// openPiece is a generic function, which its piece begins with.
type openPiece struct {
	names    []string   // of the function, and of the types that there are before it
	lines    int        // how many all of that has
	generics []string   // what may follow a name, `[T Named]` or `[T]`
	params   []string   // the type parameters
	types    [][]string // the types that can take their place, each time
}

// closed returns the function of a piece with types in the place of the type parameters. V says
// all that is wrong with that, but not always when it looks at a generic function, less at the
// instances of one without constraints, and nothing if there are none.
func (p piece) closed(k int) piece {
	o := p.open
	var from []string
	to := map[string]string{}
	change := func(a, b string) {
		to[a] = b
		if a = regexp.QuoteMeta(a); !strings.HasSuffix(a, "]") {
			a += `\b`
		}
		from = append(from, a)
	}
	for _, name := range o.names {
		other := name + "t" + strconv.Itoa(k) // all of them are in the same program
		for _, g := range o.generics {
			change(name+g, other)
		}
		change(name, other)
	}
	for i, param := range o.params {
		change(param+".name", "typeof["+o.types[k][i]+"]().name")
		change(param, o.types[k][i])
	}
	all := regexp.MustCompile(`\b(?:` + strings.Join(from, "|") + `)`)
	out := piece{kind: p.kind}
	for _, l := range p.lines[:o.lines] {
		l.text = all.ReplaceAllStringFunc(l.text, func(x string) string { return to[x] })
		out.lines = append(out.lines, l)
	}
	return out
}

type pieceLine struct {
	text string
	// instead is what does nothing in its place, for V to see what is after an error of this
	// line. There is none, "?", if other lines need what it does.
	instead string
}

// maker writes the pieces of a program.
type maker struct {
	*rand.Rand
	n     int // the number of the piece
	lines []pieceLine
	open  *openPiece
	names int // how many names it has given in this one
}

// makePieces returns the pieces of a program.
func makePieces(rnd *rand.Rand, count int) []piece {
	list := make([]piece, count)
	m := &maker{Rand: rnd}
	for i := range list {
		m.n, m.names, m.lines, m.open = i, 0, nil, nil
		k := pieceKinds[m.IntN(len(pieceKinds))]
		k.make(m)
		list[i] = piece{k.name, m.lines, m.open}
	}
	return list
}

// pieceKinds are what the pieces are about. Those that matter more are there more times.
var pieceKinds = func() (out []pieceKind) {
	for _, k := range []struct {
		pieceKind
		often int
	}{
		{pieceKind{"calls", (*maker).calls}, 5},
		{pieceKind{"written", (*maker).written}, 5},
		{pieceKind{"body", (*maker).body}, 8},
		{pieceKind{"operator", (*maker).operator}, 4},
		{pieceKind{"branches", (*maker).branches}, 4},
		{pieceKind{"instances", (*maker).instances}, 4},
		{pieceKind{"method", (*maker).method}, 4},
		{pieceKind{"own set", (*maker).ownSet}, 3},
		{pieceKind{"own interface", (*maker).ownInterface}, 3},
		{pieceKind{"receiver", (*maker).receiver}, 2},
		{pieceKind{"declaration", (*maker).declaration}, 1},
	} {
		for range k.often {
			out = append(out, k.pieceKind)
		}
	}
	return out
}()

type pieceKind struct {
	name string
	make func(*maker)
}

// constraintsHead is what all the pieces of a program can use.
const constraintsHead = `module main
import io
interface Named { name string }
interface Sized { size() int }
interface NamedSized {
	Named
	Sized
}
interface Counted {
mut:
	count int
}
interface Feeds {
mut:
	feed(n int) int
}
interface Comparable[T] { less(other T) bool }
interface Holds[T] { get() T }
interface Shelf[T Named] {
	get() T
	put(x T) bool
}
interface Anything {}
type Label = Named
type Tag = Label
type OtherPerson = Person
struct Person {
	name string
	age  int
}
fn (p Person) size() int { return p.age }
fn (p Person) less(o Person) bool { return p.age < o.age }
struct Dog {
	name string
mut:
	count int
}
fn (mut d Dog) feed(n int) int {
	d.count += n
	return d.count
}
struct Rock { weight f64 }
fn (r Rock) size() int { return int(r.weight) }
struct Worker {
	Person
	job string
}
struct Boss { Worker }
struct Odd { v int }
fn (a Odd) less(b int) bool { return a.v < b }
struct Vec {
	x int
	y int
}
fn (a Vec) + (b Vec) Vec { return Vec{a.x + b.x, a.y + b.y} }
fn (a Vec) - (b Vec) Vec { return Vec{a.x - b.x, a.y - b.y} }
fn (a Vec) == (b Vec) bool { return a.x == b.x }
fn (a Vec) < (b Vec) bool { return a.x < b.x }
struct Money { cents int }
fn (a Money) + (b Money) Money { return Money{a.cents + b.cents} }
fn (a Money) * (b Money) Money { return Money{a.cents * b.cents} }
fn (a Money) % (b Money) Money { return Money{a.cents % b.cents} }
struct Arrow { Vec }
struct Grid { cells []int }
fn (g Grid) [] (i int) int { return g.cells[i] }
struct Source { data []u8 }
fn (mut s Source) read(mut buf []u8) !int { return buf.len + s.data.len }
enum Color {
	red
	green
}
fn (c Color) size() int { return int(c) }
@[flag]
enum Perm {
	read
	write
}
type Meters = f64
fn (m Meters) size() int { return int(f64(m)) }
type Id = int
fn (a Id) + (b Id) Id { return Id(int(a) + int(b)) }
type Title = string
fn (t Title) shout() string { return string(t).to_upper() }
type Citizen = Person
type Names = []string
type Scores = map[string]int
type Handler = fn (int) int
type Number = int | f64
type Integer = i8 | i16 | int | i64 | u8 | u32
type Floating = f32 | f64
type Real = Integer | Floating
type Word = string | int
type Text = string | Title
type Lists = []int | []string
type Dicts = map[string]int | map[string]string
type Seq = []int | string | [3]int
struct Circle { r f64 }
fn (c Circle) area() f64 { return c.r }
struct Square { side f64 }
fn (s Square) area() f64 { return s.side }
type Shape = Circle | Square
type Drawn = Shape | Person
type Figures = Shape
type Either = Named | Sized
type Marked = Perm | Color
type Addable = int | Vec
type Summed = Vec | Money
type Units = Id | Meters
type Mixed = Person | int | []int
type Truth = bool | rune
type Tree[T] = T | []T
type Maybe[T Named] = T | int
struct Wrapped { shape Shape }
struct Box[T Named] { item T }
fn (b Box[T]) get() T { return b.item }
fn (b Box[T]) put(x T) bool { return b.item == x }
fn (b Box[T]) with[U Number](u U) U { return u }
fn (b Box[T]) own[T]() T { return b.item }
struct Pair[K Word, V Named] {
	key   K
	value V
}
struct Cell[T] { item T }
fn (c Cell[T]) get() T { return c.item }
fn (c Cell[T]) own[T]() T { return c.item }
fn (c &Cell[T]) own_ref[T]() T { return c.item }
fn (c Cell[T]) two[T, U](u U) string { return '${c.item} ${u}' }
struct Stack[T Number] {
mut:
	items []T
}
fn (mut s Stack[T]) push(x T) { s.items << x }
struct Ordered[T Comparable[T]] { best T }
struct Crate[T Holds[Person]] { inner T }
struct Holder { Cell[int] }
type BoxOf[T Named] = Box[T]
type PersonBox = Box[Person]
type IntCell = Cell[int]
fn longest[T Named](a T, b T) T { return if a.name.len >= b.name.len { a } else { b } }
fn describe[T Number](x T) string { return x.str() }
fn real[T Real](x T) f64 { return f64(x) }
fn same_text[T Text](x T) int { return x.len }
fn total[T Number](xs []T) int { return xs.len }
fn smallest[T Comparable[T]](a T, b T) T { return if a.less(b) { a } else { b } }
fn grow[T Counted](mut x T) int {
	x.count = 3
	return x.count
}
fn nourish[T Feeds](mut x T) int { return x.feed(1) }
fn slurp[T io.Reader](mut x T) !int {
	mut buf := []u8{len: 8}
	return x.read(mut buf)!
}
fn welcome[T Person](x T) string { return x.name }
fn pick[K Word, V Named](_ K, v V) V { return v }
fn fetch[C Holds[T], T Named](c C) T { return c.get() }
fn measure[T Either](_ T) int { return 1 }
fn both[T NamedSized](x T) int { return x.size() }
fn double[T Addable](x T) T { return x + x }
fn maybe[T Named](_ ?T) int { return 1 }
fn entry[T Number](m map[string]T) int { return m.len }
fn unbox[T Named](b Box[T]) T { return b.item }
fn tagged[T Tag](x T) string { return x.name }
fn drawn[T Drawn](_ T) int { return 1 }
fn any_of[T Anything](_ T) int { return 1 }
fn tree[T Tree[int]](_ T) int { return 1 }
fn count_it[T int](x T) int { return x + 1 }
fn shelf_of[T Named](s Shelf[T]) T { return s.get() }
fn apply[T Named](x T, f fn (T) int) int { return f(x) }
fn plain[T](x T) T { return x }
fn opt[T](x T) ?T { return x }
fn twice(n int) int { return 2 * n }
fn takes_int(_ int) int { return 1 }
fn takes_named(_ Named) int { return 1 }
fn main() {}
`

// constraintsEnd goes after the pieces. V says that it is wrong if it looks at the bodies of the
// functions, and at those of the instances of generic ones.
const (
	bodiesEnd = `fn zz1() { println(` + sentinel + `) }
fn zz2[T Named](x T) { println(x.` + sentinel + `) }
`
	instancesEnd = `fn zz3[T](x T) { println(x.` + sentinel + `) }
fn zz4() { zz3(Rock{}) }
`
)

// pieceParams are the parameters of the functions of the pieces, for the values of their types, and
// pieceArgs what is given to them from another one.
const (
	pieceParams = "n int, i i64, b u8, f f64, g f32, s string, ok bool, r rune, p Person, d Dog, ps []Person, ns []int, op ?Person, oi ?int, rp &Person, nm Named, sh Shape, bp Box[Person], ms map[string]int"
	pieceArgs   = "n, i, b, f, g, s, ok, r, p, d, ps, ns, op, oi, rp, nm, sh, bp, ms"
)

// samples has some values of each type.
var samples = catalogOf(`
int: 1 | 2 | n | ns[0] | n + 1 | -1 | int(f) | p.age | (n) | oi or { 0 } | if ok { 1 } else { n } | ns.len | p.size() | twice(n)
i64: i | i64(1) | i + 1
i8: i8(1)
i16: i16(2)
u8: b | u8(1) | s[0]
u32: u32(1)
f64: 1.5 | f | f * 2 | f64(n) | -f
f32: g | f32(1)
string: 'a' | s | p.name | s + 'a' | '${n}' | n.str() | if ok { 'a' } else { s }
bool: true | ok | n > 1 | !ok
rune: ` + "`a`" + ` | r
Person: p | Person{} | Person{ name: 'a' } | ps[0] | *rp | op or { p } | Worker{}.Person | longest(p, p) | bp.item
&Person: &p | rp | &Person{}
Dog: d | Dog{} | Dog{ name: 'a' }
Rock: Rock{} | Rock{ weight: 1 }
Worker: Worker{} | Worker{ job: 'a' }
Boss: Boss{}
Odd: Odd{} | Odd{ v: 1 }
Vec: Vec{} | Vec{ x: 1 } + Vec{}
Money: Money{} | Money{ cents: 1 }
Arrow: Arrow{}
Grid: Grid{}
Source: Source{}
Color: Color.red
Perm: Perm.read | Perm.read |.write
Meters: Meters(1.5)
Id: Id(1)
Title: Title('a')
Citizen: Citizen(p)
Names: Names(['a'])
Scores: Scores({'a': 1})
[]int: ns | [1, 2] | []int{} | ns.clone() | ns[..1]
[]string: ['a'] | s.split(',') | []string{}
[]Person: ps | [p]
[3]int: [1, 2, 3]!
map[string]int: ms | {'a': 1} | map[string]int{}
map[string]string: {'a': 'b'}
Circle: Circle{} | Circle{ r: 1 }
Square: Square{}
Shape: sh | Shape(Circle{}) | Wrapped{ shape: Circle{} }.shape
Drawn: Drawn(p)
Named: nm | Named(p)
Sized: Sized(p)
Box[Person]: bp | Box[Person]{} | Box{ item: p }
Box[Dog]: Box{ item: d }
Cell[int]: Cell{ item: 1 } | Cell[int]{}
Cell[Person]: Cell[Person]{ item: p }
Holder: Holder{}
?int: oi
?Person: op
fn (int) int: twice | fn (a int) int { return a }
`)

// takenBy has the types that each constraint takes.
var takenBy = catalogOf(`
Named: Person | Person | Dog | Worker | Boss | Citizen | Named | &Person
Label: Person | Dog | Worker
Tag: Person | Worker | Dog
Sized: Person | Rock | Worker | Color | Meters | Sized
NamedSized: Person | Worker | Boss | Citizen
Counted: Dog
Feeds: Dog
Comparable[T]: Person | Citizen
Holds[Person]: Box[Person] | Cell[Person]
Holds[int]: Cell[int] | Holder
Shelf[Person]: Box[Person]
Anything: Person | int | string | Vec | []int
Number: int | int | f64
Integer: int | i64 | i8 | i16 | u8 | u32
Floating: f32 | f64
Real: int | f64 | f32 | i64 | u8
Word: string | int
Text: string | Title
Lists: []int | []string
Dicts: map[string]int | map[string]string
Seq: []int | string | [3]int
Shape: Circle | Square
Figures: Circle | Square
Drawn: Circle | Square | Person
Either: Person | Dog | Rock | Worker | Color
Marked: Perm | Color
Addable: int | Vec
Summed: Vec | Money
Units: Id | Meters
Mixed: Person | int | []int
Truth: bool | rune
Tree[int]: int | []int
Maybe[Person]: Person | int
Person: Person | Worker | Boss
OtherPerson: Person
Vec: Vec | Arrow
int: int
string: string
Meters: Meters
Color: Color
Box[Person]: Box[Person]
io.Reader: Source
`)

// about says which of the uses are good for the values of each constraint.
var about = catalogOf(`
Named: name
Label: name
Tag: name
Sized: size
NamedSized: name | size
Counted: count
Feeds: any
Comparable[T]: less
Holds[Person]: holder
Holds[int]: holder
Shelf[Person]: holder
Anything: any
Number: number
Integer: number | integer
Floating: number | float
Real: number
Word: add
Text: string
Lists: array
Dicts: map
Seq: length
Shape: area
Figures: area
Drawn: any
Either: any
Marked: any
Addable: add
Summed: add
Units: number | size
Mixed: any
Truth: any
Tree[int]: any
Maybe[Person]: any
Person: name | person
OtherPerson: name | person
Vec: name | vec
int: number | integer
string: string
Meters: number | float
Color: enum
Box[Person]: holder
io.Reader: any
`)

// uses are what is done with a value of a type parameter, <x>, and another one, <y>.
var usesFor = catalogOf(`
any: <x> == <y> | <x> != <y> | '${<x>}' | typeof(<x>).name | <T>.name | sizeof(<x>) | typeof[<T>]().name | <x>.str() | <x> in xs | [<x>, <y>].len | xs.len
name: <x>.name | <x>.name.len | <x>.name == <y>.name | <x>.name + 'a' | '${<x>.name}' | <x>.name[0] | <x>.name.to_upper()
person: <x>.age | <x>.age + 1 | <x>.size() | <x>.less(<y>) | <x>.age > <y>.age
size: <x>.size() | <x>.size() + 1 | <x>.size() == <y>.size() | <x>.size().str()
count: <x>.count | <x>.count + 1 | <x>.count > n
less: <x>.less(<y>) | !<x>.less(<y>) | if <x>.less(<y>) { <x> } else { <y> }
holder: <x>.get() | <x>.get() == <y>.get() | '${<x>.get()}'
number: <x> + <y> | <x> - <y> | <x> * <y> | <x> / <y> | <x> < <y> | <x> >= <y> | <x> + 1 | <x> * 2 | 2 * <x> | <x> > 0 | -<x> | int(<x>) | f64(<x>) + 1.5 | (<x> + <y>) / 2 | <x> == 0 | 1 + <x> * <y> | <x>.str().len
integer: <x> % <y> | <x> % 2 == 0 | <x> & 1 | <x> |<y> | <x> ^ <y> | <x> << 1 | <x> >> 1 | ~<x> | ns[int(<x>)]
float: <x> * 1.5 | <x> / 2.0 | <x> + 0.5 | 1.5 - <x> | <x> == 1.5
add: <x> + <y> | <x> + <y> + <x> | <x> == <y>
vec: <x>.x | <x>.x + <x>.y | <x>.y * 2
string: <x> + <y> | <x>.len | <x> < <y> | <x>[0] | <x>.to_upper() | <x>.contains('a') | <x> + 'a' | 'a' + <x> | <x> == 'a' | <x>[..1] | <x>.split(',').len
array: <x>.len | <x>[0] | <x>.first() | <x>[n] | <x>.clone() | <x>[0..1] | <x>.cap | <x>.last() | <x>[<x>.len - 1]
map: <x>.len | <x>['a'] | <x>.keys() | 'a' in <x> | <x>[s] | <x>.clone()
length: <x>.len | <x>[0] | <x>.len + 1 | <x>[n]
area: <x>.area() | <x>.area() + <y>.area() | <x>.area() > 1.5
enum: <x>.size() | int(<x>) | <x> == .red | <x>.str()
`)

// anyUse are the uses of all kinds, and some that few values have.
var anyUse = func() (out []string) {
	for _, k := range usesFor.keys {
		out = append(out, usesFor.of[k]...)
	}
	return append(out, strings.Split("!<x> && ok|<x> && <y>|<x> as Circle|<x> is Circle|<x>.r|<x>.nope|<x>.nope()|<x>.name()|<x>.size|<x>.item|<x>.len()|<x> in ns|<x> + n|<x> + f|<x> + s|n + <x>|f * <x>|s + <x>|<x> == n|<x> == s|<x>.keys().len|<x>.has(.read)|takes_int(<x>)|takes_named(<x>)|<x>.feed(1)|<x>['a']|<x>[s]|[<x>, 1]|int(<x>.len)|<x>.map(it)|<x> or { <y> }|<x>?|*<x>|(&<x>).name", "|")...)
}()

// catalog has lists by name, in the order in which they are written.
type catalog struct {
	keys []string
	of   map[string][]string
}

func catalogOf(text string) catalog {
	t := catalog{of: map[string][]string{}}
	for line := range strings.Lines(strings.TrimSpace(text)) {
		name, list, _ := strings.Cut(strings.TrimSpace(line), ": ")
		t.keys = append(t.keys, name)
		t.of[name] = strings.Split(list, " | ")
	}
	return t
}

func (m *maker) one(list ...string) string { return list[m.IntN(len(list))] }

// often is true n times of each 100.
func (m *maker) often(n int) bool { return m.IntN(100) < n }

// name returns a name that nothing else of the program has. It does not begin with one letter: V
// takes i20(x) for a conversion.
func (m *maker) name(begin string) string {
	m.names++
	if m.names == 1 {
		return begin + strconv.Itoa(m.n)
	}
	return fmt.Sprintf("%s%d_%d", begin, m.n, m.names)
}

// typeName is name for a type.
func (m *maker) typeName(begin string) string {
	m.names++
	return fmt.Sprintf("%s%dN%d", begin, m.n, m.names)
}

// put adds a line that others need.
func (m *maker) put(format string, args ...any) { m.add("?", format, args...) }

// say adds a line that nothing else needs.
func (m *maker) say(format string, args ...any) { m.add("", format, args...) }

func (m *maker) add(instead, format string, args ...any) {
	text := format
	if len(args) > 0 {
		text = fmt.Sprintf(format, args...)
	}
	m.lines = append(m.lines, pieceLine{text, instead})
}

// typeFor returns a type that a constraint takes, most times.
func (m *maker) typeFor(constraint string) string {
	if list := takenBy.of[constraint]; len(list) > 0 && m.often(82) {
		return m.one(list...)
	}
	return m.one(samples.keys...)
}

func (m *maker) valueOf(typ string) string {
	list := samples.of[typ]
	if len(list) == 0 {
		return typ + "{}"
	}
	return m.one(list...)
}

var hole = regexp.MustCompile(`<([a-zA-Z]+)(?: ([^<>]+))?>`)

// fill writes something in the place of each <word> of a text. The types that it gives for a
// constraint, <t Named>, are the same one most times, and that of its values, <v Named>, too.
func (m *maker) fill(text string, more map[string]string) string {
	chosen := map[string]string{}
	return hole.ReplaceAllStringFunc(text, func(h string) string {
		x := hole.FindStringSubmatch(h)
		switch x[1] {
		case "t", "v":
			typ := chosen[x[2]]
			if typ == "" || m.often(4) {
				typ = m.typeFor(x[2])
				if chosen[x[2]] == "" {
					chosen[x[2]] = typ
				}
			}
			if x[1] == "t" {
				return typ
			}
			return m.valueOf(typ)
		case "g":
			return m.generic(nil)
		case "any":
			return m.valueOf(m.one(samples.keys...))
		case "anytype":
			return m.one(samples.keys...)
		case "named": // which can be a constraint
			for {
				if t := m.one(samples.keys...); !strings.ContainsAny(t[:1], "?&[") && !strings.ContainsAny(t, "( ") {
					return t
				}
			}
		}
		return more[x[1]]
	})
}

// callers use the generic functions of the head.
var callers = strings.Split(`longest(<v Named>, <v Named>)
longest(<v Named>, <v Named>).name
longest[<t Named>](<v Named>, <v Named>)
longest(longest(<v Named>, <v Named>), <v Named>)
describe(<v Number>)
describe(<v Number>) + 'a'
describe[<t Number>](<v Number>)
describe(<v Number> + <v Number>)
[<v Number>].map(describe(it))
[<v Number>].map(describe[<t Number>])
[<v Named>].map(longest(it, it))
[<v Named>].filter(longest(it, it).name == 'a')
[<v Number>, <v Number>].map(|e| describe(e))
real(<v Real>)
real[<t Real>](<v Real>)
real(real(<v Real>))
same_text(<v Text>)
same_text[<t Text>](<v Text>)
total([<v Number>, <v Number>])
total[<t Number>]([<v Number>])
total([]<t Number>{})
total(ns)
smallest(<v Comparable[T]>, <v Comparable[T]>)
smallest[<t Comparable[T]>](<v Comparable[T]>, <v Comparable[T]>)
smallest(Odd{}, Odd{})
welcome(<v Person>)
welcome[<t Person>](<v Person>)
pick(<v Word>, <v Named>)
pick[<t Word>, <t Named>](<v Word>, <v Named>)
pick(<v Word>, <v Named>).name
fetch(<v Holds[Person]>)
fetch(<v Holds[Person]>).name
fetch[<t Holds[Person]>, <t Named>](<v Holds[Person]>)
fetch(<v Holds[int]>)
measure(<v Either>)
measure[<t Either>](<v Either>)
both(<v NamedSized>)
both[<t NamedSized>](<v NamedSized>)
double(<v Addable>)
double[<t Addable>](<v Addable>)
maybe(op)
maybe(oi)
maybe(<v Named>)
maybe[<t Named>](none)
maybe[<t Named>](<v Named>)
entry(ms)
entry({'a': <v Number>})
entry[<t Number>]({'a': <v Number>})
unbox(bp)
unbox(Box{ item: <v Named> })
unbox(Box[<t Named>]{ item: <v Named> })
unbox(Cell{ item: <v Named> })
unbox[<t Named>](bp)
tagged(<v Tag>)
tagged[<t Tag>](<v Tag>)
drawn(<v Drawn>)
drawn[<t Drawn>](<v Drawn>)
any_of(<any>)
any_of[<anytype>](<any>)
tree(<v Tree[int]>)
tree[<t Tree[int]>](<v Tree[int]>)
count_it(<v int>)
count_it[<t int>](<v int>)
shelf_of(<v Shelf[Person]>)
shelf_of(Box{ item: <v Named> })
apply(<v Named>, fn (x <t Named>) int { return 1 })
apply(<v Named>, |x| 1)
apply(<v Named>, |x| x.name.len)
apply(<v Named>, twice)
bp.with(<v Number>)
bp.with[<t Number>](<v Number>)
bp.put(<v Person>)
bp.own()
Box{ item: <v Named> }
Box{ item: <v Named> }.item.name
Box{ item: <v Named> }.get()
Box[<t Named>]{ item: <v Named> }
&Box[<t Named>]{ item: <v Named> }
&Box{ item: <v Named> }
Pair{ key: <v Word>, value: <v Named> }
Pair[<t Word>,<t Named>]{ key: <v Word>, value: <v Named> }
Stack{ items: [<v Number>] }
Stack[<t Number>]{ items: [<v Number>] }
Stack[<t Number>]{}
Ordered{ best: <v Comparable[T]> }
Ordered[<t Comparable[T]>]{ best: <v Comparable[T]> }
Crate{ inner: <v Holds[Person]> }
Crate[<t Holds[Person]>]{ inner: <v Holds[Person]> }
BoxOf[<t Named>]{ item: <v Named> }
Maybe[<t Named>](1)
Box[<t Named>](bp)
Cell{ item: Box{ item: <v Named> } }
[Box{ item: <v Named> }]
{'a': Box{ item: <v Named> }}
plain(Box{ item: <v Named> })
plain(describe(<v Number>))
plain[Box[<t Named>]](Box{ item: <v Named> })
longest[<t Named>]
describe[<t Number>]
pick[<t Word>, <t Named>]
if ok { describe(<v Number>) } else { describe(<v Number>) }
describe(match n { 1 { <v Number> } else { <v Number> } })
'${describe(<v Number>)} ${longest(<v Named>, <v Named>).name}'
describe(if ok { <v Number> } else { <v Number> })`, "\n")

// calls uses the generic functions of the head with values of many types.
func (m *maker) calls() {
	m.put("fn %s(%s) ! {", m.name("calls"), pieceParams)
	for range 1 + m.IntN(3) {
		m.call("\t")
	}
	m.put("}")
}

func (m *maker) call(in string) {
	if m.often(8) { // what changes its argument
		v := m.name("v")
		m.put(in+"mut %s := %s", v, m.valueOf(m.one("Dog", "Dog", "Dog", "Source", "Source", "Person", "Rock", "Worker", "int")))
		m.say(in+"println(%s)", m.fill(m.one("grow(mut <m>)", "nourish(mut <m>)", "slurp(mut <m>)!", "slurp(mut <m>) or { 0 }", "grow[<t Counted>](mut <m>)", "nourish[<t Feeds>](mut <m>)"), map[string]string{"m": v}))
		return
	}
	text := m.fill(m.one(callers...), nil)
	switch m.IntN(8) {
	case 0:
		m.say(in+"_ = %s", text)
	case 1:
		v := m.name("v")
		m.put(in+"%s := %s", v, text)
		m.say(in+"println(%s)", v)
	case 2:
		m.put("%s", in+"if ok {")
		m.say(in+"\tprintln(%s)", text)
		m.put("%s", in+"}")
	case 3:
		m.say(in+"_ = fn [%s] () { println(%s) }", pieceArgs, text)
	default:
		m.say(in+"println(%s)", text)
	}
}

// generic writes a generic type with some arguments. A type parameter in scope is one of them most
// times, and gets the constraint that it needs there.
func (m *maker) generic(scope *string) string {
	arg := func(constraint string) string {
		if scope != nil && m.often(70) {
			*scope = strings.ReplaceAll(constraint, "[T]", "[U]")
			return "U"
		}
		return m.typeFor(constraint)
	}
	for {
		text := ""
		switch m.IntN(14) {
		case 0, 1, 2, 3, 4:
			text = "Box[" + arg("Named") + "]"
		case 5:
			text = "Pair[" + arg("Word") + m.one(",", ",", ",", ", ") + arg("Named") + "]"
		case 6:
			text = "Stack[" + arg("Number") + "]"
		case 7:
			text = "Ordered[" + arg("Comparable[T]") + "]"
		case 8:
			text = "Crate[" + arg("Holds[Person]") + "]"
		case 9:
			text = "Shelf[" + arg("Named") + "]"
		case 10:
			text = "BoxOf[" + arg("Named") + "]"
		case 11:
			text = "Maybe[" + arg("Named") + "]"
		case 12:
			text = "Cell[" + m.generic(scope) + "]"
		case 13:
			text = "Box[" + m.generic(scope) + "]"
		}
		if !strings.Contains(text, "[fn ") && !strings.Contains(text, "?") {
			return text
		}
	}
}

// writers are the places where a type, <w>, is written, out of the functions.
var writers = strings.Split(`fn <N>(_ <w>) {}
fn <N>(x <w>) int { return 1 }
fn <N>(_ []<w>, _ map[string]<w>) {}
fn <N>(_ ...<w>) {}
fn <N>(_ ?<w>) {}
fn <N>(_ &<w>) {}
fn <N>(mut _ <w>) {}
fn <N>(_ fn (<w>) int) {}
fn <N>(_ chan <w>) {}
fn <N>() <w> { panic('') }
fn <N>() ?<w> { return none }
fn <N>() !<w> { return error('') }
fn <N>() []<w> { return [] }
fn <N>() (int, <w>) { panic('') }
fn (_ Rock) <N>(_ <w>) {}
fn (_ Rock) <N>() ?<w> { return none }
struct <S> { x <w> }
struct <S> { x []<w> }
struct <S> { x map[string]<w> }
struct <S> { x ?<w> }
struct <S> { x &<w> = unsafe { nil } }
struct <S> { x fn (<w>) int = unsafe { nil } }
struct <S> { x int = sizeof(<w>) }
type <S> = <w>
type <S> = []<w>
type <S> = <w> | string
type <S> = fn (<w>) int
interface <S> { x <w> }
interface <S> { f(x <w>) int }
interface <S> { f() <w> }
const <N> = []<w>{}
const <N> = sizeof(<w>)
fn <N>[U](x U, _ <w>) U { return x }
fn <N>[U Number](x U, _ <w>) U { return x }
fn <N>[U](x U) U { println(sizeof(<w>)); return x }
fn <N>[U Holds[<w>]](x U) U { return x }
fn (_ <w>) <N>() {}`, "\n")

// writersInside are those in the body of a function.
var writersInside = strings.Split(`println([]<w>{})
println([]<w>{len: 1})
println([2]<w>{})
println(map[string]<w>{})
println(sizeof(<w>))
println(typeof[<w>]().name)
println(isreftype(<w>))
println(<w>{})
println(&<w>{})
_ = chan <w>{}
_ = chan <w>{cap: 1}
_ = fn (_ <w>) int { return 1 }
_ = fn () ?<w> { return none }
_ = fn (_ int) []<w> { return [] }
println(<w>(bp))
println(nm is <w>)
println(nm as <w>)
println(plain[<w>](bp))
println(unsafe { nil } == &<w>(unsafe { nil }))
println([]<w>{}.len)
println(?<w>(none))`, "\n")

// written writes generic types in many places.
func (m *maker) written() {
	if m.often(35) {
		m.put("fn %s(%s) {", m.name("written"), pieceParams)
		for range 1 + m.IntN(2) {
			m.say("\t%s", m.write(m.one(writersInside...), nil))
		}
		m.put("}")
		return
	} else if m.often(30) {
		m.inScope()
		return
	}
	for range 1 + m.IntN(2) {
		m.say("%s", m.write(m.one(writers...), nil))
	}
}

func (m *maker) write(text string, scope *string) string {
	return m.fill(strings.ReplaceAll(text, "<w>", m.generic(scope)), map[string]string{"N": m.name("written"), "S": m.typeName("W")})
}

// inScope writes types with a type parameter, which may have a constraint that is enough.
func (m *maker) inScope() {
	need := ""
	w := m.generic(&need)
	if need == "" || m.often(25) {
		need = m.one("", m.one("Named", "Label", "Tag", "NamedSized", "Number", "Word", "Person", "Holds[Person]", "Comparable[U]", "Sized", "Either", "Drawn"), m.one(takenBy.keys...))
	}
	u := strings.TrimSpace("U " + strings.ReplaceAll(need, "[T]", "[U]"))
	if m.often(40) {
		name := m.name("written")
		m.put("fn %s[%s](x U, y U, xs []U, %s) ! {", name, u, pieceParams)
		for range 1 + m.IntN(2) {
			if m.often(50) {
				m.say("\tprintln(%s)", m.fill(m.one("Box{ item: x }", "Box[U]{ item: x }", "Stack{ items: xs }", "Pair{ key: 'a', value: x }", "Pair{ key: x, value: y }", "Pair[int,U]{ key: 1, value: x }", "longest(x, y)", "longest[U](x, y)", "describe(x)", "describe[U](x)", "total(xs)", "smallest(x, y)", "welcome(x)", "pick(1, x)", "pick(x, y)", "fetch(x)", "measure(x)", "both(x)", "double(x)", "maybe(x)", "maybe[U](none)", "tagged(x)", "drawn(x)", "any_of(x)", "tree(x)", "count_it(x)", "real(x)", "same_text(x)", "unbox(Box[U]{ item: x })", "shelf_of(Box[U]{ item: x })", "apply(x, fn (e U) int { return 1 })", "bp.with(x)", "plain(x)", "longest[U]", "xs.map(longest(it, x))", "Ordered{ best: x }", "Crate{ inner: x }", "longest(longest(x, y), y)", "Cell{ item: x }"), nil))
			} else {
				m.say("\t%s", m.fill(strings.ReplaceAll(m.one(writersInside...), "<w>", w), nil))
			}
		}
		m.put("}")
		types := takenBy.of[strings.ReplaceAll(need, "[U]", "[T]")]
		if types == nil {
			types = []string{"Person", "int", "string"}
		}
		m.opens([]string{name}, []string{"[" + u + "]"}, []string{"U"}, types)
		return
	}
	m.say("%s", m.fill(strings.NewReplacer("<w>", w, "<u>", u).Replace(m.one(
		"fn <N>[<u>](_ U, _ <w>) {}", "fn <N>[<u>](_ <w>) {}", "fn <N>[<u>](x U) <w> { panic('') }", "fn <N>[<u>](x U) ?<w> { return none }",
		"struct <S>[<u>] { x <w> }", "struct <S>[<u>] { x []<w> }", "type <S>[<u>] = <w>", "type <S>[<u>] = <w> | int",
		"interface <S>[<u>] { f() <w> }", "interface <S>[<u>] { x <w> }", "struct <S>[<u>] { x map[string]<w> }", "fn <N>[<u>](_ []<w>, _ U) {}",
		"fn <N>[<u>, V Number](_ <w>, _ V) {}", "fn <N>[V Number, <u>](_ <w>, _ V) {}", "fn <N>[<u>, C Holds[<w>]](_ U, _ C) {}")),
		map[string]string{"N": m.name("written"), "S": m.typeName("W")}))
}

// scope is what the statements of the body of a generic function can use.
type scope struct {
	param  string   // the type parameter
	good   []string // what can be done with its values
	gives  []string // what takes them
	types  []string // those that it can be
	values []string // of the type parameter
	muts   []string // of it too, which can change
	result string   // what the function returns
	depth  int
	in     string
}

// known returns the scope of a type parameter with a constraint.
func (m *maker) known(param, constraint string) *scope {
	s := &scope{param: param, types: takenBy.of[constraint], values: []string{"x", "x", "y", "xs[0]"}, muts: []string{"z"}, in: "\t"}
	for _, k := range about.of[constraint] {
		s.good = append(s.good, usesFor.of[k]...)
		s.gives = append(s.gives, passes.of[k]...)
	}
	return s
}

// use does something with a value of the type parameter.
func (m *maker) use(s *scope, x string) string {
	text := m.one(s.good...)
	if m.often(15) {
		text = m.one(usesFor.of["any"]...)
	} else if m.often(5) {
		text = m.one(anyUse...)
	} else if m.often(4) {
		text = m.operation()
	}
	return m.fill(text, map[string]string{"x": x, "y": m.one(s.values...), "T": s.param})
}

// truth is something about a value of the type parameter that is true or false, most times.
func (m *maker) truth(s *scope, x string) string {
	var list []string
	for _, u := range s.good {
		if asks.MatchString(u) {
			list = append(list, u)
		}
	}
	if len(list) == 0 || m.often(25) {
		list = []string{"<x> == <y>", "<x> != <y>", "<x> in xs"}
	}
	if m.often(10) {
		return m.use(s, x)
	}
	return m.fill(m.one(list...), map[string]string{"x": x, "y": m.one(s.values...), "T": s.param})
}

// passes are the generics that take what each kind of constraint lets be.
var passes = catalogOf(`
any: any_of(<x>) | plain(<x>) | plain[<T>](<x>) | opt(<x>) | Cell{ item: <x> } | Cell[<T>]{ item: <x> }.get() | [<x>, <y>] | {'a': <x>} | takes_int(n) | takes_int(<x>) | takes_named(<x>) | describe(1) | describe('a') | longest(p, p).age | longest(1, 2)
name: longest(<x>, <y>) | longest[<T>](<x>, <y>) | longest(<x>, <y>).name | Box{ item: <x> } | Box[<T>]{ item: <x> } | []Box[<T>]{} | pick(1, <x>) | pick('a', <x>).name | tagged(<x>) | measure(<x>) | maybe(opt(<x>)) | apply(<x>, |e| 1) | apply(<x>, |e| e.name.len) | xs.map(longest(it, <x>)) | Box{ item: <x> }.item.name | unbox(Box[<T>]{ item: <x> }) | takes_named(<x>) | Pair{ key: 1, value: <x> } | shelf_of(Box[<T>]{ item: <x> })
number: describe(<x>) | describe[<T>](<x>) | real(<x>) | total(xs) | Stack[<T>]{} | Stack{ items: xs } | entry(m) | bp.with(<x>) | xs.map(describe(it)) | describe(<x> + <y>)
size: measure(<x>) | both(<x>) | measure[<T>](<x>)
person: welcome(<x>) | welcome[<T>](<x>) | smallest(<x>, <y>)
less: smallest(<x>, <y>) | smallest[<T>](<x>, <y>) | Ordered{ best: <x> } | Ordered[<T>]{ best: <x> }
holder: fetch(<x>) | fetch(<x>).name | Crate{ inner: <x> } | Crate[<T>]{ inner: <x> }
string: same_text(<x>) | same_text[<T>](<x>)
add: double(<x>) | double[<T>](<x>)
area: drawn(<x>) | drawn[<T>](<x>)
integer: count_it(<x>) | tree(<x>) | real(<x>)
`)

var asks = regexp.MustCompile(` (==|!=|<|>|<=|>=|in) |\.(less|contains|has)\(`)

var infixes = strings.Fields("+ - * / % < > <= >= == != & | ^ << >> >>> && || ** in !in")

// operation is an operator with a value of the type parameter and something else.
func (m *maker) operation() string {
	other := m.one("<y>", "<y>", "<y>", "1", "2", "1.5", "'a'", "true", "`a`", "n", "f", "s", "ok", "r", "i64(1)", "u8(1)", "f32(1)", "(<y>)", "(1)", "-1", "p", "ns", "'${n}'", "n + 1", "nm", "Color.red", "xs", "<y>.str()", "<x>")
	switch op := m.one(infixes...); m.IntN(12) {
	case 0:
		return m.one("-<x>", "!<x>", "~<x>", "-(<x>)", "!(<x>)", "-<x> + <y>")
	case 1:
		return "<x>[" + m.one("0", "n", "'a'", "s", "1.5", "f", "<y>", "0..1", "1..", "<x>.len", "true", "i") + "]"
	case 2, 3, 4:
		return other + " " + op + " <x>"
	default:
		return "<x> " + op + " " + other
	}
}

// operator tries operators with values of a type parameter.
func (m *maker) operator() {
	c := m.constraint()
	s := m.known("T", c)
	name := m.name("operator")
	m.put("fn %s[T %s](x T, y T, xs []T, mut z T, %s) {", name, c, pieceParams)
	for range 1 + m.IntN(3) {
		if m.often(35) {
			m.say("\tprintln(%s)", m.use(s, m.one(s.values...)))
		} else if m.often(75) {
			m.say("\tprintln(%s)", m.fill(m.operation(), map[string]string{"x": m.one("x", "x", "x", "y", "xs[0]", "(x)", "z"), "y": m.one("y", "y", "x", "xs[1]"), "T": "T"}))
		} else {
			m.change(s)
		}
	}
	m.put("}")
	m.opens([]string{name}, []string{"[T " + c + "]"}, []string{"T"}, s.types)
}

func (m *maker) constraint() string {
	for {
		if c := m.one(takenBy.keys...); c != "io.Reader" || m.often(20) {
			return c
		}
	}
}

// change gives another value to something of the type parameter.
func (m *maker) change(s *scope) {
	z := m.one(s.muts...)
	if m.often(20) {
		m.say(s.in+"%s%s", z, m.one("++", "--"))
		return
	}
	op, text := "=", "<x>"
	if slices.Contains(s.good, "<x> + <y>") && m.often(60) {
		op = "+="
	}
	if m.often(25) {
		op = m.one("=", "+=", "-=", "*=", "/=", "%=", "<<=", "&=", "|=", "^=", ">>=", "<<")
	}
	if m.often(30) {
		text = m.one("<x> + <y>", "1", "1.5", "'a'", "n", "f", "s", "true", "p", "<v Named>", "<v Number>", "plain(<x>)", "if ok { <x> } else { <y> }")
	}
	m.say(s.in+"%s %s %s", z, op, m.fill(text, map[string]string{"x": m.one(s.values...), "y": m.one(s.values...)}))
}

// body writes a generic function with a constraint, and what uses it some times.
func (m *maker) body() {
	c := m.constraint()
	name := m.name("body")
	s := m.known("T", c)
	m.head(name, "[T "+c+"]", s)
	for range 1 + m.IntN(4) {
		m.statement(s)
	}
	m.end(s)
	m.opens([]string{name}, []string{"[T " + c + "]"}, []string{"T"}, s.types)
	m.uses(name, c)
}

// returned is what the functions return, and the values that do most times.
var returned = catalogOf(`
T: x | y | xs[0] | if ok { x } else { y } | x | z
int: 1 | n | xs.len | int(f)
f64: f | 1.5
bool: ok | x == y | n > 1
string: s | '${x}' | 'a'
[]T: xs | [x, y] | [x] | []T{}
?T: x | none | xs[0]
!T: x | y
Named: x | p
Cell[T]: Cell{ item: x } | Cell[T]{ item: x } | Cell[T]{}
Box[T]: Box{ item: x } | Box[T]{ item: x }
`)

const ownParams = "(x T, y T, xs []T, mut z T, m map[string]T, "

func (m *maker) head(name, generics string, s *scope) {
	s.result = m.one("T", "T", "int", "int", "f64", "bool", "string", "[]T", "?T", "!T", "Named", "Cell[T]", "Box[T]", "", "", "")
	m.put("fn %s%s%s%s) %s {", name, generics, ownParams, pieceParams, s.result)
}

func (m *maker) end(s *scope) {
	if s.result != "" {
		m.giveBack(s)
	}
	m.put("}")
}

// giveBack returns something from the function.
func (m *maker) giveBack(s *scope) {
	if s.result == "" {
		m.say("%s", s.in+"return")
		return
	}
	text := m.one(returned.of[s.result]...)
	if m.often(12) {
		text = m.use(s, m.one(s.values...))
	} else if m.often(6) {
		text = m.one(s.values...)
	} else if m.often(4) {
		text = m.fill(m.one("<any>", "T(1)", "T('a')", "int(<x>)", "f64(<x>)", "T(<x>)"), map[string]string{"x": m.one(s.values...)})
	}
	m.add(s.in+"panic('')", s.in+"return %s", text)
}

// opens tells that the piece begins with a generic function, which is all that it has until now.
// There are some types for each of its type parameters.
func (m *maker) opens(names, generics, params []string, types ...[]string) {
	m.open = &openPiece{names: names, lines: len(m.lines), generics: generics, params: params}
	for range 3 {
		var each []string
		for _, list := range types {
			each = append(each, m.one(list...))
		}
		if !slices.ContainsFunc(m.open.types, func(x []string) bool { return slices.Equal(x, each) }) {
			m.open.types = append(m.open.types, each)
		}
	}
}

// uses calls the function that a piece has, or not: V looks at its body anyway if all its type
// parameters have constraints.
func (m *maker) uses(name, constraint string) {
	if m.often(60) {
		return
	}
	m.put("fn %s(%s) {", m.name("user"), pieceParams)
	for range 1 + m.IntN(2) {
		m.callOwn(name, constraint)
	}
	m.put("}")
}

func (m *maker) callOwn(name, constraint string) (typ string) {
	typ = m.typeFor(constraint)
	v, l := m.name("v"), m.name("l")
	m.put("\tmut %s := %s", v, m.valueOf(typ))
	m.put("\t%s := [%s]", l, m.valueOf(typ))
	explicit := ""
	if m.often(30) {
		explicit = "[" + typ + "]"
	}
	m.say("\t%s%s(%s, %s, %s, mut %s, {'a': %s}, %s)", name, explicit, m.valueOf(typ), v, l, v, m.valueOf(typ), pieceArgs)
	return typ
}

// statement writes something that a body does.
func (m *maker) statement(s *scope) {
	x := m.one(s.values...)
	in := s.in
	// inside writes statements with one more value.
	inside := func(more ...string) {
		t := *s
		t.in += "\t"
		t.depth++
		t.values = append(slices.Clone(s.values), more...)
		t.values = append(t.values, more...)
		for range 1 + m.IntN(2) {
			m.statement(&t)
		}
	}
	kind := m.IntN(30)
	if s.depth > 2 && kind >= 12 && kind < 24 {
		kind = m.IntN(6)
	}
	switch kind {
	default:
		m.say(in+"println(%s)", m.use(s, x))
	case 6:
		m.say(in+"_ = %s", m.use(s, x))
	case 7, 8:
		if len(s.muts) > 0 {
			m.change(s)
		}
	case 9: // a local that is of the type parameter too
		v := m.name("v")
		m.add(in+v+" := "+x, in+"%s := %s", v, m.fill(m.one("<x>", "<x>", "(<x>)", "xs[n]", "xs.first()", "xs.last()", "m['a']", "opt(<x>) or { <y> }", "if ok { <x> } else { <y> }", "[<x>, <y>][0]", "plain(<x>)", "plain[<T>](<x>)", "Cell{ item: <x> }.item", "Cell[<T>]{ item: <x> }.get()", "*(&<x>)", "xs.filter(ok)[0]", "match n { 1 { <x> } else { <y> } }", "longest(<x>, <y>)", "unsafe { <x> }"), map[string]string{"x": x, "y": m.one(s.values...), "T": s.param}))
		s.values = append(s.values, v, v)
	case 10:
		v := m.name("v")
		m.put(in+"mut %s := %s", v, x)
		s.values = append(s.values, v)
		s.muts = append(slices.Clone(s.muts), v, v)
	case 11: // what has its own type
		v := m.name("v")
		m.put(in+"mut %s := %s", v, m.one("0", "1.5", "'a'", "true", "[]int{}", "[]"+s.param+"{}", "p", "[]string{}"))
		m.say(in+"%s %s %s", v, m.one("=", "=", "+=", "<<", "-=", "*="), m.one(x, x, m.use(s, x)))
	case 12, 13:
		v := m.name("e")
		m.put("%s", in+m.fill(m.one("for <e> in xs {", "for <e> in xs {", "for _, <e> in xs {", "for <e> in [<x>, <y>] {", "for _, <e> in m {", "for k, <e> in m {", "for mut <e> in xs.clone() {", "for <e> in xs[1..] {", "if <e> := opt(<x>) {", "if <e> := xs[0] {", "for <e> in xs.filter(ok) {", "if mut <e> := opt(<x>) {", "for <e> in xs.reverse() {"), map[string]string{"e": v, "x": x, "y": m.one(s.values...)}))
		inside(v, v)
		m.put("%s", in+"}")
	case 14, 15: // the elements of an array
		switch m.IntN(4) {
		case 0:
			m.say(in+"println(%s)", "xs."+m.one("filter", "any", "all", "count")+"("+m.truth(s, "it")+")")
		case 1:
			m.say(in+"println(%s)", m.one("xs.map(|e| "+m.use(s, "e")+")", "xs."+m.one("filter", "any", "all")+"(|e| "+m.truth(s, "e")+")"))
		case 2:
			t := *s
			t.values = []string{"b"}
			m.say(in+"println(xs.sorted(%s))", m.one(m.truth(&t, "a"), m.truth(&t, "a"), "a < b", "a.name < b.name", "a.size() < b.size()", "a.str() < b.str()", "b < a"))
		case 3:
			m.say(in+"println(%s)", "xs.map("+m.use(s, "it")+").len")
		}
	case 16: // a function inside
		v := m.name("inner")
		m.put(in+"%s := fn %s(e %s) %s {", v, m.one("", "[n, ok, s, f] "), s.param, m.one("int", "string", "bool", s.param, "f64"))
		m.add(in+"\tpanic('')", in+"\treturn %s", m.fill(m.one("<x>", "1", "'a'", "true", "<x>.name", "<x>.size()", "<x> + <x>", "<x> == <x>", "int(<x>)", "<x>.str()", "f64(<x>)", "<x> * 2", "<x>.len"), map[string]string{"x": "e"}))
		m.put("%s", in+"}")
		m.say(in+"println(%s(%s))", v, x)
	case 17, 18, 19:
		m.branch(s, inside)
	case 20: // the type of a value when the program runs
		typ := m.of(s)
		switch m.IntN(5) {
		case 0:
			m.put(in+"match %s {", m.one("x", "x", x))
			m.add("", in+"\t%s { println(%s) }", typ, m.use(s, x))
			m.put("%s", in+"\telse {}")
			m.put("%s", in+"}")
		case 1:
			m.say(in+"println(%s is %s)", x, typ)
		case 2:
			m.say(in+"println(%s as %s)", x, typ)
		default:
			m.add(in+"if ok {", in+"if %s %s %s {", m.one("x", "x", x), m.one("is", "is", "!is"), typ)
			inside()
			m.put("%s", in+"}")
		}
	case 21:
		m.add(in+"if ok {", in+m.one("if %s {", "if %s {", "for ok && %s {", "if ok && %s {", "if !(%s) {"), m.truth(s, x))
		inside()
		m.put("%s", in+"}")
	case 22:
		m.put(in+"match %s {", x)
		m.add("", in+"\t%s { println(%s) }", m.one(m.one(s.values...), m.one(s.values...), "1", "'a'", "1.5", "1, 2", ".red", "n"), m.use(s, x))
		m.put("%s", in+"\telse {}")
		m.put("%s", in+"}")
	case 23: // what is given to another generic
		list := passes.of["any"]
		if len(s.gives) > 0 && m.often(70) {
			list = s.gives
		} else if m.often(50) {
			list = passes.of[m.one(passes.keys...)]
		}
		m.say(in+"println(%s)", m.fill(m.one(list...), map[string]string{"x": x, "y": m.one(s.values...), "T": s.param}))
	case 24:
		if s.depth > 0 {
			m.giveBack(s)
		} else {
			m.say(in+"println(%s)", m.use(s, x))
		}
	case 25:
		m.say(in+"%s", m.fill(m.one("assert <c>", "defer { println(<u>) }", "println('${<u>}')", "println([<x>, <y>])", "println({'a': <x>})", "println([<x>, 1])", "println([1, <x>])", "takes_int(<x>)", "takes_named(<x>)", "<x>.name = 'a'", "<x>.count = 1", "println(Person{ name: <x> })", "println(Cell[int]{ item: <x> })", "ns.index(<x>)", "println(ns.contains(<x>))", "println(xs.contains(<x>))", "println(xs.index(n))", "println(ms[<x>])", "println(ns[<x>])", "println(<T>(1))", "println(<T>(<x>))", "println([]<T>{len: 1})", "println([]<T>{}.len)", "println(map[<T>]int{})"), map[string]string{"x": x, "y": m.one(s.values...), "T": s.param, "u": m.use(s, x), "c": m.truth(s, x)}))
	}
}

// of is one of the types that a type parameter can be, most times.
func (m *maker) of(s *scope) string {
	if len(s.types) > 0 && m.often(80) {
		return m.one(s.types...)
	}
	return m.one("int", "f64", "string", "Person", "Circle", "[]int", "Shape", "Named", "u8", "bool", "Vec")
}

// test is what a $if asks about a type parameter.
func (m *maker) test(s *scope) string {
	x := m.one(s.param, s.param, "x", "y", m.one(s.values...))
	if strings.ContainsAny(x, "[.(") {
		x = s.param
	}
	switch m.IntN(12) {
	default:
		return x + " is " + m.of(s)
	case 5:
		return x + " !is " + m.of(s)
	case 6:
		return x + " in [" + m.of(s) + ", " + m.of(s) + "]"
	case 7:
		return x + " !in [" + m.of(s) + ", " + m.of(s) + "]"
	case 8, 9:
		return x + m.one(" is ", " is ", " !is ") + m.one("$int", "$float", "$struct", "$array", "$map", "$enum", "$alias", "$sumtype", "$interface", "$string", "$option", "$function")
	case 10:
		return x + " in [" + m.one("$int", "$float", m.of(s)) + ", " + m.one("$float", "$string", m.of(s)) + "]"
	}
}

func (m *maker) condition(s *scope) string {
	switch a, b := m.test(s), m.test(s); m.IntN(12) {
	case 0:
		return a + " || " + b
	case 1:
		return "(" + a + ") || (" + b + ")"
	case 2:
		return a + " && " + b
	case 3:
		return "!(" + a + ")"
	case 4:
		return "(" + a + ")"
	default:
		return a
	}
}

// branch writes a $if about the type parameter.
func (m *maker) branch(s *scope, inside func(...string)) {
	m.put(s.in+"$if %s {", m.condition(s))
	inside()
	for m.often(25) {
		m.put(s.in+"} $else $if %s {", m.condition(s))
		inside()
	}
	if m.often(60) {
		m.put("%s", s.in+"} $else {")
		inside()
	}
	m.put("%s", s.in+"}")
}

// branches writes a function with several type parameters, where what is returned is only wrong
// for some of the types.
func (m *maker) branches() {
	sets := []string{"Number", "Number", "Real", "Integer", "Word", "Seq", "Lists", "Drawn", "Mixed", "Addable", "Summed", "Units", "Text", "Truth", "Marked"}
	letters := []string{"A", "B", "C"}[:1+m.IntN(3)]
	var generics, takes []string
	var all []*scope
	for _, l := range letters {
		c := m.one(sets...)
		s := m.known(l, c)
		v := strings.ToLower(l) + "v"
		s.values, s.muts = []string{v}, nil
		all = append(all, s)
		generics = append(generics, l+" "+c)
		takes = append(takes, v+" "+l)
	}
	result := m.one("int", "int", "f64", "string", "[]int", letters[0], "bool", "Person")
	name := m.name("split")
	m.put("fn %s[%s](%s, %s) %s {", name, strings.Join(generics, ", "), strings.Join(takes, ", "), pieceParams, result)
	test := func() string {
		s := *all[m.IntN(len(all))]
		if slices.Contains(s.types, result) && m.often(60) {
			s.types = []string{result}
		}
		text := strings.NewReplacer("x is", s.values[0]+" is", "y is", s.values[0]+" is", "x !is", s.values[0]+" !is", "y !is", s.values[0]+" !is", "x in", s.values[0]+" in", "y in", s.values[0]+" in", "x !in", s.values[0]+" !in", "y !in", s.values[0]+" !in").Replace(m.condition(&s))
		if len(all) > 1 && m.often(20) {
			o := all[m.IntN(len(all))]
			text += m.one(" && ", " || ") + m.one(o.param, o.values[0]) + " is " + m.of(o)
		}
		return text
	}
	back := func(in string) {
		s := all[m.IntN(len(all))]
		text := s.values[0]
		if m.often(45) {
			text = map[string]string{"int": "n", "f64": "f", "string": "s", "[]int": "ns", "bool": "ok", "Person": "p"}[result]
			if text == "" {
				text = strings.ToLower(result) + "v"
			}
		} else if m.often(25) {
			text = m.fill(m.one("<x> + <x>", "<x> * 2", "-<x>", "<x>.len", "<x>[0]", "int(<x>)", "<x>.str()", "<x> + 1", "<x> % 2", "(<x> + <x>) / 2", "[<x>]", "<x> == <x>", "if ok { <x> } else { <x> }"), map[string]string{"x": text})
		}
		if len(all) > 1 && m.often(15) {
			text += m.one(" + ", " * ", " == ", " - ") + all[m.IntN(len(all))].values[0]
		}
		if m.often(25) {
			m.say(in+"println(%s)", text)
		} else {
			m.add(in+"panic('')", in+"return %s", text)
		}
	}
	var write func(in string, depth int)
	write = func(in string, depth int) {
		m.put(in+"$if %s {", test())
		if depth < 2 && m.often(45) {
			write(in+"\t", depth+1)
		} else {
			back(in + "\t")
		}
		if m.often(25) {
			m.put(in+"} $else $if %s {", test())
			back(in + "\t")
		}
		if m.often(40) {
			m.put("%s", in+"} $else {")
			if depth < 2 && m.often(20) {
				write(in+"\t", depth+1)
			} else {
				back(in + "\t")
			}
		}
		m.put("%s", in+"}")
	}
	write("\t", 0)
	m.say("\tpanic('')")
	m.put("}")
	var types [][]string
	for _, s := range all {
		types = append(types, s.types)
	}
	m.opens([]string{name}, []string{"[" + strings.Join(generics, ", ") + "]"}, letters, types...)
}

// instances writes a generic function without a constraint and what uses it. V looks at its body
// with the types of each use.
func (m *maker) instances() {
	c := m.constraint()
	s := m.known("T", c)
	name := m.name("instance")
	m.head(name, "[T]", s)
	for range 1 + m.IntN(3) {
		m.statement(s)
	}
	m.end(s)
	m.open = &openPiece{names: []string{name}, lines: len(m.lines), generics: []string{"[T]"}, params: []string{"T"}}
	m.put("fn %s(%s) {", m.name("user"), pieceParams)
	for range 1 + m.IntN(3) {
		m.open.types = append(m.open.types, []string{m.callOwn(name, c)})
	}
	m.put("}")
}

// method writes a generic struct and one of its methods.
func (m *maker) method() {
	c := m.constraint()
	name, own := m.typeName("M"), m.name("method")
	written := c
	if m.often(20) {
		written = ""
	}
	written = strings.TrimSpace("T " + written)
	m.put("struct %s[%s] {", name, written)
	m.put("mut:")
	m.put("\titem T")
	m.put("\titems []T")
	m.put("}")
	s := m.known("T", c)
	s.values = append(s.values, "w.item", "w.item", "w.items[0]", "w.items[n]")
	generics := m.one("", "", "", "[T]", "[U Number]", "[U]")
	by := m.one("w ", "w ", "mut w ", "w &")
	if by == "mut w " {
		s.muts = append(s.muts, "w.item", "w.item", "w.items[0]")
	}
	s.result = m.one("T", "int", "string", "bool", "", "[]T", "f64")
	extra := ""
	if strings.HasPrefix(generics, "[U") {
		extra = "u U, "
	}
	m.put("fn (%s%s[T]) %s%s%s%s%s) %s {", by, name, own, generics, ownParams, extra, pieceParams, s.result)
	for range 1 + m.IntN(3) {
		m.statement(s)
	}
	if extra != "" && m.often(50) {
		m.say("\tprintln(%s)", m.one("u + u", "u.str()", "u.len", "u * 2", "u < 1", "u % 2", "describe(u)", "longest(u, u)", "u == x", "u + x", "Cell{ item: u }"))
	}
	m.end(s)
	typ, second := m.typeFor(c), m.one("int", "f64", "string", "Person")
	m.opens([]string{own, name}, []string{"[" + written + "]", "[T]", "[U]", "[U Number]"}, []string{"T", "U"}, append(slices.Clone(s.types), typ), []string{second, "int"})
	if m.often(55) {
		return
	}
	m.put("fn %s(%s) {", m.name("user"), pieceParams)
	v, l := m.name("v"), m.name("l")
	m.put("\tmut %s := %s", v, m.valueOf(typ))
	literal := fmt.Sprintf("%s[%s]{ item: %s }", name, typ, v)
	if m.often(50) {
		literal = fmt.Sprintf("%s{ item: %s }", name, v)
	}
	m.put("\tmut %s := %s", l, literal)
	args := pieceArgs
	if extra != "" {
		args = m.valueOf(second) + ", " + args
	}
	explicit := ""
	if generics != "" && m.often(40) {
		explicit = "[" + m.one(typ, "int", "string", "Person") + "]"
	}
	m.say("\t%s.%s%s(%s, %s, [%s], mut %s, {'a': %s}, %s)", l, own, explicit, v, v, v, v, v, args)
	m.put("}")
}

// ownSet writes a sum type as the constraint of a function.
func (m *maker) ownSet() {
	groups := [][]string{
		{"int", "i64", "f64", "f32", "u8", "u32", "Meters", "Id"}, {"int", "i64", "i8", "u8", "Id", "rune", "usize", "isize"}, {"string", "Title", "rune"},
		{"[]int", "[]string", "[3]int", "Names", "[]Person", "string"}, {"map[string]int", "map[int]string", "Scores", "map[string]string", "Grid"},
		{"Person", "Worker", "Dog", "Named", "Boss", "Citizen"}, {"Vec", "Money", "Arrow", "int", "string", "Id"}, {"Person", "Rock", "Color", "Meters", "Sized"},
		{"Circle", "Square", "Shape"}, {"Shape", "Drawn", "Maybe[Person]"}, {"Color", "Perm"}, {"Cell[int]", "Cell[Person]", "Box[Person]", "Box[Dog]"}, {"Named", "Sized"}, {"bool", "int"}, {"&Person", "Person"}, {"?int", "int"}, {"fn (int) int", "Handler"},
	}
	good := []string{"number", "integer", "string", "array", "map", "name", "add", "size", "area", "any", "enum", "holder", "name", "any", "name", "any", "any"}
	k := m.IntN(len(groups))
	list := slices.Clone(groups[k])
	m.Shuffle(len(list), func(i, j int) { list[i], list[j] = list[j], list[i] })
	list = list[:min(len(list), 1+m.IntN(4))]
	if m.often(12) {
		if other := m.one(samples.keys...); !slices.Contains(list, other) {
			list = append(list, other)
		}
	}
	name := m.typeName("S")
	names := []string{name}
	m.put("type %s = %s", name, strings.Join(list, " | "))
	if m.often(25) { // inside another one
		outer := m.typeName("S")
		m.put("type %s = %s", outer, m.one(name+" | "+m.one("int", "Person", "string", "Shape", "u16"), name))
		name = outer
		names = append(names, name)
	}
	fn := m.name("body")
	s := m.known("T", "")
	s.types, s.good = list, slices.Clone(usesFor.of[good[k]])
	m.head(fn, "[T "+name+"]", s)
	for range 1 + m.IntN(3) {
		m.statement(s)
	}
	m.end(s)
	m.opens(append(names, fn), []string{"[T " + name + "]"}, []string{"T"}, list)
	if m.often(50) {
		return
	}
	m.put("fn %s(%s) {", m.name("user"), pieceParams)
	for range 1 + m.IntN(2) {
		typ := m.one(list...)
		if m.often(30) || len(samples.of[typ]) == 0 {
			typ = m.one(samples.keys...)
		}
		m.say("\t%s", m.passed(fn, typ))
	}
	m.put("}")
}

// passed calls the function of a piece with values of a type.
func (m *maker) passed(name, typ string) string {
	explicit := ""
	if m.often(30) {
		explicit = "[" + typ + "]"
	}
	v := m.name("v")
	return fmt.Sprintf("mut %s := %s; %s%s(%s, %s, [%s], mut %s, {'a': %s}, %s)", v, m.valueOf(typ), name, explicit, v, v, v, v, v, pieceArgs)
}

// ownInterface writes an interface and a struct that has what it asks for, or almost.
func (m *maker) ownInterface() {
	type member struct{ name, typ, params string }
	name, impl := m.typeName("I"), m.typeName("K")
	pool := []member{
		{"name", "string", "-"}, {"age", "int", "-"}, {"tags", "[]string", "-"}, {"boss", "?Person", "-"}, {"home", "&Person", "-"}, {"kind", "Color", "-"},
		{"size", "int", ""}, {"text", "string", ""}, {"add", "int", "n int"}, {"join", "string", "a string, b string"}, {"find", "?int", "s string"}, {"save", "!", ""}, {"each", "", "f fn (int) int"}, {"all", "[]int", "...int"}, {"pick", "Person", "p &Person"},
	}
	m.Shuffle(len(pool), func(i, j int) { pool[i], pool[j] = pool[j], pool[i] })
	list := pool[:1+m.IntN(3)]
	generic := m.often(25)
	arg, need := "", ""
	if generic {
		need, arg = "[T]", m.one("int", "string", "Person")
		list = append(slices.Clone(list), member{m.one("get", "take", "pair"), "T", m.one("", "", "a T")})
	}
	changes := m.often(20)
	write := func(x member, t string) string {
		typ, params := strings.ReplaceAll(x.typ, "T", t), strings.ReplaceAll(x.params, "a T", "a "+t)
		if x.params == "-" {
			return x.name + " " + typ
		}
		return strings.TrimSpace(fmt.Sprintf("%s(%s) %s", x.name, params, typ))
	}
	m.put("interface %s%s {", name, need)
	if changes {
		m.put("mut:")
	}
	for _, x := range list {
		m.put("\t%s", write(x, "T"))
	}
	if m.often(15) {
		m.put("\t%s", m.one("Named", "Sized", "NamedSized"))
	}
	m.put("}")
	// The struct has them, but some times one is not there or is another thing.
	fault := -1
	if m.often(55) {
		fault = m.IntN(len(list))
	}
	how := m.IntN(5)
	var methods []member
	inner := ""
	if m.often(20) {
		inner = m.typeName("K")
	}
	holder := impl
	if inner != "" {
		holder = inner
	}
	m.put("struct %s {", holder)
	if changes && how != 4 {
		m.put("mut:")
	}
	for i, x := range list {
		if i == fault {
			switch {
			case how == 0:
				continue
			case how == 1 && x.params != "-":
				x.params = strings.TrimPrefix(x.params+", more int", ", ")
			case how == 2 && x.params != "-":
				x.params = m.one("n i64", "a string", "a int, b int", "")
			case how == 3:
				if x.params = "-"; x.typ == "" || x.typ == "!" {
					x.typ = "int"
				}
			default:
				x.typ = m.one("int", "string", "f64", "?string", "[]int")
			}
		}
		if x.params != "-" {
			methods = append(methods, x)
			continue
		}
		field := write(x, arg)
		if strings.HasPrefix(strings.TrimPrefix(field, x.name+" "), "&") {
			field += " = unsafe { nil }"
		}
		m.put("\t%s", field)
	}
	m.put("}")
	for _, x := range methods {
		by := "v " + holder
		if changes || m.often(10) {
			by = "mut v " + holder
		} else if m.often(15) {
			by = "v &" + holder
		}
		m.put("fn (%s) %s { panic('') }", by, write(x, arg))
	}
	if inner != "" {
		m.put("struct %s { %s }", impl, inner)
	}
	constraint := name
	if generic {
		constraint += "[" + m.one(arg, arg, arg, "T", "int") + "]"
	}
	fn := m.name("needs")
	mut := ""
	if changes {
		mut = "mut "
	}
	m.put("fn %s[T %s](%sx T, y T) int {", fn, constraint, mut)
	for range 1 + m.IntN(2) {
		x := list[m.IntN(len(list))]
		if x.params == "-" {
			m.say("\tprintln(x.%s)", x.name)
			continue
		}
		args := map[string]string{"": "", "n int": "1", "a string, b string": "'a', 'b'", "s string": "'a'", "f fn (int) int": "twice", "...int": "1, 2", "p &Person": "&Person{}", "a T": m.one("y.get()", "1", "'a'", "Person{}")}[x.params]
		m.say("\tx.%s(%s)%s", x.name, args, map[bool]string{true: " or {}"}[x.typ == "!"])
	}
	if m.often(30) {
		m.say("\tprintln(x.%s)", m.one("name", "size()", "nope", "age", "text()", "str()"))
	}
	m.put("\treturn 1")
	m.put("}")
	m.put("fn %s(p Person) {", m.name("user"))
	v := m.name("v")
	m.put("\tmut %s := %s{}", v, impl)
	explicit := ""
	if m.often(25) {
		explicit = "[" + m.one(impl, impl, impl, "Person", "int", "&"+impl) + "]"
	}
	m.say("\tprintln(%s%s(%s%s, %s))", fn, explicit, mut, v, v)
	m.put("}")
}

// receiver writes calls of methods that repeat the type parameters of what they are called on.
func (m *maker) receiver() {
	if m.often(25) { // in a generic function, where the type of the receiver is that of each instance
		name := m.name("receives")
		typ := m.one("int", "string", "T", "Person")
		m.put("fn %s[T%s](c Cell[T], x T) int {", name, m.one("", "", "", " Number", " Named", " Word"))
		m.say("\tprintln(%s)", m.one("c.own["+typ+"]()", "c.own["+typ+"]()", "c.own()", "c.own_ref["+typ+"]()", "c.two["+typ+", int](1)", "c.two(x)", "(&c).own["+typ+"]()"))
		m.put("\treturn 1")
		m.put("}")
		m.put("fn %s(%s) {", m.name("user"), pieceParams)
		for range 1 + m.IntN(2) {
			of := m.one("int", "int", "string", "Person", "f64")
			m.say("\tprintln(%s(Cell[%s]{ item: %s }, %s))", name, of, m.valueOf(of), m.valueOf(of))
		}
		m.put("}")
		return
	}
	m.put("fn %s(%s) {", m.name("receives"), pieceParams)
	for range 1 + m.IntN(3) {
		typ := m.one("int", "int", "string", "Person", "f64")
		on := m.one("Cell{ item: "+m.valueOf(typ)+" }", "Cell["+typ+"]{ item: "+m.valueOf(typ)+" }", "Holder{}", "IntCell{ item: 1 }", "bp", "PersonBox{ item: p }")
		if strings.HasPrefix(on, "Holder") || strings.HasPrefix(on, "Int") {
			typ = "int"
		} else if on == "bp" || strings.HasPrefix(on, "PersonBox") {
			typ = "Person"
		}
		if m.often(30) {
			typ = m.one("int", "string", "bool", "Dog", "Person")
		}
		method := m.one("own()", "own["+typ+"]()", "own["+typ+"]()", "own["+typ+"]()", "own_ref["+typ+"]()", "own_ref()", "two('a')", "two["+typ+", string]('a')", "two["+typ+", int](1)", "two["+typ+", int]('a')", "get()", "get["+typ+"]()")
		v := m.name("v")
		m.put("\t%s := %s", v, on)
		m.say("\tprintln(%s.%s)", v, method)
	}
	m.put("}")
}

// declaration writes constraints that are not right, or that few use.
func (m *maker) declaration() {
	name, typ := m.name("declares"), m.typeName("D")
	r := map[string]string{"N": name, "S": typ}
	for line := range strings.SplitSeq(m.fill(m.one(
		"fn <N>[T Nope](x T) T { return x }",
		"fn <N>[T Nope[int]](x T) T { return x }",
		"struct <S>[T Nope] { x T }",
		"interface <S>[T Nope] { x T }",
		"type <S>[T Nope] = T | int",
		"type <S> = int | Nope\nfn <N>[T <S>](x T) T { return x }",
		"type <S>[T] = T | <S>[[]T]\nfn <N>[T <S>[int]](x T) T { return x }",
		"fn <N>[T Tree[Nope]](x T) T { return x }",
		"fn <N>[T <named>](x T) string { return x.str() }",
		"fn <N>[T <named>](x T, y T) bool { return x == y }",
		"fn <N>[T Named, U T](x T, y U) string { return x.name }",
		"fn <N>[T Named, U Holds[T]](x T, y U) string { return y.get().name }",
		"fn <N>[T Holds[U], U Named](x T, y U) string { return x.get().name + y.nope }",
		"fn <N>[T math.Nope](x T) T { return x }",
		"fn <N>[T io.Nope](x T) T { return x }",
		"fn <N>[T io.Writer](mut x T) int { return x.write([u8(1)]) or { 0 } }",
		"fn <N>[T io.Writer](mut x T) int { return x.read([u8(1)]) or { 0 } }",
		"fn <N>[T Tree[<anytype>]](x T) T { return x }",
		"fn <N>[T Box[<t Named>]](x T) string { return x.item.name }",
		"fn <N>[T Box[<t Named>]](x T) string { return x.get().nope }",
		"fn <N>[T Maybe[<t Named>]](x T) T { return x }",
		"fn <N>[T longest](x T) T { return x }",
		"fn <N>[T Person](x T) T { return T{} }",
		"fn <N>[T <named>](x T) int { return int(sizeof(T)) }",
		"fn <N>[T Named](x T) T { return T{ name: 'a' } }",
		"fn <N>[T Named]() string { return T.name }\nfn <N>_u() { println(<N>[<t Named>]()) }",
		"fn <N>[T Number]() T { return T(0) }\nfn <N>_u() { println(<N>[<t Number>]()) }",
		"fn <N>[T Number]() T { return T(0) }\nfn <N>_u() { println(<N>()) }",
		"fn <N>[T Named](xs ...T) int { return xs.len }\nfn <N>_u() { println(<N>(<v Named>, Person{})) }",
		"fn <N>[K Word, V Named](m map[K]V) int { return m.len }\nfn <N>_u() { println(<N>({<v Word>: Person{}})) }",
		"fn <N>[T Named](f fn (T) int) int { return 1 }\nfn <N>_u() { println(<N>(twice)) }",
		"fn <N>[T Number](f fn (T) int) int { return 1 }\nfn <N>_u() { println(<N>(twice)) }",
		"fn <N>[T Named](x &T) string { return x.name }\nfn <N>_u(p Person, rp &Person, n int) { println(<N>(<v &Person>)) }",
		"struct <S>[T Named, U Holds[T]] { a T\n b U }\nfn <N>_u(p Person) { println(<S>{ a: p, b: Cell{ item: <v Named> } }) }",
	), r), "\n") {
		// Those that use the values of a function get them.
		line = strings.Replace(line, "_u() {", "_u("+pieceParams+") {", 1)
		m.say("%s", line)
	}
}
