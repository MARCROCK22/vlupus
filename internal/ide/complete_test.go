package ide_test

import (
	"maps"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// offers completes at the ¦ of some code. The names in yes must be offered, each with its
// kind and detail if they follow it, and those in no must not.
type offers struct{ code, yes, no string }

func (c offers) check(t *testing.T, file, rest string) {
	t.Helper()
	code, after, _ := strings.Cut(c.code, "¦")
	dir := vtest.Write(t, "-- "+file+" --\n"+rest+code+after+"\n")
	got := map[string][]string{}
	if list := ide.Complete(cache.New(vtest.Config()), filepath.Join(dir, file), len(rest)+len(code)); list != nil {
		for _, it := range list.Items {
			what := kindNames[it.Kind]
			if it.Detail != "" && it.Detail != what {
				what += " " + it.Detail
			}
			got[it.Label] = append(got[it.Label], what)
		}
	}
	for want := range strings.SplitSeq(c.yes, ", ") {
		name, what, said := strings.Cut(want, ": ")
		found := got[name] != nil && !said
		for _, g := range got[name] {
			found = found || g == what
		}
		if want != "" && !found {
			t.Errorf("%s\n%s is offered as %q", c.code, want, got[name])
		}
	}
	for name := range strings.FieldsSeq(c.no) {
		if got[name] != nil {
			t.Errorf("%s\n%s must not be offered", c.code, name)
		}
	}
}

var kindNames = map[ide.ItemKind]string{
	ide.KindMethod: "method", ide.KindFunction: "function", ide.KindField: "field", ide.KindVariable: "variable", ide.KindModule: "module",
	ide.KindKeyword: "keyword", ide.KindEnumMember: "value", ide.KindConstant: "constant", ide.KindStruct: "struct", ide.KindType: "type",
}

// TestInserts writes a name as it is declared: V asks for the same @. Of the two with the name
// type in Twins, V only finds that of C, with an @.
func TestInserts(t *testing.T) {
	for code, want := range map[string]map[string]string{
		"struct Door {\n\tlock  int\n\t@type int\n}\n\nfn f(d Door) {\n\td.":                                                                {"lock": "", "type": "@type"},
		"struct C.Rec {\n\ttype u32\n}\n\nstruct Plain {\n\ttype string\n}\n\nstruct Twins {\n\tPlain\n\tC.Rec\n}\n\nfn f(t Twins) {\n\tt.": {"type": "@type"},
	} {
		path := filepath.Join(vtest.Write(t, "-- main.v --\n"+code+"\n}\n"), "main.v")
		got := map[string]string{}
		for _, it := range ide.Complete(cache.New(vtest.Config()), path, len(code)).Items {
			if _, ok := want[it.Label]; ok {
				got[it.Label] = it.Insert
			}
		}
		if !maps.Equal(got, want) {
			t.Errorf("%s\nit writes %q, not %q", code, got, want)
		}
	}
}

// TestOffersOnce looks for names that are declared twice, of which only one can be used.
func TestOffersOnce(t *testing.T) {
	for _, c := range []struct {
		code, name string
		kind       ide.ItemKind
	}{
		{"fn f(texts ...str¦) {}\n", "string", ide.KindType}, // builtin also has a struct
		{"import lib\n\nconst hidden = 'a'\n\nfn f() {\n\t_ = hid¦\n}\n-- lib/lib.v --\nmodule lib\n\n__global hidden int\n", "hidden", ide.KindConstant},
		{"module lib\n\nfn f() {\n\tlib¦\n}\n-- other/lib/lib.v --\nmodule lib\n", "lib", ide.KindModule}, // V does not import another one
	} {
		before, after, _ := strings.Cut(c.code, "¦")
		path := filepath.Join(vtest.Write(t, "-- main.v --\n"+before+after), "main.v")
		var got []ide.ItemKind
		for _, it := range ide.Complete(cache.New(vtest.Config()), path, len(before)).Items {
			if it.Label == c.name {
				got = append(got, it.Kind)
			}
		}
		if !slices.Equal(got, []ide.ItemKind{c.kind}) {
			t.Errorf("%s is offered as %v", c.name, got)
		}
	}
}

// TestOffersAfterDot completes a name that is not written yet in the middle of code.
func TestOffersAfterDot(t *testing.T) {
	const rest = `module main

import net.http

enum Color {
	red
	blue
}

struct Point {
	x int
	tags []string
	color Color
}

fn (p Point) where() Point {
	return p
}

`
	for _, c := range []offers{
		{"fn f(p Point) {\n\tprintln(p.¦.len)\n}", "x: field int, where", "println"},
		{"fn f(p Point) {\n\tprintln(p.where().¦.tags)\n}", "x, where", "println"},
		{"fn f(p Point) {\n\tif p.x == 1 || p.x > p.¦.len {}\n}", "x: field int, where", "println"},
		{"fn f(p Point) {\n\tassert !p.¦.len\n}", "x: field int, where", "println"},
		{"fn f(p Point) {\n\tif p.¦ in [1, 2] {}\n}", "x, tags", "println"},
		{"fn f(p Point) {\n\tif p.¦ is Point {}\n}", "x, tags", "println"},
		{"fn f(p Point) {\n\ty := p.¦ or { return }\n}", "x, tags", "println"},
		{"fn f(p Point) {\n\ty := p.¦ as int\n}", "x, tags", "println"},
		{"fn f(p Point) {\n\tif p.color == .¦ {}\n}", "red, blue", "x"},
		{"fn f(p Point) {\n\tif p.¦ {}\n}", "x, tags", "println"},
		{"fn f(p Point) {\n\tx := http.¦{}\n}", "Response", "println"},
		{"fn f(p Point, a []int) {\n\tx := a[p.¦..2]\n}", "x, tags", "println"},
		{"fn f(p Point, a []int) {\n\tx := a[1 + p.¦..]\n}", "x, tags", "println"},
		{"fn f(p Point, a []int) {\n\tx := a[1..p.¦]\n}", "x, tags", "println"},
		{"fn f(p Point) {\n\tfor i in 0 .. p.¦.len {}\n}", "x, tags", "println"},
		{"fn f(p Point) {\n\tfor i in 0 .. p.¦ {}\n}", "x, tags", "println"},
		{"fn f() {\n\tm := {\n\t\tColor.red: 1\n\t\t.¦: 2\n\t}\n}", "blue: value", ""},
	} {
		c.check(t, "main.v", rest)
	}
}

// TestOffersMembers checks what follows the dot after values and types of each kind.
func TestOffersMembers(t *testing.T) {
	const rest = `module main

struct Base {
	id int
}

struct Cat {
	Base
	name  string
	@type int
}

fn (c Cat) name() string {
	return c.name
}

fn (c Cat) @lock() {}

struct Dog {}

type Animal = Cat | Dog

fn (a Animal) legs() int {
	return 4
}

interface Named {
	name string
}

`
	for _, c := range []offers{
		{"fn f(c Cat) {\n\tc.¦\n}", "name: field string, name: method fn () string, id: field int, str: method fn () string, free, lock", "type_name legs"},
		{"fn f(c Cat) {\n\tc.@t¦\n}", "type: field int", "FILE id"},
		{"fn f(c Cat) {\n\tc.@¦\n}", "type, lock", "name"},
		{"fn f(cats []Cat) {\n\tcats.¦\n}", "str, len, first", "type_name key_bytes get"},
		{"fn f(ages map[string]int) {\n\tages.¦\n}", "str, len, keys", "key_bytes"},
		{"fn f(s string) {\n\ts.¦\n}", "len, str, trim_space", "secret is_lit"},
		{"fn f(n u24) {\n\tn.¦\n}", "hex: method fn () string, bin, str_base: method fn (int) string, str, free", "hex_full type_name"},
		{"fn (ages map[string]Cat) oldest() Cat {\n\treturn ages['a']\n}\n\nfn f(ages map[string]Cat) {\n\tages.¦\n}", "oldest: method fn () Cat, keys", ""},
		{"enum Color {\n\tred\n}\n\ntype Paint = Color\n\nfn f() {\n\tc := Paint.¦\n}", "red: value, from", ""},
		{"enum Color {\n\tred\n}\n\nstruct Pen {\n\tcolor Color = .¦\n\tname  ?string\n}", "red: value", ""},
		{"fn f(a Animal) {\n\ta.¦\n}", "legs, type_name, type_idx, str", "name"},
		{"fn f(a Animal) {\n\tif a is Cat {\n\t\ta.¦\n\t}\n}", "name, id, legs", ""},
		{"fn f(a Animal) {\n\tmatch a {\n\t\tCat, Dog { println(a¦) }\n\t}\n}", "a: variable Animal", ""},
		{"fn f(a Animal) {\n\tif a is Cat {\n\t\tf(a.¦.name)\n\t}\n}", "name, id, legs", ""},
		{"fn f(n Named) {\n\tn.¦\n}", "name: field string, type_name", ""},
		{"type Other = Named\n\nfn f(n Other) {\n\tn.¦\n}", "name: field string", "type_name type_idx"},
		{"type Other = Animal\n\nfn f(a Other) {\n\ta.¦\n}", "legs, type_name", ""},
		{"type Other = &Animal\n\nfn f(a Other) {\n\ta.¦\n}", "str, free", "type_name type_idx"},
		{"fn f(a &Animal) {\n\ta.¦\n}", "legs, type_name", ""},
		{"fn f(mut n Named) {\n\tif n is Cat {\n\t\tn.¦\n\t}\n}", "name: field string, type_name", "id"},
		{"fn f(mut n Named) {\n\tif mut n is Cat {\n\t\tn.¦\n\t}\n}", "id", ""},
		{"fn f(mut n Named) {\n\tmatch n {\n\t\tCat { n.¦ }\n\t\telse {}\n\t}\n}", "id", ""},
		{"fn f(mut a Animal) {\n\tif a is Cat {\n\t\ta.¦\n\t}\n}", "id", ""},
		{"fn f(n Named) {\n\tif n is Cat || n is Dog {\n\t\tn.¦\n\t}\n}", "name: field string", "legs"},
		{"fn f[T Named](n T) {\n\tn.¦\n}", "name: field string", "legs str"},
		{"fn f[T](x T) {\n\tx.¦\n}", "str", "name"},
		{"struct Box[T Named] {\n\titem T\n}\n\nfn (b Box[T]) f() {\n\tb.item.¦\n}", "name: field string", "legs str"},
		{"type Text = string | []int\n\nfn f[T Text](x T) {\n\tx.¦\n}", "len, str", "trim_space map"},
		{"type Text = string | []int\n\nfn f[T Text](x T) {\n\t$if T is string {\n\t\tx.¦\n\t}\n}", "len, trim_space", "map"},
		{"fn f[T]() {\n\tprintln(T.¦)\n}", "name: field string, idx: field int, unaliased_typ", "fields"},
		{"fn f[T]() {\n\t$for field in T.¦ {}\n}", "fields, methods, attributes, variants, values", ""},
		{"fn f(c Cat) {\n\tprintln(typeof(c).¦)\n}", "name: field string, idx", "trim_space"},
		{"fn f[T]() {\n\tprintln(typeof[T]().key_type.¦)\n}", "name, pointee_type", ""},
		{"fn f(c Cat) {\n\tprintln(typeof(c).name.¦)\n}", "trim_space", "idx"},
		{"fn f() {\n\tg := Cat.¦\n}", "name: method fn (Cat) string", "id"},
		{"const Cat.most = 9\nconst Dog.least = 1\n\nfn f() {\n\tg := Cat.¦\n}", "most: constant int, name: method fn (Cat) string", "id least"},
		{"type Pet = Cat\n\nconst Cat.most = 9\n\nfn f() {\n\tg := Pet.¦\n}", "most: constant int", "id"},
		{"const most = 9\n\nconst Cat.least = 1\n\nfn f() {\n\tg := ¦\n}", "most: constant int", "least"},
		{"const Ca¦.most = 9", "Cat: struct", "most"},
		{"fn f() {\n\tg := string.¦\n}", "trim_space: method fn (string) string", "len"},
		{"type Word = string\n\nfn f(words []Word) {\n\twords.¦\n}", "join, len, equals", "to_fixed_size"},
		{"fn f() {\n\tx := [1, 2].¦\n}", "to_fixed_size: method fn () [2]int, len", ""},
		{"fn f(row [2]int) {\n\trow.¦\n}", "len", "equals"},
		{"fn f(c Cat) {\n\tprintln(c.\n\t\tna¦)\n}", "name: field string", "none"},
		{"fn f(c Cat) {\n\tprintln(__offsetof(Cat, n¦))\n}", "name: field string", "name() none"},
		{"fn f() {\n\tunknown().filter(i¦)\n}", "it", ""},
		{"fn f[T](a Animal) {\n\t$for part in T.variants {\n\t\tif a is p¦ {}\n\t}\n}", "part", "println"},
		{"fn f[T](x T) {\n\t$for m in T.methods {\n\t\tx.$m¦\n\t}\n}", "m, method", "match embed_file"},
		{"fn f[T]() {\n\t$for part in T.fields {\n\t\t$for part in ¦part.attributes {}\n\t}\n}", "part: variable FieldData", ""},
	} {
		c.check(t, "main.v", rest)
	}
}

// TestOffersEnumValues completes values without their enum where V finds it.
func TestOffersEnumValues(t *testing.T) {
	const rest = `module main

enum Color {
	red
	blue
}

type Paint = Color | string

`
	for _, c := range []offers{
		{"enum Level {\n\tlow = 1\n\tsame = .¦\n}", "low", "red"},
		{"enum Level {\n\tlow = 1\n\tnext = .¦ + 1\n}", "low", "red"},
		{"fn f(s string) ?Color {\n\treturn match s {\n\t\t'r' { .¦ }\n\t\telse { none }\n\t} or { return none }\n}", "red, blue", ""},
		{"fn f(s string) ?Color {\n\treturn match s {\n\t\t'r' { .red }\n\t\telse { none }\n\t} or { return .¦ }\n}", "red, blue", ""},
		{"fn f(n int, mut list []Paint) {\n\tlist << match n {\n\t\t1 { Color.red }\n\t\telse { .¦ }\n\t}\n}", "red, blue", ""},
		{"fn f(n int) {\n\tx := if n == 1 { Color.red } else { .¦ }\n}", "red, blue", ""},
	} {
		c.check(t, "main.v", rest)
	}
}

// TestOffersAttributes completes the names in @[...].
func TestOffersAttributes(t *testing.T) {
	const names = "inline: keyword attribute, sql_type, _pack, if"
	for _, c := range []offers{
		{"@[¦]\nfn f() {}\n", names, "linux println"},
		{"@[inline; ¦]\nfn f() {}\n", names, "linux println"},
		{"struct A {\n\tx int @[primary; ¦]\n}\n", names, "linux println"},
		{"@[if ¦]\nfn f() {}\n", "linux: keyword flag, debug", "inline println"},
		{"@[if !li¦; inline]\nfn f() {}\n", "linux: keyword flag", "inline"},
		{"@[deprecated: ¦]\nfn f() {}\n", "", "inline linux"},
	} {
		c.check(t, "main.v", "module main\n\n")
	}
}

// TestOffersSeveral completes a value that is one of several variants: only what all of
// them have is there, and what the sum type has.
func TestOffersSeveral(t *testing.T) {
	const rest = `module main

struct Circle {
	name   string
	center []int
	radius int
}

struct Square {
	name   string
	center int
	side   int
}

struct Nothing {}

type Shape = Circle | Nothing | Square

fn shape() Shape {
	return Nothing{}
}

fn (c Circle) area() int {
	return c.radius
}

fn (s Square) area() int {
	return s.side
}

fn (s Square) corners() int {
	return 4
}

fn (s Shape) draw() {}

struct Box {
	inside Shape
}

interface Named {
	name string
	area() int
}

`
	const no = "radius side corners"
	for _, c := range []offers{
		{"fn f(s Shape) {\n\tmatch s {\n\t\tCircle, Square { println(s.¦) }\n\t\telse {}\n\t}\n}", "name: field string, center, area: method fn () int, draw: method fn ()", no},
		{"fn f(s Shape) {\n\tmatch s {\n\t\tCircle, Square { println(s.name.¦) }\n\t\telse {}\n\t}\n}", "len: field int", "name"},
		{"fn f(b Box) {\n\tmatch b.inside {\n\t\tSquare, Circle { println(b.inside.n¦) }\n\t\telse {}\n\t}\n}", "name: field string", no},
		{"fn f(n Named) {\n\tmatch n {\n\t\tSquare, Circle { println(n.¦) }\n\t\telse {}\n\t}\n}", "name: field string, area: method fn () int", no},
		{"fn f() {\n\tshape().¦\n}", "radius: field int, side: field int, draw", "name corners"},
		{"fn f(s Shape) {\n\tround := s is Circle\n\tif round && true {\n\t\ts.¦\n\t}\n}", "radius, draw", "side"},
		{"fn f(s Shape) {\n\tother := s !is Circle\n\tif other {\n\t\treturn\n\t}\n\ts.¦\n}", "radius, draw", "side"},
		{"fn f(s Shape) {\n\tmut round := s is Circle\n\tif round {\n\t\ts.¦\n\t}\n}", "draw", no},
		{"fn f(mut s Shape) {\n\tround := s is Circle\n\tif round {\n\t\ts.¦\n\t}\n}", "draw", no},
		{"fn f(s Shape) {\n\tif s is Circle || s is Square {\n\t\ts.¦\n\t}\n}", "draw", no},
		{"fn f(s Shape) {\n\tif s is Nothing || (s is Circle && s.¦) {}\n}", "draw, radius", "side"},
		{"fn f(s Shape) {\n\tmatch s {\n\t\tNothing { println(s.¦) }\n\t\telse {}\n\t}\n}", "draw", no + " name area"},
	} {
		c.check(t, "main.v", rest)
	}
}

// TestOffersInLiterals completes the fields of literals, with their names or without.
func TestOffersInLiterals(t *testing.T) {
	const rest = `module main

struct Circle {
	radius int
	@type  int
}

struct Square {
	side int
}

type Shape = Circle | Square

fn draw(count int, c Circle) {}

`
	for _, c := range []offers{
		{"fn f() {\n\tc := Circle{r¦}\n}", "radius: field int", ""},
		{"fn f() {\n\tc := Circle{radius: 1, t¦}\n}", "type: field int", "radius true"},
		{"fn f() {\n\tc := Shape(Circle{r¦})\n}", "radius", "side"},
		{"fn f(first int) {\n\tc := Circle{fi¦, 2}\n}", "first: variable int", ""},
		{"fn f(first int) {\n\tc := Circle{1, fi¦}\n}", "first: variable int", ""},
		{"fn f(first int) {\n\tc := Circle{radius: fi¦}\n}", "first: variable int", ""},
		{"fn f() {\n\tdraw(1, r¦)\n}", "radius: field int", ""},
		{"fn put(c Circle, s Square) {}\n\nfn f() {\n\tput(¦)\n}", "radius: field int", "side"},
		{"fn put(c Circle, s Square) {}\n\nfn f() {\n\tput(radius: 1, ty¦)\n}", "type: field int", "side"},
		{"fn put(c Circle, s Square) {}\n\nfn f(c Circle) {\n\tput(c, ¦)\n}", "side: field int", "radius"},
		{"fn put(c struct { wide int }) {}\n\nfn f() {\n\tput(w¦)\n}", "wide: field int", ""},
		{"fn f() {\n\tc := ?Circle{ r¦ }\n}", "radius: field int", ""},
		{"fn f(mut list []Circle) {\n\tlist.insert(0, r¦)\n}", "radius: field int", ""},
		{"struct Pair[T] {\n\tleft T\n}\n\nfn f() {\n\tp := Pair{ l¦ }\n}", "left: field T", ""},
		{"struct Pair[T] {\n\tleft T\n}\n\nfn f() {\n\tp := Pair[int]{ l¦ }\n}", "left: field int", ""},
		{"struct Pair[T] {\n\tleft T\n}\n\nfn left[T](p Pair[T]) T {\n\treturn p.left\n}\n\nfn f() {\n\tx := left(left: 'a')\n\tx¦\n}", "x: variable string", ""},
		{"fn f() {\n\tx := []int{¦}\n}", "len: field int, cap: field int, init: field int", "println"},
		{"fn f() {\n\tx := []string{len: 2, i¦}\n}", "init: field string", "if"},
		{"fn f() {\n\tx := [3]int{i¦}\n}", "init: field int", "len if"},
		{"fn f() {\n\tx := chan int{c¦}\n}", "cap: field int", "Circle"},
		{"fn f() {\n\tx := string{l¦: 1}\n}", "len: field int", ""},
		{"@[attribute]\nstruct Route {\n\tpath string\n}\n\n@[Route(p¦: '/')]\nfn f() {}", "path: field string", ""},
		{"struct Outer {\n\tRef\n}\n\ntype Ref = &Circle\n\nfn f() {\n\tx := Outer{ra¦}\n}", "radius: field int", ""},
		{"struct Outer {\n\tRound\n}\n\ntype Round = Circle\n\nfn f() {\n\tx := Outer{ra¦}\n}", "radius: field int", ""},
	} {
		c.check(t, "main.v", rest)
	}
}

// TestOffersNames completes names where only some can come, or where they come from
// somewhere special.
func TestOffersNames(t *testing.T) {
	const rest = `module main

import os

fn C.getpid() int

const typical = 1

`
	for _, c := range []offers{
		{"fn f() {\n\tprintln(@F¦)\n}", "FILE: constant string, FN", "f"},
		{"fn f(@type int) {\n\tprintln(@t¦)\n}", "type: variable int", "typical"},
		{"fn f() {\n\tx := $e¦\n}", "embed_file, env", "enum"},
		{"fn f() {\n\tx := $¦\n}", "sizeof, veb, res", "enum"},
		{"fn f() {\n\tx := $veb.¦\n}", "html: function", "sizeof f"},
		{"fn f[T]() {\n\t$if T is $s¦ {}\n}", "struct: keyword type, string, sumtype", ""},
		{"fn f() {\n\t$if l¦ {}\n}", "linux: keyword flag, little_endian", ""},
		{"fn f() {\n\t$if c_¦ {}\n}", "c_std: constant string", ""},
		{"fn f() {\n\tif l¦ {}\n}", "", "linux"},
		{"fn f() {\n\tif c_¦ {}\n}", "", "c_std"},
		{"fn f() {\n\tprintln(C¦)\n}", "C: module", "JS"},
		{"fn f() {\n\tprintln(C.g¦)\n}", "getpid: function fn () int", ""},
		{"fn is_old() bool {\n\treturn true\n}\n\nfn f(a bool) {\n\tif a || is¦() {}\n}", "is_old", ""},
		{"fn as_int() int {\n\treturn 1\n}\n\nfn f() {\n\tprintln(as¦())\n}", "as_int", ""},
		{"fn f() {\n\touter: for i in 0 .. 3 {\n\t\tfor {\n\t\t\tcontinue o¦\n\t\t}\n\t}\n}", "outer: keyword label", "os"},
		{"fn f() {\n\tagain:\n\tprintln('')\n\tgoto a¦\n}", "again: keyword label", "args"},
		{"fn f() {\n\tgoto a¦\n\tagain: for {}\n}", "again: keyword label", "args"},
		{"fn init(n int) {}\n\nfn f() {\n\ti¦\n}", "init: function fn (n int)", ""},
		{"struct Box[T] {}\n\nfn (b Box[T]) size() int {\n\treturn 1\n}\n\nfn (b Box[T]) twice() int {\n\treturn 2 * s¦\n}", "size: method fn () int", ""},
		{"struct Box {}\n\nfn (b Box) size() int {\n\treturn 1\n}\n\nfn (b Box) twice() int {\n\treturn 2 * s¦\n}", "", "size"},
		{"fn f(groups map[string][]int, it string) {\n\tif it := groups[¦] {}\n}", "it: variable string", ""},
		{"fn f(rows [2]int) {\n\tx := []typeof(r¦[0]){}\n}", "rows: variable [2]int", ""},
		{"struct Has {\n\timport    u¦\n}", "u8: type", "ui"},
		{"fn @implements() {}\n\nfn f() {\n\t@¦()\n}", "implements: function fn ()", "f"},
		{"fn init() {}\n\nfn main() {\n\t¦\n}", "println, main: module", "init"},
		{"fn f() {\n\tcount := 1\n\tg := fn [c¦] () {}\n}", "count: variable int", "continue"},
		{"fn f() {\n\tcount := 1\n\tg := fn [c¦\n}", "count: variable int", "continue"},
		{"fn f() {\n\tstruct Local {\n\t\tx int\n\t}\n\ty := L¦{}\n}", "Local: struct", ""},
		{"fn f() {\n\tstruct Local {\n\t\tx int\n\t}\n\ty := []L¦{}\n}", "Local: struct", ""},
	} {
		c.check(t, "main.v", rest)
	}
	c := offers{"fn f() {\n\tprintln(os.is¦('a'))\n}", "", "is_there"}
	c.check(t, "main.v", rest)
	c.yes, c.no = "is_there", ""
	c.check(t, "main_test.v", rest) // tests see the private names of other modules
	c = offers{"fn f() {\n\tex¦\n}", "exists: function fn (path string) bool", "is_there"}
	c.check(t, "script.vsh", "")
	c = offers{"fn f(x F¦) {}", "f64", "File"} // they need the name of the module
	c.check(t, "script.vsh", "")
	c = offers{"fn f() {\n\tz¦\n}", "zoo: module", ""}
	c.check(t, "zoo.v", "module zoo\n\n")
}

// TestOffersOfModules completes the names of a module: what is private in it can only be
// named as a type.
func TestOffersOfModules(t *testing.T) {
	const rest = `
-- v.mod --
Module {}
-- parts/parts.v --
module parts

pub const size = 3

const limit = parts.size + 1

struct Hidden {
pub:
	id int
}

pub struct Wheel {}

pub interface Part {}

pub type Some = Known(int) | Unknown

pub fn make() Hidden {
	return Hidden{}
}
`
	const types = "Hidden: struct, Wheel: struct"
	for _, c := range []offers{
		{"import parts\n\nfn f(x parts.¦) {}", types, "size make"},
		{"import parts\n\nfn f(x []parts.¦) {}", types, "size make"},
		{"import parts\n\nstruct Car {\n\twheels parts.¦[int]\n\tdoors  int\n}", types, "size make"},
		{"import parts\n\nfn f(x parts.Part) {\n\tif x is parts.¦ {}\n}", types, "size make"},
		{"import parts\n\nfn f(x parts.Part) {\n\tmatch x {\n\t\tparts.¦ {}\n\t\telse {}\n\t}\n}", types, ""},
		{"import parts\n\nfn f(x parts.Some) {\n\tif x is parts.Some.¦ {}\n}", "Known: value", "size None"},
		{"import parts\n\nfn f() {\n\tx := parts.¦\n}", "Wheel: struct, size: constant int, make", "Hidden limit"},
		{"import parts { ¦ }", "Wheel: struct, make", "Hidden size"},
		{"import parts {\n\tWheel,\n\t¦\n}", "make: function fn () parts.Hidden", "Hidden size println"},
		{"import parts {\n\tWheel,\n\tm¦,\n}\n", "make: function fn () parts.Hidden", "Hidden size println"},
		{"import parts {\n\tWheel,\n}\n\nfn f() {\n\tW¦\n}\n", "Wheel: struct", "Hidden"},
	} {
		c.code += rest
		c.check(t, "main.v", "module main\n\n")
	}
}

// TestOffersInline completes the fields of structs without a name.
func TestOffersInline(t *testing.T) {
	const rest = `module main

struct Base {
	id   int
	size int
}

struct Sized {
	Base
	size f64
	data struct {
		small u8
		deep  union {
			large u64
		}
	}
}

`
	for _, c := range []offers{
		{"type Many = []Base | []Sized\n\nfn f(m Many) {\n\tmatch m {\n\t\t[]Base, []Sized { m[0].¦ }\n\t}\n}", "id: field int", "data"},
		{"type Many = []Base | []Sized\n\nfn f(m Many) {\n\tmatch m {\n\t\t[]Base, []Sized {\n\t\t\tfor one in m { one.¦ }\n\t\t}\n\t}\n}", "id: field int", "data"},
		{"type Row = [2]Base\n\nfn f(row &Row) {\n\trow[0].¦\n}", "id: field int", ""},
		{"fn f(list []Base) {\n\tg := fn (x typeof(l¦)) {}\n}", "list: variable []Base", "g"},
		{"fn f(list []Base) {\n\tg := fn (x typeof(list[0].¦)) {}\n}", "id: field int", ""},
		{"fn f(list []Base) {\n\tg := fn (x int) {\n\t\tl¦\n\t}\n}", "", "list g"},
		{"fn f(s Sized) {\n\ts.data.¦\n}", "small: field u8, deep: field union", "size println"},
		{"fn f(s Sized) {\n\ts.data.deep.l¦\n}", "large: field u64", "small"},
		{"fn f(s Sized) {\n\tx := Sized{\n\t\tdata: struct {\n\t\t\ts¦: 1\n\t\t}\n\t}\n}", "small: field u8", "size"},
		{"fn f(arg struct { name string }) {\n\targ.¦\n}", "name: field string", "println"},
		{"fn f() {\n\tx := struct { a: 1, name: 'b' }\n\tx.¦\n}", "a: field int, name: field string, str", "println"},
		{"fn f() {\n\tx := Sized{\n\t\t¦\n\t}\n}", "size: field f64, Base: field Base, id: field int", ""},
		{"fn f() {\n\tx := Sized{\n\t\tBase: Base{}\n\t\t¦\n\t}\n}", "size: field f64, data", "Base id"},
	} {
		c.check(t, "main.v", rest)
	}
}

// TestOffersInTypeBranches completes values whose type V knows from what `$if` asks.
func TestOffersInTypeBranches(t *testing.T) {
	const rest = `module main

struct Point {
	x int
}

`
	for _, c := range []offers{
		{"fn f[T](val T) {\n\t$if T is Point {\n\t\tval.¦\n\t}\n}", "x: field int", ""},
		{"interface Shape {\n\tsides int\n}\n\nfn f[T](val T) {\n\t$if T is Shape {\n\t\tval.¦\n\t}\n}", "sides: field int, str", "type_name"},
		{"interface Shape {\n\tsides int\n}\n\nstruct Box[T] {\n\tall T\n}\n\nfn f(b Box[[]Shape]) {\n\tb.all.¦\n}", "len: field int", "sides"},
		{"interface Shape {\n\tsides int\n}\n\nfn f[T](list []T) {\n\t$if T is Shape {\n\t\tmade := T{}\n\t\tsame := list[0]\n\t\t¦\n\t}\n}", "made: variable T, same: variable T, list: variable []T", ""},
		{"interface Shape {\n\tsides int\n}\n\nstruct Box[T] {\n\titem T\n}\n\nfn (b Box[T]) first() T {\n\treturn b.item\n}\n\nfn f[T](b Box[T]) {\n\t$if T is Shape {\n\t\tb.¦\n\t}\n}", "item: field T, first: method fn () T", ""},
		{"interface Shape {\n\tsides int\n}\n\nfn f[T]() {\n\t$if T is Shape {\n\t\tmade := T{}\n\t\tmade.¦\n\t}\n}", "sides: field int, str", "type_name"},
		{"fn f[T](val T) {\n\t$if T is Point {\n\t\tother := val\n\t\tother.¦\n\t} $else {\n\t}\n}", "x: field int", ""},
		{"fn f[T](list []T) {\n\t$if T is Point && linux {\n\t\tlist[0].¦\n\t}\n}", "x: field int", ""},
		{"fn f[T](val T) {\n\t$match T {\n\t\tPoint { val.¦ }\n\t\t$else {}\n\t}\n}", "x: field int", ""},
		{"fn f[T](val T) {\n\t$if T is Point {\n\t}\n\tval.¦\n}", "str", "x"},
		{"fn f[T](val T) {\n\t$for f in T.fields {\n\t\t$if f.typ is Point {\n\t\t\tp := val.$(f.name)\n\t\t\tp.¦\n\t\t}\n\t}\n}", "x: field int", ""},
		{"fn f[T](val T) {\n\t$for f in T.fields {\n\t\t$if f is $map {\n\t\t\tf.¦\n\t\t}\n\t}\n}", "name: field string, attributes", ""},
		{"fn f() {\n\tname := $d('name', 'a')\n\tname.¦\n}", "len: field int", ""},
		{"const most = $if other ? {\n\tnot_here()\n} $else {\n\t'a'\n}\n\nfn f() {\n\tmost.¦\n}", "len: field int", ""},
		{"fn f(list []Point) {\n\tlist.sort_with_compare(|a, b| a.¦)\n}", "x: field int", ""},
	} {
		c.check(t, "main.v", rest)
	}
}

// TestOffersOnlyWhatIsThere looks for what V would refuse.
func TestOffersOnlyWhatIsThere(t *testing.T) {
	const lib = `
-- lib/lib.v --
module lib

__global hidden int

pub const size = 3

struct Secret {
	id int
}

pub struct Box {
	Secret
	key int
	run fn () = inside
pub:
	name   string
	secret Secret
}

fn (b Box) inner() {}

pub type Shape = Round(int) | Nothing

@[flag]
pub enum Flags {
	a
}

struct C.handle {}

pub struct Holder {
pub:
	handle C.handle
}

$if some_flag ? {
	fn maybe() {}
}

fn inside() {}

pub fn @lock() {}

pub fn open(size struct { wide int }) {}
-- lib/checks/lib_test.v --
module checks
`
	for _, c := range []offers{
		{"fn f(list [3]int) {\n\tlist.¦\n}", "len, contains, sorted, clone, first", "cap data free"},
		{"type Row = [3]int\n\nfn f(row Row) {\n\trow.¦\n}", "len, contains, clone, first, sorted", "cap free"},
		{"fn f(list [3]string) {\n\tlist.¦\n}", "join, join_lines, str", "free cap"},
		{"type Word = string\n\nfn f(list [3]Word) {\n\tlist.¦\n}", "len, str", "free join join_lines"},
		{"type Word = string\n\nfn f(list []Word) {\n\tlist.¦\n}", "join, free, equals", "join_lines"},
		{"type Byte = u8\n\nfn f(list []Byte) {\n\tlist.¦\n}", "hex, len", ""},
		{"type Words = []string\n\nfn f(list Words) {\n\tlist.¦\n}", "join, free, first", "equals"},
		{"type Jobs = []thread int\n\nfn f(list Jobs) {\n\tlist.¦\n}", "len", "wait"},
		{"type Name = &string\n\nfn f(name Name) {\n\tname.¦\n}", "len, str", "trim_space"},
		{"struct Dot {\n\tx int\n}\n\nfn (d Dot) far() {}\n\ntype Ref = &Dot\n\nfn f(d Ref) {\n\td.¦\n}", "x, str", "far"},
		{"fn f(n int) {\n\tn.¦\n}", "hex, str, free", ""},
		{"fn f(n &int) {\n\tn.¦\n}", "str, free", "hex"},
		{"type Count = int\n\nfn f(n Count) {\n\tn.¦\n}", "hex, str", ""},
		{"type Count = int\n\nfn f(n &Count) {\n\tn.¦\n}", "str, free", "hex"},
		{"type Word = string\n\nfn f(w Word) {\n\tw.¦\n}", "hex, len", ""},
		{"type Word = string\n\nfn f(w &Word) {\n\tw.¦\n}", "str, len", "hex"},
		{"fn f(list []int) {\n\tlist.¦\n}", "len", "get"},
		{"struct C.dot {\n\tx int\n}\n\nfn (d C.dot) far() {}\n\ntype Dot = C.dot\n\ntype Ref = &Dot\n\nfn f(d Ref) {\n\td.¦\n}", "x, far", ""},
		{"fn f(x ?int) {\n\ty := x or { ¦ }\n}", "x", "err"},
		{"fn f(x ?int) {\n\tif x == none {\n\t\treturn\n\t}\n\ty := x or { ¦ }\n}", "x", "err"},
		{"fn f(p voidptr) {\n\tp.¦\n}", "str", "free"},
		{"fn f() {\n\tnames := [1, 2]!.map('a')\n\tnames[0].¦\n}", "trim_space", ""},
		{"@[flag]\nenum Bits {\n\ta\n}\n\nfn f() {\n\tBits.¦\n}", "a, from, zero", "values"},
		{"enum Bits {\n\ta\n}\n\nfn f() {\n\tBits.¦\n}", "a, from", "values zero"},
		{"@[flag]\nenum Bits {\n\ta\n}\n\ntype Same = Bits\n\nfn f(b Same) {\n\tb.¦\n}", "str, has, set, clear_all", ""},
		{"interface Any {}\n\nfn f(x Any) {\n\tx.¦\n}", "free, type_name", "str"},
		{"interface Any {}\n\nfn f(x &Any) {\n\tx.¦\n}", "free, type_name, str", ""},
		{"interface Any {\n\tstr() string\n}\n\nfn f(x Any) {\n\tx.¦\n}", "str, type_name", ""},
		{"struct A {\n\tid int\n\ta int\n}\n\nstruct B {\n\tid int\n\ta string\n}\n\ntype Sum = A | B\n\nfn f(x Sum) {\n\tx.¦\n}", "id", "a"},
		{"struct A {\n\tid int\n}\n\nstruct B {\n\tid int\n}\n\ntype Sum = &A | B\n\nfn f(x Sum) {\n\tx.¦\n}", "str", "id"},
		{"type Lists = []int | []string\n\nfn f(x Lists) {\n\tx.¦\n}", "str", "len"},
		{"type Num = int | u8\n\nfn f[T Num](x T) {\n\tx.¦\n}", "str", "type_name type_idx"},
		{"fn f[T]() {\n\t$for v in T.values {\n\t\tv.¦\n\t}\n}", "name", "str free"},
		{"fn f[T]() {\n\t$for v in T.fields {\n\t\tv.¦\n\t}\n}", "name, str", "free"},
		{"fn f[T]() {\n\t$for v in T.variants {\n\t\tv.¦\n\t}\n}", "typ", "str free"},
		{"union C.either {\n\ta int\n}\n\nfn f(x C.either) {\n\tx.¦\n}", "a, free", "str"},
		{"import lib\n\nfn f() {\n\tlib.Flags.¦\n}" + lib, "a, from_string", "zero"},
		{"import lib\n\nfn f(h lib.Holder) {\n\th.handle.¦\n}" + lib, "free", "str"},
		{"const size = 'a'\n\nfn f() {\n\tsize.¦\n}", "len, trim_space", ""},
		{"const size = g('a', size.¦)\n\nfn g(a string, b int) string {\n\treturn a\n}", "len", "trim_space"},
		{"struct Copy implements IClone {}\n\nfn f(c Copy) {\n\tc.¦\n}", "clone", ""},
		{"struct Copy implements Other {}\n\nfn f(c Copy) {\n\tc.¦\n}", "str", "clone"},
		{"struct A {\n\tid int\n\ta int\n}\n\nstruct B {\n\tid int\n}\n\nstruct Both {\n\tA\n\tB\n}\n\nfn f(b Both) {\n\tb.¦\n}", "A, B, a", "id"},
		{"fn f() {\n\tsize := if true { ¦ } else { 1 }\n}", "f", "size"},
		{"fn f() {\n\tif size := g(¦) {\n\t}\n}", "f", "size"},
		{"fn f() {\n\t¦\n}\n\nfn testsuite_begin() {}", "f, u8", "testsuite_begin byte"},
		{"__global C.errno int\n\nfn f() {\n\tC.¦\n}", "errno: variable int", ""},
		{"__global C.errno int\n\nfn f() {\n\t¦\n}", "f", "errno"},
		{"import lib\n\nfn f(b lib.Box) {\n\tb.¦\n}" + lib, "name, secret", "key id Secret run inner"},
		{"import lib\n\nfn f(b lib.Box) {\n\tb.¦()\n}" + lib, "name, run: field fn ()", "key inner"},
		{"import lib\n\nstruct Mine {\n\tlib.Box\n}\n\nfn f(m Mine) {\n\tm.¦\n}" + lib, "key, inner: method fn ()", ""},
		{"import lib\n\nfn f(s lib.Shape) bool {\n\treturn s is lib.¦.Round\n}" + lib, "Shape: type", "hidden"},
		{"import lib\n\nfn f(b lib.Box) {\n\tb.secret.¦\n}" + lib, "free", "id str"},
		{"import lib\n\ntype Mine = lib.Box\n\nfn f(b Mine) {\n\tb.¦\n}" + lib, "name, key", "inner"},
		{"import lib\n\nfn f() {\n\tlib.¦\n}" + lib, "Box, size", "hidden inside maybe"},
		{"import lib\n\nfn f() {\n\th¦\n}" + lib, "hidden: variable int", ""},
		{"import lib\n\nfn f() {\n\tx := unsafe { lib.Box{k¦: 1} }\n}" + lib, "key: field int", ""},
		{"import lib\n\nfn f() {\n\tx := lib.Box{k¦: 1}\n}" + lib, "", "key"},
		{"import lib\n\nfn f() {\n\tlib.open(w¦: 1)\n}" + lib, "wide: field int", ""},
		{"import lib\n\nfn f[T]() {\n\t$for a in T.attributes {\n\t\t$if a is lib.Box { a.¦ }\n\t}\n}" + lib, "key: field int", ""},
		{"import lib { ¦ }" + lib, "Box", "size hidden"},
		{"import lib { Box, ¦ }" + lib, "Shape, open", "Box"},
		{"import lib { Box¦ }" + lib, "Box", ""},
		{"import lib { Box }\nimport lib as other { ¦ }" + lib, "Shape", "Box"},
		{"import lib { @lock¦ }" + lib, "lock", ""},
		{"import lib.¦" + lib, "", "checks"},
		// what follows the module's own name
		{"const one = 1\n\nstruct Two {}\n\nfn three() {}\n\nfn f() {\n\t_ = main.¦\n}", "one", "Two three"},
		{"fn f(main string) {\n\t_ = main.¦\n}", "len", "f"},
		{"struct Two {\n\tone string\n\ttwo string\n}\n\nconst main = Two{}\n\nconst one = 1\n\nfn f() {\n\t_ = main.¦\n}", "one: constant int, two: field string", "f"},
		{"fn f(x F¦) {}", "FnExitCb, FnSortCB", ""},
	} {
		c.check(t, "main.v", "")
	}
	for _, c := range []offers{
		{"const one = 1\n\nstruct Two {}\n\nfn three() {}\n\nfn f() {\n\t_ = main.¦\n}", "one, Two, three", "println"},
		{"struct Two {}\n\nfn f(x main.¦) {}", "Two", "f"},
	} {
		c.check(t, "main.v", "module main\n\n")
	}
	other := offers{"import lib\nimport other as _\n\nfn f(x ¦) {}", "string, lib", "FnSortCB FnExitCb _"}
	other.check(t, "lib.v", "module lib\n\n")
	part := offers{"fn f(x ¦) {}", "FnSortCB", ""}
	part.check(t, "part.v", "module builtin\n\n")
	list := offers{"fn test_f() {\n\t[1].¦\n}", "get, len", ""} // a test sees what is private
	list.check(t, "main_test.v", "")
	alone := offers{"fn test_f() {\n\t¦\n}\n-- more.v --\nmodule main\n\nfn helper() {}", "test_f", "helper"}
	alone.check(t, "main_test.v", "")
	alone.yes, alone.no = "test_f, helper", ""
	alone.check(t, "main_test.v", "module main\n\n")
	own := offers{"const one = 1\n\nfn test_f() {\n\t_ = main.¦\n}\n-- more.v --\nmodule main\n\nfn helper() {}", "one, helper", ""}
	own.check(t, "main_test.v", "module main\n\n")
	own = offers{"const one = 1\n\nfn test_f() {\n\t_ = main.¦\n}\n-- more.v --\nmodule main\n\nfn helper() {}\n\nfn main() {}", "one", "helper main"}
	own.check(t, "main_test.v", "module main\n\n")
	test := offers{"import lib\n\nfn test_f() {\n\tlib.¦\n}" + lib, "Box, hidden, inside", "maybe"}
	test.check(t, "main_test.v", "")
	test = offers{"import lib { ¦ }" + lib, "Box, inside", "hidden size"}
	test.check(t, "main_test.v", "")
}

// TestOffersForOthers completes in code for another platform or flag, which can use what is
// declared for them.
func TestOffersForOthers(t *testing.T) {
	const rest = `

fn open() {}

$if haiku {
	struct Handle {
		id int
	}

	fn (f File) attributes() int {
		return 0
	}

	fn open_haiku() Handle {
		return Handle{}
	}
}

struct File {}

$if fast ? {
	struct State {
		speed int
	}

	struct Engine {}

	fn Engine.new() Engine {
		return Engine{}
	}

	fn (e Engine) start() {}
} $else {
	struct State {}
}
-- lib/lib.v --
module lib

$if fast ? {
	pub fn quick() {}
}
`
	const usual = "-- gc_d_gcboehm.v --\nmodule main\n\nfn collect_all() {}\n"
	for _, c := range []offers{
		{"import lib\n\nfn f(x File) {\n\t$if haiku {\n\t\t¦\n\t}\n}" + rest, "open_haiku: function fn () Handle, open, Handle: struct, x", ""},
		{"import lib\n\nfn f(x File) {\n\t$if haiku {\n\t}\n\t¦\n}" + rest, "open", "open_haiku Handle"},
		{"import lib\n\nfn f(x File) {\n\t$if haiku {\n\t\tx.¦\n\t}\n}" + rest, "attributes: method fn () int", ""},
		{"import lib\n\nfn f(x File) {\n\tx.¦\n}" + rest, "str", "attributes"},
		{"import lib\n\nfn f[T](x T) {\n\t$if T is File {\n\t\t¦\n\t}\n}" + rest, "open", "open_haiku Handle"},
		{"import lib\n\nfn f[T](x T) {\n\t$if T is File && haiku {\n\t\t¦\n\t}\n}" + rest, "open, open_haiku", ""},
		{"import lib\n\nfn f(x File) {\n\t$if haiku {\n\t\topen_haiku().¦\n\t}\n}" + rest, "id: field int", ""},
		{"import lib\n\nfn f(x File) {\n\t$if fast ? {\n\t\tlib.¦\n\t}\n}" + rest, "quick: function fn ()", ""},
		{"fn f(s State) {\n\t$if fast ? {\n\t\ts.¦\n\t}\n}" + rest, "speed: field int", ""},
		{"fn f(s State) {\n\ts.¦\n}" + rest, "str", "speed"},
		{"fn f(list [3]int) {\n\t$if haiku {\n\t\tlist.¦\n\t}\n}" + rest, "len", "cap data"},
		{"type Words = []string\n\nfn f(list Words) {\n\t$if haiku {\n\t\tlist.¦\n\t}\n}" + rest + "-- words.js.v --\nmodule main\n\ntype Words = []string\n", "len", "equals"},
		{"fn f() {\n\t$if fast ? {\n\t\tEngine.¦\n\t}\n}" + rest, "new: function fn () Engine", ""},
		{"fn f() {\n\t$if fast ? {\n\t\tEngine.new().¦\n\t}\n}" + rest, "start: method fn ()", ""},
		{"fn f() {\n\t$if vgc ? {\n\t\t¦\n\t}\n}" + rest + usual, "open", "collect_all"},
		{"fn f() {\n\t$if vgc ? {\n\t} $else {\n\t\t¦\n\t}\n}" + rest + usual, "collect_all, open", ""},
	} {
		c.check(t, "main.v", "module main\n\n")
	}
	const systems = `
-- on_windows.c.v --
module main

fn draw(window int) {}

fn windows_only() {}

fn named(handle int) int {
	return 0
}

struct Pipe {
	handle int
}

fn Pipe.new() Pipe {
	return Pipe{}
}

fn (p Pipe) close() int {
	return 0
}
-- on_nix.c.v --
module main

fn named(path string) int {
	return 1
}

struct Pipe {
	file int
}

fn Pipe.new() Pipe {
	return Pipe{}
}

fn (p Pipe) close() int {
	return 1
}
-- on_solaris.c.v --
module main

fn draw() {}

fn solaris_only() {}
-- on_haiku.c.v --
module main

fn draw(window int, color int) {}

fn haiku_only() {}

$if arm64 {
	fn haiku_arm64() {}
}
-- on_d_fast.v --
module main

fn fast_only() {}
-- on_d_slow.v --
module main

fn slow_only() {}
-- on.js.v --
module main

fn in_browser() {}
-- other.v --
module main

fn theirs() {}

fn main() {}
`
	own, others := "path string", " windows_only"
	if vtest.Config().Target.OS == "windows" {
		own, others = "handle int", ""
	}
	for _, c := range []offers{
		{"fn main() {\n\t$if windows {\n\t\t¦\n\t}\n}" + systems, "draw, windows_only", "solaris_only haiku_only haiku_arm64 theirs in_browser"},
		{"fn main() {\n\tp := Pipe{}\n\t$if windows {\n\t\tp.¦\n\t}\n}" + systems, "close: method fn () int, handle: field int", "file"},
		{"fn main() {\n\t$if windows {\n\t\tPipe.¦\n\t}\n}" + systems, "new: function fn () Pipe", ""},
		{"fn main() {\n\t$if windows {\n\t\tn¦\n\t}\n}" + systems, "named: function fn (handle int) int", ""},
		{"fn main() {\n\tn¦\n}" + systems, "named: function fn (" + own + ") int", ""},
		{"fn main() {\n\t$if msvc {\n\t\t¦\n\t}\n}" + systems, "draw, windows_only", "solaris_only haiku_only"},
		{"$if macos {\n\tfn C.make(mode u16) int\n} $else {\n\tfn C.make(mode u32) int\n}\n\nfn main() {\n\t$if macos {\n\t\tC.¦\n\t}\n}" + systems,
			"make: function fn (mode u16) int", ""},
		{"fn main() {\n\t$if solaris {\n\t\t¦\n\t}\n}" + systems, "draw, solaris_only", "windows_only haiku_only haiku_arm64 theirs"},
		{"fn main() {\n\t$if haiku && amd64 {\n\t\t¦\n\t}\n}" + systems, "draw, haiku_only", "windows_only haiku_arm64"},
		{"fn main() {\n\t$if haiku && fast ? {\n\t\t¦\n\t}\n}" + systems, "draw, haiku_only, haiku_arm64", "windows_only"},
		{"fn main() {\n\t$if fast ? {\n\t\t¦\n\t}\n}" + systems, "main, fast_only", "solaris_only haiku_only theirs slow_only" + others},
	} {
		c.check(t, "main.v", "module main\n\n")
	}
	left := offers{"fn f() {\n\t¦\n}\n-- sys_linux.c.v --\nmodule sys\n\nfn linux_only() {}\n-- sys_windows.c.v --\nmodule sys\n\nfn windows_only() {}\n" +
		"-- sys.c.v --\nmodule sys\n\nfn everywhere() {}\n-- sys_macos.c.v --\nmodule sys\n\nfn macos_only() {}", "f, everywhere", "linux_only windows_only macos_only"}
	left.check(t, "sys_default.c.v", "module sys\n\n") // the one that the others leave
}

// TestOffersOfTheBackend completes the methods of a map with those of the file that V reads
// instead of map.v.
func TestOffersOfTheBackend(t *testing.T) {
	const code = "fn test_map() {\n\tm := {\n\t\t'a': 1\n\t}\n\t$if windows {\n\t\tm."
	cfg := vtest.Config()
	cfg.VRoot = vtest.Write(t, `
-- vlib/builtin/builtin.v --
module builtin

pub struct string {}
-- vlib/builtin/map_d_v3_backend.v --
module builtin

pub struct map {}

fn (m &map) place() int {
	return 0
}
-- vlib/builtin/map.v --
module builtin

pub struct map {}

fn (m &map) old_place() int {
	return 0
}
-- maps_test.v --
`+code+"\n\t}\n}\n")
	got := map[string]bool{}
	for _, it := range ide.Complete(cache.New(cfg), filepath.Join(cfg.VRoot, "maps_test.v"), len(code)).Items {
		got[it.Label] = true
	}
	if !got["place"] || got["old_place"] {
		t.Errorf("it offers %v", got)
	}
}

// TestOffersOfTheFile completes a name that two files declare with the one of the file.
func TestOffersOfTheFile(t *testing.T) {
	c := offers{`module lib

fn half(a int) int {
	return a / 2
}

fn f() {
	hal¦
}
-- lib/half.amd64.v --
module lib

fn half(n int) int {
	return n / 2
}
`, "half: function fn (a int) int", ""}
	c.check(t, "lib/half.v", "")
}

// TestOffersOfC completes names of C, which any module of the program can declare.
func TestOffersOfC(t *testing.T) {
	c := offers{`import lib

fn f() {
	C.¦
}
-- lib/lib.v --
module lib

import lib.low
-- lib/low/low.v --
module low

fn C.load(voidptr) u32

fn JS.save(int) int
-- other/other.v --
module other

fn C.store(voidptr)
`, "load: function fn (voidptr) u32", "store save"}
	c.check(t, "main.v", "module main\n\n")
}

// TestOffersOfTwins makes sure that of two fields with the same name the one that V takes with an
// @ is offered after it.
func TestOffersOfTwins(t *testing.T) {
	const rest = `module main

struct C.Rec {
	type u32
}

struct Plain {
	type string
}

struct Twins {
	Plain
	C.Rec
}

`
	for _, c := range []offers{
		{"fn f(t Twins) {\n\tt.@t¦\n}", "type: field u32", ""},
		{"fn f(t Twins) {\n\tt.¦\n}", "type: field u32", ""}, // written with its @
		{"fn f() {\n\tprintln(Twins{ @t¦ })\n}", "type: field u32", ""},
		{"fn f() {\n\tprintln(Twins{ t¦ })\n}", "type: field string", ""},
	} {
		c.check(t, "main.v", rest)
	}
}

// TestOffersInSQL completes the words of a block of SQL.
func TestOffersInSQL(t *testing.T) {
	const rest = `module main

struct User {
	id   int
	name string
}

struct Filter {
	user User
}

fn people() []User {
	return []
}

enum Size {
	small
	large
}

struct Box {
	size Size
}

fn (b Box) sized(s Size) string {
	return ''
}

const known = 'a'
__global nearby = 'b'

`
	for _, c := range []offers{
		{"fn f(db int) {\n\tsql db {\n\t\ts¦\n\t}!\n}", "select: keyword, set", ""},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from U¦\n\t}!\n}", "User: struct", ""},
		{"fn f(db int, name string) {\n\tx := sql db {\n\t\tselect from User where n¦ == 1\n\t}!\n}", "name: field string, name: variable string", ""},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where id > 1\n\t}!\n\tprintln(x[0].¦)\n}", "name: field string", "len"},
		{"struct Row[T] {\n\tdata T\n}\n\nfn f(db int) {\n\tx := sql db {\n\t\tselect from Row[int]\n\t}!\n\tprintln(x[0].¦)\n}", "data: field int", ""},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect distinct name from User\n\t} or { return }\n\tprintln(x.¦)\n}", "len", "name"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect count from User\n\t}!\n\tprintln(x¦)\n}", "x: variable int", ""},
		{"fn f(db int, a Filter) {\n\tx := sql db {\n\t\tselect from User where id == a.¦\n\t}!\n}", "user: field User", "id select"},
		{"fn f(db int, a Filter) {\n\tx := sql db {\n\t\tselect from User where id == a.user.i¦\n\t}!\n}", "id: field int", "user"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where name == people().¦\n\t}!\n}", "last, len", "id select"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where name == people()[0].¦.to_upper()\n\t}!\n}", "name: field string", "to_upper select"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where name == '(' + (people())[0].n¦ && id == 1\n\t}!\n}", "name: field string", ""},
		{"fn f(db int) {\n\tsql db {\n\t\tupdate User set id = 1, name = people()[0].name.¦ where id == 1\n\t}!\n}", "to_upper, len", "id"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from Box where size == .¦\n\t}!\n}", "small: value, large", "size"},
		{"fn f(db int, b Box) {\n\tx := sql db {\n\t\tselect from User where name == b.sized(.¦)\n\t}!\n}", "small: value, large", "size"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from Box where size == Size.¦\n\t}!\n}", "small: value, large", "size"},
		{"fn f(db int, name string) {\n\tx := sql db {\n\t\tselect from User where name == ¦\n\t}!\n}", "name: variable string, nearby: variable string", "known id"}, // V looks for no constant
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where id == 1 && name like k¦\n\t}!\n}", "", "known"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where name in [k¦]\n\t}!\n}", "known: constant string", ""},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where id > 1 limit k¦\n\t}!\n}", "known: constant string", ""},
		{"fn f(db int) {\n\tsql db {\n\t\tupdate User set name = k¦ where id == 1\n\t}!\n}", "known: constant string", ""},
		{"fn f(db int, rows []User) {\n\tsql db {\n\t\tupdate User set name = rows.n¦ where id == rows.id\n\t}!\n}", "name: field string", ""},
		{"fn f(filter User) {\n\twhere := {\n\t\tif title := filter.name {\n\t\t\tname == t¦\n\t\t},\n\t}\n\tx := 'sql'\n}", "title: variable string", ""},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where User.¦ == 1\n\t}!\n}", "id: field int", "size"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User\n\t\tselect from Box where ¦\n\t}!\n}", "size: field Size, order: keyword", "id"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User\n\t\tselect ¦\n\t}!\n}", "id: field int, from: keyword", "size"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where id in (select ¦ from Box)\n\t}!\n}", "size: field Size", "id"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where id in (select size from Box where ¦\n\t}!\n}", "size: field Size", "id"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where id in (select size from Box) && ¦\n\t}!\n}", "id: field int, union: keyword", "size"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect id from User union select size from Box where ¦\n\t}!\n}", "size: field Size", "id"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect ¦ from Box\n\t}!\n}", "size: field Size, count: keyword", "id"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User join Box on User.id == Box.¦\n\t}!\n}", "size: field Size", "id"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where id == 1 order by ¦\n\t}!\n}", "id: field int, desc: keyword", "size"},
		{"fn f(db int) {\n\tx := sql db {\n\t\tselect from User where id is n¦\n\t}!\n}", "none: keyword", ""},
		{"fn f(db int, some bool) {\n\tx := sql db {\n\t\tdynamic select from Box where {\n\t\t\tif some {\n\t\t\t\ts¦\n\t\t\t}\n\t\t}\n\t}!\n}", "size: field Size, some: variable bool", "id"},
		{"fn f(db int, some bool) {\n\tx := sql db {\n\t\tdynamic select from Box where if some {\n\t\t\ts¦\n\t\t}\n\t}!\n}", "size: field Size, some: variable bool", "id"},
		{"fn f(db int, some bool) {\n\tx := sql db {\n\t\tdynamic select from Box where {\n\t\t\tif some {\n\t\t\t\tsize == .¦\n\t\t\t}\n\t\t}\n\t}!\n}", "small: value, large", "size"},
		{"struct Kept {\n\tid int\n\tkey string @[skip]\n\town string @[sql: '-']\n\tnick string @[sql: 'other']\n}\n\nfn f(db int) {\n\tx := sql db {\n\t\tselect from Kept where ¦\n\t}!\n}", "id: field int, nick: field string", "key own"},
		{"fn f(db int, some bool) {\n\tfilter := {\n\t\tif some {\n\t\t\tid == 1\n\t\t},\n\t\tif !some {\n\t\t\tn¦\n\t\t}\n\t}\n\tx := sql db {\n\t\tdynamic select from User where filter\n\t}!\n}", "name: field string", "size"},
	} {
		c.check(t, "main.v", rest)
	}
}

// TestOffersEmbedded completes what a file that is put in the program has.
func TestOffersEmbedded(t *testing.T) {
	c := offers{"fn f() {\n\tx := $embed_file('a.txt')\n\tprintln(x.¦)\n}\n" + `
-- v.mod --
Module {}
-- v/embed_file/embed_file.v --
module embed_file

pub struct EmbedFileData {
	path string
pub:
	len int
}

pub fn (d EmbedFileData) to_string() string {
	return d.path
}
`, "len: field int, to_string: method fn () string", "path"}
	c.check(t, "main.v", "")
	for code, all := range map[string]string{"$embed_file('a.txt', .¦)": "gzip: value, none: value, zlib: value", "$embed_file('a.txt', .z¦)": "zlib: value"} {
		offers{"fn f() {\n\tx := " + code + "\n}\n", all, "f"}.check(t, "main.v", "")
	}
}

// TestOffersImports completes the path of an import.
func TestOffersImports(t *testing.T) {
	const files = `
-- v.mod --
Module {}
-- parts/kinds.v --
module parts
-- parts/tests/wheel/wheel.v --
module wheel
-- parts/docs/index.txt --
nothing to import
-- samples/Not_a_module/main.v --
module main
-- samples/x/x.v --
module x
-- samples/past/past.v --
@[deprecated]
@[deprecated_after: '2020-01-31']
module past
`
	for _, c := range []offers{
		{"import ¦" + files, "parts: module, os: module, samples: module", "docs tests"},
		{"import samples.¦" + files, "x: module", "Not_a_module past"},
		{"fn f() {\n\tpas¦\n}" + files, "", "past"},
		{"fn f() {\n\tprintln('\nimport par¦\n')\n}" + files, "", "parts"},
		{"import parts.¦" + files, "tests: module", "docs wheel"},
		{"import parts.tests.¦" + files, "wheel: module", "docs"},
	} {
		c.check(t, "main.v", "")
	}
	own := offers{"fn test_one() {\n\tpar¦\n}" + files, "parts: module import parts", ""}
	own.check(t, "parts/parts_test.v", "")
	own = offers{"import ¦" + files, "parts: module", ""}
	own.check(t, "parts/parts_test.v", "")
	own = offers{"import ¦" + files, "os: module, parts: module", ""} // it can import what is below it
	own.check(t, "parts/parts.v", "module parts\n\n")
	beside := offers{"import ¦\n-- app/kinds.v --\nmodule kinds", "kinds: module", "main"}
	beside.check(t, "app/main.v", "module main\n\n")
	own.check(t, "parts/parts_test.v", "module parts\n\n")
}
