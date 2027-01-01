package syntax

import (
	"fmt"
	"slices"
	"strings"
	"testing"
)

// What V 0.5.3 refuses, with the place of the first error between « and ».
var (
	refusedDecls = []string{
		"module\n«main»\n",
		"module a«.»b\n",
		"import a as «_b»\n",
		"x := 1\nfn «f»() {}\n",
		"fn main() {}\n«x := 1»\n",
		"$f(1)\nfn g() {}\nx := 1\n$f(1)\nfn «h»() {}\n",
		"fn f(a «[8]int{packed: true}») {}\n",
		"fn «dump»(a int) {}\n",
		"struct «match» {\n}\n",
		"@[inline; «inline»]\nfn f() {}\n",
		"«@[]»\nfn f() {}\n",
		"@[foo:«]»\nfn f() {}\n",
		"const a «=»\n",
		"const «const» a = 1\n",
		"fn f() «{»\nmatch a {\n1 {\nif b c()\n}\nelse {\nd()\n}\n}\n}\n",
		"type «=» int\n",
		"type «type» Aa = int\n",
		"fn f( (a «int») {}\n",
		"fn («(»a Aa) f() {}\n",
		"fn f() [2]int «[»int {}\n",
		"@[inline] «@[»heap]\nfn f() {}\n",
		"struct Foo {\n\ta int @[json: b;«]»\n}\n",
		"__global «array» [16]int\n",
		"__global ( a «)»\n",
		"fn f[«Abc»]() {}\n",
		"fn f[«a»]() {}\n",
		"fn f[T, «T»]() {}\n",
		"fn f[A, B, D, E, F, G, H, I, J, «K»]() {}\n",
		"fn f[T «is» Named]() {}\n",
		"fn f[T Named «|» Other]() {}\n",
		"interface «A» {\n}\n",
		"interface Foo {\n\tf«[T»]()\n}\n",
		"interface Foo {\n\tf()\n\t«f»()\n}\n",
		"interface Foo {\n\t«@[deprecated]»\n\tf()\n}\n",
		"interface Foo {\n\t«@[unsafe; deprecated]»\n\tf()\n}\n",
		"interface Foo {\n\t@[unsafe]\n\t«@[deprecated]»\n\tf()\n}\n",
		"interface Foo {\n\t«@[unsafe]»\n\ta int\n}\n",
		"interface Foo {\n\t«@[unsafe]»\n\tBar\n}\n",
		"interface Foo {\n\ta int «@[json: 'b']»\n}\n",
		"interface Foo {\n\tf() «@[unsafe]»\n}\n",
		"type «A» = int | string\n",
		"type Foo = «Foo»\n",
		"type Foo = int | «none»\n",
		"type Foo = Num(int) | «string»\n",
		"type Foo = Num(int) | «Num»(string)\n",
		"type Foo = «num»(int) | Empty\n",
		"type Foo = «Empty()» | Full(int)\n",
		"type Foo = «Pair(int, int)» | Full(int)\n",
		"type Foo = fn («Foo») string\n",
		"type «Foo» = fn (T) int\n",
		"fn (a Foo) «!=»(b Foo) bool {\n\treturn true\n}\n",
		"fn (a Foo) «^»(b Foo) Foo {\n\treturn a\n}\n",
		"«@[export: 'a']»\nfn f[T]() {}\n",
		"«@[export: 'a']»\nfn C.f()\n",
		"fn f() («mut» Foo) {}\n",
		"fn f() ?«mut» Foo {}\n",
		"fn C.f() «{»}\n",
		"fn f(«int») {}\n",
		"fn f(«sql» string) {}\n",
		"fn f(«mut a ...string») {}\n",
		"fn f(«a» ...int, b int) {}\n",
		"fn f(«a» ...int,) {}\n",
		"type Foo = fn («mut ...string»)\n",
		"fn f()«[»\n",
		"module main\n\n«a» const b = 1\n", "«a» fn f() {}\nfn g() {}\n", "fn f(«a» ]string) {}\n",
		"fn f(a int «=» 2, b int) int {\n\treturn a\n}\n", "interface Foo {\n\tf(a int «=» 2) int\n}\n", "type Foo = fn (a int «=» 2, b int) int\n",
		"fn f() ?string «|» int {\n}\n", "fn f() (string, int) «|» string {\n}\n", "fn f(a string «|» int) {}\n", "interface Foo {\n\ta string«|»int\n}\n",
		"module main «os»\nfn main() {}\n", "fn (a Foo) «Foo».new() Foo {\n\treturn a\n}\n", "fn f[T](a T) «[T]» {\n\treturn a\n}\n",
		"struct Foo {\n\t«c».close int\n}\n", "struct Foo {\n«#line 1 \"a\"»\n\ta int\n}\n", "«$»fn f() {}\n", "«$»",
		"fn f(1 a «b») {}\n",
		"fn f(«A» int) {}\n", "fn f(a, «B» Foo)\n", "fn (a A) + («B» A) A {\n}\n",
		"import a «b»\n", "import a.b as c«,» d\n", "import a { b } «c»\nimport d\n",
		"\n«#!/usr/bin/env v»\n",
		"«#flag»\n",
		"«#line abc»\n",
		"«#line 0»\n",
		"«#line 12 a.b»\n",
		"«#line 12 \"a»\n",
		"«#line 12 \"a\" b»\n",
		"struct Foo {\n\ta «mut» string\n}\n",
		"struct Foo {\n\ta Bar @[required] «=» .b\n}\n",
		"struct Foo {\n\ta «&[]»int\n}\n",
		"struct Foo {\n\ta int\n\t«Bar»\n}\n",
		"struct Foo {\npub:\n\t«Bar»\n}\n",
		"struct Foo {\n\tBar\n\t«Bar»\n}\n",
		"struct Foo {\n\tBar\n\t«mod.Bar»\n}\n",
		"struct Foo {\n\t«@[skip]»\n\tBar\n}\n",
		"struct Foo {\n\tBar «[»skip]\n}\n",
		"struct Foo {\n\tBar @[skip]\n\t«Baz»\n}\n",
		"struct Foo {\n\tmod.Bar «@[skip]»\n\tBaz\n}\n",
		"struct C.Foo {\n\t«Bar»\n}\n",
		"struct Foo {\n\ta int @[b; «b»]\n}\n", "struct Foo {\n\ta int ['b'; c; «c»]\n}\n",
		"fn f(«a» ...int, b int) {}\n", "fn f(«a» ...int, ) {}\n",
	}
	refusedCode = []string{
		"0b11«2»", "0o11«8»", "0x1«g»2", "«0x»", "1«_»_000", "1_000«_»", "0x«_»1", "«3a»", "«1e»", "1e2«.»5", "1.2«.»3",
		"«``»", "«`ab`»", "`«\\j»`", "'«\\j»'", "'«\\x»g'", "'«\\u»345'", "'«\\uD8FF»'", "'${a}«\\j»'",
		"a - «-» -5", "a - «-»(((-5)))", "a[0]«?»", "f(«?»)",
		"Foo{\n\ta: 1\n\t«...»b\n}",
		"«chan»{}", "chan «!»string{}", "[]«!»int{}", "[3]«!»int{}",
		"1\n«a» b := 2", "1\nmut «a» b c := 2", "1\n«a» b(c := 2)", "«a»?(b)", "fn («A» int) {}",
		"[]int{«1», 2}", "[3]int{init: 1, «a.b»}", "[]Foo{«...a»}",
		"«enum»", "(«for» a)", "[a, «assert»]", "f(«goto», b)",
		"[3][]string{«len»: 3}", "[][]f64{«init»: [0.0]}",
		"{\n\tb == 1«,»\n}", "{\n\tif b { c == 1 }«,»\n}",
		"«$res»()", "«$vml»('a')",
		"unsafe {\n\t«unsafe» {\n\t\tb()\n\t}\n}",
		"a\nif «mut» true {\n}",
		"a\nif «match» b {\n1 { true }\nelse { false }\n} {\n}",
		"a\nif «if» b { c } else { d } {\n}",
		"a\nif («if» b { c } else { d }) {\n}",
		"a\nif v := «(m['a'])» {\n}",
		"a\nmatch b {\n0«..»9 {}\nelse {}\n}",
		"a\nmatch b {\n1, «{»}\nelse {}\n}",
		"a\nmatch true {\nb > «{»\nc := 0\n}\nelse {}\n}",
		"a\nselect {\nelse {}\n«else» {}\n}",
		"a\nselect {\n5 * ms {}\n«else» {}\n}",
		"a\nselect {\nb := «17» {}\n}",
		"a\nfor b in 1«...»10 {\n}",
		"a\nfor «mut i», _ in b {\n}",
		"a\nfor «mut i» in 0..5 {\n}",
		"a\nfor «i», j in 0..5 {\n}",
		"a\nfor «match» b {\n1 {}\nelse {}\n}",
		"a\nlock «:=» 12",
		"a\nfor i := 0; i < 2; «j := 1» {\n}",
		"a\n$for b in Foo.«abc» {\n}",
		"a\n$for b in «$»Foo.fields {\n}",
		"a\ndefer {\n«return»\n}",
		"a\ndefer {\n«defer» {\n}\n}",
		"a\ndefer {\nb()«!»\n}",
		"a\ndefer(«b») {\n}",
		"a\nassert false «'b'»",
		"a\nb, c «+=» 1, 2",
		"a«.»\nb := 1", "a«.»\nb, c := d()", "a«.»\nb[0].c = 1", "a == «.»\nb = 1", "a«.»\nmut b := 1", "a«.»\nreturn b", "a«.»\nif b {\n}", "a«.»\n}\n\nfn b() {",
		"a\nmatch a {\n«.»\nelse {}\n}", "[]a«.»\nb",
		"a\n«mut» _ = 3",
		"a «#line 12»",
		"Foo[\nb«,» Bar[\nc]]",
		"«`\\\n`»",
		"a\nb(«d» 'e')", "[«a» 'b']", "a\nassert «b» 'c'", "«a» r'b'", "«module» 'a'",
		"a\nassert b «c»", "a\nassert (b)«)»", "a\nassert b «{» c() }",
		"Foo{\n\t.a«:» 'b'\n}", "map{'a'«:» 1}", "map[u8][«u8»]{}", "fn (a int) «'b'» + c", "{if a != '' {b == c}«,» if d {e >= f}}\ndynamic_where := 1",
		"a\n«go» := 1", "'${b «c»}'", "'${b«)»} ${c}'", "a\nassert b == == «0»", "a(fn (b int) «)» {\n\tc()\n})",
		"a\nb = c «=» d", "a «:=» b", "a\nb()«)»",
		"«[a]u7{packed: true}»", "«[0]u7{packed: true}»", "«[]u7{len: 0x8, packed: true}»", "«[]string{packed: true, len: 8}»",
		"[]u7{len: 8, «packed»: false}", "[]u7{«packed»: true}", "[]u7{len: a, «packed»: true}", "[8]u7{«packed»: true, init: 1}",
	}
)

func TestRefused(t *testing.T) {
	check := func(marked string) {
		from, rest, _ := strings.Cut(marked, "«")
		bad, _, _ := strings.Cut(rest, "»")
		src := strings.NewReplacer("«", "", "»", "").Replace(marked)
		errs := Parse(src).Errors()
		if len(errs) == 0 {
			t.Errorf("no error in %q", marked)
		} else if e := errs[0]; int(e.Pos) != len(from) || src[e.Pos:e.End] != bad {
			t.Errorf("in %q the error is in %q at %d: %s", marked, src[e.Pos:e.End], e.Pos, e.Msg)
		}
	}
	for _, src := range refusedDecls {
		check(src)
	}
	for _, src := range refusedCode {
		check(in("x := " + src))
	}
}

// What V takes.
func TestTaken(t *testing.T) {
	for _, src := range []string{
		"module a\n\npub const C.X int\n__global C.y int\n",
		"@[translated]\nmodule a\n\nconst b int\n",
		"@[inline]\n@[foo: 'a'; a.b; a.c]\nfn f() {}\n",
		"enum Foo {\n\ta @[b]\n\tc [d: e]\n\t[f]\n\tg = 1 @[h]\n}\n",
		"struct Foo {\n\tmod.Baz\n\tBox[int]\n\tother.Box[int]\npub module_mut:\n\ta, b int @[c]\n\tpub mut d int\n\tpub e int = 1 @[f]\n\tmut g map[string]int\n}\n",
		"struct Foo {\n\ta int\n\tBar @[skip]\n\tb int\n}\n",
		"struct Foo {\n\ta ??int\n\tData [8]u8\n\tb [2]struct {\n\t\tc int\n\t}\n}\n",
		"interface Foo[T] {\n\tBar\n\ta int\n\tf[U]() T\nmut:\n\tb int\n}\n",
		"type Foo = Num(int) | Empty\ntype Bar[T] = fn (T) mod.T\ntype A = int\n",
		"fn f[T Foo, U mod.Bar[int]]() {}\n",
		"fn C.f(int, ...)\nfn f(a int, b ...int) {}\nfn g(byte, a u8, b int, ...) {}\ntype Foo = fn (int, a u8)\n",
		"#flag -lm\n#include <a.h>\n#line 12 \"a.b\" // c\n#line 3\nfn f() {}\n",
		"fn f() {\n}\nf()\n",
		"cosnt a = 1\nfn f() {}\n",
		"$f(1)\n$g[int](1)\n$comptime(h())\nfn f() {}\nfn main() {}\n$f(2)\n$a.f()\n",
		"struct Foo {\n\ta []u7{len: 8, packed: true}\n}\nfn f(a []u7{packed: true, len: 8}) [2]i9{packed: true} {\n\treturn [2]i9{packed: true}\n}\n",
		in("a := []u7{\n\tlen: 8 // b\n\tpacked: true\n}"),
		in("a := [1_000.5e-3, 0xFF_ff, 0b1, 0O17, 1., 2.]\nb := 1..2\nc := 1.str()"),
		in("a := '\\x41\\101\\u2605\\U0001F600\\n\\0 ${b['\\t']} \\\n\\${'\nc := `\\xe2\\x98\\x85`\nd := `★`"),
		in("a := c'${b} \\j'\nd := r'${ \\j'\ne := js'${f}'"),
		in("a - -5\nb := a - -(c)"),
		in("a := b.\n\t\tc +\n\td.\n\t\te()"),
		in("a.\nb()\na.\nb.c = c.\n\ttype\nd := .\ne\nf := a.\nB{}\nfor g in a.\nh {\n}\ni := []a.\nB{}"),
		in("defer {\na := fn () ! {\nreturn b()!\n}\n$res()\n}\ndefer\n(fn) {\n}"),
		in("unsafe {\na = unsafe { nil }\ndefer { unsafe { b() } }\n}"),
		in("a := [3]int{init: 1}\nb := []int{len: 2, init: 0}\nc := chan int{}\nd := []?int{}"),
		in("select {\na := <-b or { 0 } {}\nc <- 1 {}\n> 5 * ms {}\n}"),
		in("match a {\nFoo {}\nmod.Bar[int] {}\n$int {}\n$embed_file('a').len {}\nelse {}\n}"),
		in("if {'a': 1} == b {\n}\nif v := (*p) {\n}\nmatch {'a': 1} {\nelse {}\n}"),
		in("a := {\nif b := c {\nd == b\n},\ne == 1\n}\nsql f {\ndynamic select from Foo where a\n}!"),
		in("_ = 1\nmut a, _ := b()\nassert a, 'b'"),
		in("for a\n(b) {\n}\nfor (a\n(b)) {\n}\nfor (a\nb == c) {\n}"),
		in("a := {, 'b': 1,, 'c': 2}\nif d == @E {\n}\nf(\n\ta\n\tb\nc\n)"),
		in("x := c 'a' + r 'b'"),
		in("a := int(1, 2)\nb := c(int(d, 'e'), 1)\nf(g(Foo(1, 2)), 3)"),
		in("f(g(int()))"),
		"type C Foo = int\n",
		"import a import b.c { d } import e as f\nfn C.f(A int)\ntype B = fn (A int)\n",
		in("a b\nc?.d()\ne?\n(f)"),
		in(")\n(a + )\n]"),
		"pub pub fn f() {}\nstruct Aa {{\n\ta int = = 1\n}\n",
		"struct Aa {\n\tb\n\t; ]\n\tc, d\n\te []\n\tf mod. ]\n\tg fn\n}\n",
		"enum Aa as u8 {\n\t= b\n\t'c' d\n}\ninterface Bb {\n\t= c()\n}\n",
		"fn f(a mut B, b [], , 1 int) {}\ntype Dd = fn (int,, a b)\nfn C.g(int int)\n",
		"fn f[T U, 1 V]() {}\n",
		in("a := {'b'\n'c'\n}\nd(mut mut e)\nf := g `h`"),
		in("for a := 0; b; >= c; d++ {\n}\ne := f; .g(); in h\ni(0, | 1 2)"),
		in("$if if a {\n}\n$if {\n}\nb := $ $if c { d } $else { e }\nf := $('g')\n$compile_error 'h'"),
		in("for a b {\n}\nfor a.b\nc()\nd()"),
		"struct Aa {\n\ta int\npub\n\tb int\nmut pub:\n\tc int\n__global __global:\n\td [2]Bb &\n\te ? ?int\n\t'f' @[required]\n}\n",
		"fn h(b [] ]string) mut {}\ntype Dd = fn ( (a int)\nfn g(a struct { b int } }) (int,, int) {}\n",
		"enum Cc as as u8 {\n\ta\n}\nconst a {\n\t'b': 1\n}\n",
		"@[a: 'b'\n@[c: 'd' Ee(1,, 2) f]\nfn f() {}\n@[if g ?h ;]\nfn i(a Bb[int,, int]) {}\n",
		in("for a, b c {\n}\nmatch .d {\n.e {}\nelse {}\n}\nf := [[1]! !, [2]!]"),
		in("a := !\nb := c(|d\n)\ne :=\n#f\ng(h] i = j : k)\nl(m(n + )))\no := [p + ]]"),
		in("a := . 'b'\nc := . .d\ne.f((typeof typeof(g))))\nh := sizeof\ni := shared shared Jj{}"),
		in("a := {b == c d}\ne := map[string]int{, }\nf := $embed_file('g' 'h')"),
		in("if a == '${b c}' {\nd()\n}\nfor e[f['${g h}']] {\n}"),
		in("match a {\nint {\nassert b == 1, '1. ${c c.name} is ${d}'\n}\nelse {}\n}"),
		in("a := b.\nc: d"),
		in("a := Foo{\nb: c.\nd: 1\n}"),
		in("a := Foo{\nb: dump\n12: 12\ndump dump: 12\n}"),
		in("match a b {\nif c {\n} else {\n}\nelse {\n}\n}\nselect {\nd := <-e\nelse\n}"),
		in("$match a {\nb c d {\n}\n{\n}\n$ {\n}\n]?int, int {\n}\n}"),
		in("a, 1 := b()"),
		"struct Aa {\npub pub:\n\ta int\n\tfor\n\tb u8\n\tu8 int\n}\ntype Bb = fn fn (int) int\n",
		"struct Aa {\n\ta []int [b(c - d), e, f + e]\n}\nfn f(a ...Bb &) {}\n",
		"fn f(a shared Bb) {}\n__global (\n\t( a int\n\t= b = 1\n)\nconst c = 'd'\n[, 'e']\n",
		"enum Aa {\n\ta\n\t@[b]\n}\ntype Bb = = c d (\npub e = 1\n",
		"struct Aa {\n\ta struct\n\tb int\n\tmatch\n\tc int\n}\nfn C.f(a int, ..., )\nfn C.g(, voidptr &u8)\n",
		in("match e {\nFf g() }\nelse {}\n}"),
		in("a := int(b(c >> ) 3)\nd := $env('e' f g)\n$h i j\nk()"),
		in("$for a 'b'.fields {\n}\nd := e !"),
		"type Aa = fn (values [ &]i32)\ntype Bb = fn (mut a [ ?]int)\nfn f(shared Cc &) {}\nfn f[1 b, T]() {}\n__global (\n\ta = 1\n}\n\tb = 2\n)\n",
		"interface Aa {\n\tget... (int) []int\n}\ntype Bb = fn ({ )\n",
		in("match a {\n.b { c }\n++\n.d { e }\nelse {}\n}"),
		in("match a {\nstring string { b }\nint int { c }\nd.Ee unsafe\n{ { f } }\n1, 2 3 , {\ng\n}\n'(' for\n { h > 1 { i } }\n0 C.J { k }\n) l()\n}\nelse {}\n}"),
		in("match a {\n1 { b = u8(2 }\n)\n3 { d[4 }\n]\nelse {}\n}"),
		in("match a {\n5 { e() or } {\n}\nelse {}\n}"),
		in("match f {\n1 {\nfor g in h[..2] ] {\ni()\n}\n}\nelse {}\n}"),
		in("a := b dump\n?(b)\nc := {\nd: typeof\n{(Ee{}).name: 'f'\n}\n}"),
		in("$if a {\nb()\n$else {\nc()\n}"),
		in("$if a {\nif b.$c.d) == 2 {\ne()\n}\n} $else {\nf()\n}\nif g$ .(h) == 'i' {\nj()\n}"),
		in("if a, b, ].c(d)\n{\n} else if ! _ := e {\n}"),
		in("for a && (b || c\n(d)) {\n}\n{ for\na--\nif b {\n}\n}\n$for in Aa.fields {\n}"),
		"type Aa = fn (mut ? a []int, ? b Bb) int\nenum Cc {\n\ta\n\t= struct 4\n}\n",
		in("mut a := &C.b(unsafe { nil }for\n) {\n}\nc := &C.d(e, f)"),
		in("a := unsafe { Bb{&c, sizeof( (d)} }\nsql e {\nselect select count from Aa\n}"),
		in("if $d('a', true{ ) {\nb()\n}\nc := sizeof(d || e == sizeof(string))"),
		in("a := {\nif b == 1 {\nc = b\n}if\n, d := e {\ne = d\n}\n}\nsql f {\ndynamic update g set a where h == 1\n}!"),
		in("assert a..] == b.c()\nif a { b() } )\nunsafe { c() } )\nd(e dump\n)(e.f)"),
		in("a := &u8(unsafe { nil }volatile\n) b := 0\nmut c := Dd(map[string]fn (&Ee, Dd[ )]&Ee{})"),
		"$if a {\n\tfn b(c int) int {\n\t\treturn match c {\n\t\t\t.d { 1 }\n\t\t\t.e { 71 \n\t\t\telse { 5 }\n\t\t}\n\t}\n\n\tpub fn f() string {\n\t\treturn ''\n\t}\n}\n",
		"const a = 4096 *\n",
		"fn (a Aa) (b Aa) bool {\n\treturn true\n}\n\nfn [T](a T) T {\n\treturn a\n}\n\nfn .a.b(c int) int\n",
		"fn C.(int, &char) int\nfn C. .a(b &char) int\nfn C.( c &char) int\nstruct C. .Dd {\n\te int\n}\n",
		"module a\n\nconst = 1\n__global = b(0)\n__global .d e\n__global C. .f C.g\npub\n\n#include <a.h>\npub C.h {}\n",
		"struct Aa {\n\tb int\n\tfn (&C.d) = unsafe { nil }\n\te e fn (int)\n}\n",
		"@[if a ?fn\n] (mut b Cc) d() {}\n\nfn (e Ff) [( ]g int) int {\n\treturn h\n}\n\nfn (e Ff[ )] (g int) int {\n\treturn h\n}\n",
		"fn a(fn b (voidptr) bool) c {\n}\n\n$if d {\n\tfn C.e() int\n} $else fn\n{ C.e() int\n}\n",
		"fn C.a(\nfn C.b(c int$\n) int\n",
		"@[a.('b')]\nfn f() {}\n\n@[if ] c\nfn g() {}\n",
		in("match a {\n. { b() }\nelse {}\n}\nmut c = JS.d{}\ne := [2]JS.\nf()"),
		"fn C a (b &char) int\nfn C C.d(...) bool\nfn fn C.e(voidptr) bool\nfn pub C.f(voidptr) int\nfn JS g .h(any)\n",
		"a := b +\n",
		in("a := (b(c - ) / d * 100)\nassert dump(e(f < )) == 2\ng := h! !\ni..j = k"),
	} {
		parseOK(t, src)
	}
}

func TestForgiven(t *testing.T) {
	src := in("a(1 2)\nb()\nc := {'d' 3}")
	f := parseOK(t, src)
	body := f.Decls[len(f.Decls)-1].(*FnDecl).Body
	for i, want := range []string{"1 2", "", "'d' 3"} {
		bad, forgiven := f.Damaged(body.Stmts[i])
		got := ""
		for _, s := range forgiven {
			got += s.Text(src)
		}
		if bad || got != want {
			t.Errorf("in %q V goes on in %q, not in %q", body.Stmts[i].(interface{ Text(string) string }).Text(src), got, want)
		}
	}
}

// TestWithoutMarks checks that each of the marks between « and » can be missing, because V
// says nothing then, and that the tree is the same without it.
func TestWithoutMarks(t *testing.T) {
	for _, marked := range []string{
		in("a := {'b'«:» 1«,» c.d«:» 2«,»}\nb(c«,» {'d': 1}«,» {})"),
		in("a(b«,» c«,» d: 1«,» e: 2«,»)\na(b.c(1)«,»\n\t2)"),
		in("a := B{c: 1«,» d: 2«,»}\ne := []B{len: 1«,» cap: 2}\nf := B{...a«,» c«:» 1«,» d«:» .g}"),
		in("a := int(b«)»\nc(D(d«)», 2)\ne := []B(f«)»\ng := &B(h«)»\ni := [u8(1«)», 2]\nj := map[string]int(k«)»\n'${f64(l«)»:.2f}'"),
		in("a := [1«,» 2«,» b«,»]"),
		in("a := Bb[int](c«)»\nd := uint(e«)»\nf(& «& »g)"),
		in("a := (b + c«)»\nd := (b)"),
		in("a := b[c«]»\nd := b[c..e«]»\nf := '${b[1«]»}'\na[1«]» <- 2\ng := Bar[int«]»{}"),
		in("a := sizeof «(»B«)»\nc := typeof «(»d).name\ndump «(»a)\ne := sizeof(B«)» == 8\nf := __offsetof(B«,» c«)» == $__offsetof(B«,» d«)»"),
		"fn f(a [3«]» int, b map[string«]» int, c map[B«]»[]string, d D[int«]») {}\n",
		"fn (mut a B«)» c «(»d int, mut e B) {\n\tf()\n}\n\nfn g() (int, string«)» {}\n",
		"fn (mut a B[T«]») c(d int«,» mut e B«,» shared f B«,»\n\tg int) {}\n",
		"type A = fn (b int«,» c string) int\n",
		"interface Aa {\n\tb(c int«,» d int)\nmut«:»\n\te int\n}\n",
		"@[b«:» 'c'«;» d]\nfn f() {}\n",
		in("a(fn [b] «(»c int«,» mut d E) {})\nf := [..]int «[»1, 2]"),
		in("a(|b, c«|» b + c)"),
		in("if a «{»\nb()\n} else if c «{»\nd()\n} else «{»\ne()\n}"),
		in("for a in b «{»\nc()\n}\nfor a := 0«;» a < 1«;» a++ «{»\nd()\n}\n$for e «in» F.fields «{»\ng()\n}\ne()"),
		in("match a «{»\n1, 2 «{» b() «}»\nelse «{»\nc()\n}\n}\nd()"),
		in("a() or «{» b }\nc := unsafe «{» nil }\ndefer «{»\nd()\n}\nif e() or «{» true } {\n}"),
		in("lock a «{»\nb()\n}\nselect «{»\nc := <-d {\ne()\n}\n}"),
		in("a := struct «{»\nb: 1\n}\nc()"),
		in("match a {\n1 «{» b() }\n2 «{» c() «}»\nelse «{» d() }\n}"),
		in("match a {\n1 { b() or «{» 2 } }\n2 { if c «{» d() } }\nelse {}\n}"),
		in("a := 'b ${if c { 'd' } else «{» 'e' }}'\nf := 'g ${match h { 1 { i } else «{» j }}}'\nk := '${l() or «{» 2 }}'"),
		in("$if a {\nb()\n} $else «{»\nc()\n}\n$if d {\ne()\n} $else «{»\nif f {\ng()\n}\n}"),
		"struct Aa {\n\ta &int = unsafe «{» nil }\npub:\n\tb int\n}\n",
		"enum Aa «{»\n\tb\n\tc = 1\n}\n\nfn f() {}\n",
		"interface Aa «{»\n\tb int\n\tc()\n}\n\nfn f() {}\n",
		"import a { b«,» c }\n",
	} {
		full := parts(t, strings.NewReplacer("«", "", "»", "").Replace(marked))
		for i := range strings.Count(marked, "«") {
			var src strings.Builder
			for j, s := range strings.Split(marked, "«") {
				mark, rest, ok := strings.Cut(s, "»")
				if ok && j != i+1 {
					src.WriteString(mark)
				} else if !ok {
					rest = s
				}
				src.WriteString(rest)
			}
			if got := parts(t, src.String()); !slices.Equal(got, full) {
				t.Errorf("%q gives\n%q, not\n%q", src.String(), got, full)
			}
		}
	}
}

// parts lists the nodes of a source without errors, with the text of its names.
func parts(t *testing.T, src string) (out []string) {
	for _, d := range parseOK(t, src).Decls {
		Walk(d, func(n Node) bool {
			s := fmt.Sprintf("%T", n)
			switch n.(type) {
			case *Ident, *Lit:
				s += " " + src[n.Pos():n.End()]
			}
			out = append(out, s)
			return true
		})
	}
	return out
}

// V makes the same of both.
func TestReadsAs(t *testing.T) {
	for _, tt := range [][2]string{
		{in("a := Bb{...c, , d: 1}"), in("a := Bb{...c, d: 1}")},
		{in("a := &C.b(c\nd()"), in("a := &C.b(c)\nd()")},
		{in("a := b.Cc(d\ne()"), in("a := b.Cc(d)\ne()")},
		{in("a := &mapnode(b\nfor {\n}"), in("a := &mapnode(b)\nfor {\n}")},
		{in("a := fn [b] [T, , R]() {\n}"), in("a := fn [b] [T, R]() {\n}")},
		{in("lock a; rlock {\n}"), in("lock a {\n}")},
		{in("match a {\nb {\n{ select\nc := <-d {\n}\n}\ne()\n}\nelse {}\n}"), in("match a {\nb {\n{ select {\nc := <-d {\n}\n}\ne()\n}\n}\nelse {}\n}")},
		{in("a := Bb[T T]{}"), in("a := Bb[T]{}")},
		{in("a := & &b.Cc{}"), in("a := &b.Cc{}")},
		{in("a := sizeof((int)"), in("a := sizeof((int))")},
		{in("a := sizeof((typeof(b))"), in("a := sizeof((typeof(b)))")},
		{in("a := $d(('b', 1)"), in("a := $d('b', 1)")},
		{in("a := $embed_file('b' .zlib)"), in("a := $embed_file('b', .zlib)")},
		{in("a := $embed_file('b', , .zlib)"), in("a := $embed_file('b', .zlib)")},
		{in("a := b($zero(T, 1)"), in("a := b($zero(T), 1)")},
		{in("shared shared = a"), in("shared = a")},
		{in("$for for a in b.fields {\n}"), in("$for a in b.fields {\n}")},
		{in("for ) {\n}"), in("for {\n}")},
		{"fn (a Bb)) c() {}\n", "fn (a Bb) c() {}\n"},
		{"fn f(a fn ((b int) int) {}\n", "fn f(a fn (b int) int) {}\n"},
		{"fn f(module , []u8) {}\n", "fn f(module []u8) {}\n"},
		{"fn f(a b. .Cc) {}\n", "fn f(a b.Cc) {}\n"},
		{in("a++\n! if b {\n}"), in("a++!\nif b {\n}")},
		{in("a++\n?\nb()"), in("a++?\nb()")},
		{in("a++\n! for (b) {\n}"), in("a++!\nfor (b) {\n}")},
		{in("a := b[&Cc[int]()"), in("a := b[&Cc[int]]()")},
		{in("a := typeof typeof(b).name).name"), in("a := typeof(typeof(b).name).name")},
		{in("a := [..]int\n1, 2]"), in("a := [..]int[1, 2]")},
		{"fn f(module , a []u8) {}\n", "fn f(module, a []u8) {}\n"},
		{"fn f() mut\n{\n}\n", "fn f() {\n}\n"},
		{"type Aa = fn (a ... ...int)\n", "type Aa = fn (a ...int)\n"},
		{in("a := [..][..]int\n[1, 2],\n[3, 4],\n]"), in("a := [..][..]int[[1, 2], [3, 4]]")},
		{"type Aa = fn (& b Cc, d int)\n", "type Aa = fn (b Cc, d int)\n"},
		{"@[if a ?] ]\nfn f() {}\n", "@[if a ?]\nfn f() {}\n"},
		{"fn (a &'b Cc) f['b 'b]() {}\n", "fn (a &'b Cc) f() {}\n"},
		{"interface Aa[T] {\n\ta[]int\n\tb[T](c T)\n}\n", "interface Aa[T] {\n\ta []int\n\tb[T](c T)\n}\n"},
	} {
		if got, want := parts(t, tt[0]), parts(t, tt[1]); !slices.Equal(got, want) {
			t.Errorf("%q gives\n%q, and %q\n%q", tt[0], got, tt[1], want)
		}
	}
}

func TestTokens(t *testing.T) {
	for src, want := range map[string][]Kind{
		"a !in b":     {Name, NotIn, Name},
		"a !in\nb":    {Name, Not, KwIn, Name},
		"a[^b]":       {Name, LBrack, Caret, Name, RBrack},
		"a.1b":        {Name, Number},
		"1..2":        {Number, DotDot, Number},
		"1.e2.f":      {Number, Dot, Name},
		"c'${' + 'a'": {String, Plus, String},
	} {
		toks, _, _ := Tokens(src, 0, len(src))
		var got []Kind
		for _, tok := range toks {
			got = append(got, tok.Kind)
		}
		if !slices.Equal(got, want) {
			t.Errorf("%q has %v, not %v", src, got, want)
		}
	}
	if _, _, errs := Tokens("a\f+\vb", 0, 5); len(errs) != 2 {
		t.Errorf("a form feed and a vertical tab give %v", errs)
	}
}

// TestPlaces checks that the nodes inside of another do not go out of it, and that
// Children gives them in order and without overlaps, also in broken code.
func TestPlaces(t *testing.T) {
	broken := []string{
		"f(c.)", "f(c,", "a := ", "a := 1 +", "if ", "if a := ", "for a in ", "match ", "a := B{c: ", "a := b as ", "a.", "x := .", "f(fn (a, ) {})",
		"a := []", "a := map[string]", "a := {'b' 1}", "a := {b == 1, if c { d == 1 }}", "$", "a := &", "defer", "a := 'b${}c${d'",
	}
	sources := []string{
		"struct Foo[T Bar, U] {\n\t@[a] b, c int @[d]\n\te int = 1 @[f]\n\tpub mut g int\n\th\n}\n",
		"enum Foo {\n\t@[a]\n\tb = 1 @[c]\n}\n",
		"interface Foo {\n\ta int\n\tb()\n\tBar\n\tc int\n}\n",
		"@[a]\nfn f[T Foo, U Bar](a, b int, c mod.Foo) (int, string) {}\nfn g(a, ) {}\nfn (a) h() {}\nfn i(a ...) {}\n",
		"const (\n\t@[a]\n\tb = 1\n\tc\n)\nconst C.X Foo\ntype Foo = Bar(int, int) | Baz\ntype Bar = \n",
		in("a := '${b:(c)} ${d:0(e).(f)f}'\nsql g {\n\tinsert h into Foo\n\tselect from Bar where Bar.i == 1\n}"),
		in("a := sql b {\n\tselect c, d from Foo inner join Bar on Foo.e == Bar.f where g > 1 && h like 'i' order by j desc limit k offset 2\n\tselect sum(l) from Foo\n}"),
		in("sql b {\n\tupdate Foo set c = 1, d = e + 1 where f in [g, 2] || !h\n\tdelete from Foo where i ==\n\tupdate Foo set j =\n}"),
		in("sql b {\n\tdynamic update Foo set {\n\t\tif c {\n\t\t\td == e\n\t\t}\n\t} where f\n\tdynamic select from Foo where {\n\t\tg == 1\n\t} order by h limit\n}"),
		in("sql b {\n\tselect c from\n}\nsql b {\n\tinsert\n}\nsql b {\n\tselect from Foo where c.\n}"),
		in("a := {'b': 1, ...c, 'd': 2}\ne := {...f, 'g': 3}\nh := Foo{...i, j: 2}\nk(mut l, m: 1)"),
	}
	for _, code := range broken {
		sources = append(sources, in(code))
	}
	for _, src := range sources {
		f := Parse(src)
		for _, d := range f.Decls {
			Walk(d, func(n Node) bool {
				at := n.Pos()
				Children(n, func(c Node) {
					if c.Pos() < at || c.End() < c.Pos() || c.End() > n.End() {
						t.Errorf("a %T at %d-%d is after %d in a %T that ends at %d, in %q", c, c.Pos(), c.End(), at, n, n.End(), src)
					}
					at = c.End()
				})
				return true
			})
		}
	}
}

func TestPathToEndOfWord(t *testing.T) {
	for _, marked := range []string{"if a|{\n}", "b(a|)", "b := a|[0]", "b := a|{\n}", "'${a|}'"} {
		src := in(marked)
		off := strings.IndexByte(src, '|')
		src = src[:off] + src[off+1:]
		path := Parse(src).PathTo(off)
		if id, ok := path[len(path)-1].(*Ident); !ok || id.Name != "a" {
			t.Errorf("%q: the innermost node is %T", marked, path[len(path)-1])
		}
	}
}

func TestLangOfConstants(t *testing.T) {
	f := parseOK(t, "const C.X int\n__global C.y int\n")
	if c := f.Decls[0].(*ConstDecl).Specs[0]; c.Lang != "C" || c.Name.Name != "X" || c.Type == nil {
		t.Errorf("the constant is %+v", c)
	}
	if f := parseOK(t, "fn JS.Math.abs(f64) f64\n").Decls[0].(*FnDecl); f.Lang != "JS.Math" || f.Name.Name != "abs" {
		t.Errorf("the function is %s of %s", f.Name.Name, f.Lang)
	}
	if g := f.Decls[1].(*GlobalDecl).Specs[0]; g.Lang != "C" || g.Name.Name != "y" {
		t.Errorf("the global is %+v", g)
	}
}
