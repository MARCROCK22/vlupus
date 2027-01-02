package syntax

import (
	"fmt"
	"regexp"
	"slices"
	"strings"
	"testing"
)

// What is refused, with the place of the first error between « and ».
var (
	refusedDecls = []string{
		"type Da = distinct «string»",
		"type Ra = int in «0.5»",
		"type Ra = int in «a»..5",
		"type Ra = int in 0..«0x10»",
		"type Ra = «u8» in 0..5",
		"fn f(a int) int\n«requires»\n{\n\treturn a\n}",
		"fn f(a int) int\nensures a > 0\n«requires» a > 1\n{\n\treturn a\n}",
		"fn f(a int) int\nrequires a > 0«:»\n{\n\treturn a\n}",
		"fn f(a int) int\nrequires a > 0 «a» > 1\n{\n\treturn a\n}",
		"fn (a Aa) «f»() int\nrequires 1 > 0\n{\n\treturn 1\n}",
		"fn «f»[T](a T) int\nrequires 1 > 0\n{\n\treturn 1\n}",
		"«@[noinline]»\nfn f(a int) int\nrequires a > 0\n{\n\treturn 1\n}",
		"fn f(«mut a []int») int\nrequires a.len > 0\n{\n\treturn 1\n}",
		"fn f(a int) «?int»\nrequires a > 0\n{\n\treturn 1\n}",
		"fn f(a int) int\ndecreases a\n«decreases a»\n{\n\treturn 1\n}",
		"fn f(a int) «(lo int, hi int)» {\n\treturn a, a\n}",
		"fn f(a int) (lo int, «lo» int)\nensures lo > 0\n{\n\treturn a, a\n}",
		"fn f(a int) (lo int, «a» int)\nensures lo > 0\n{\n\treturn a, a\n}",
		"fn f(a int) (lo «string», b int)\nensures b > 0\n{\n\treturn a, a\n}",
		"fn f(a int) «(lo int)»\nensures lo > 0\n{\n\treturn a\n}",
		"fn f(a int) (lo int, hi«)»\nensures lo > 0\n{\n\treturn a, a\n}",
		"fn «f»(mut a Aa) int\nmodifies a\n{\n}",
		"spec fn «f»(a int) int {\n\treturn a\n}",
		"spec fn «f»(a int) bool {\n\tb := a\n\treturn b > 0\n}",
		"spec fn «f»(a int) bool",
		"spec fn «f»[T](a T) bool {\n\treturn true\n}",
		"pub «spec» fn f(a int) bool {\n\treturn true\n}",
		"spec interface Aa {\n\t«f»(a int) int\n}",
		"spec interface Aa {\n\tf(a int) int «{»\n\t}\n}",
		"interface Aa {\n\tf(a int) int «{»\n\trequires a > 0\n\t}\n}",
		"type Aa = $«b»[int]",
		"fn f() «type» {\n\treturn int\n}",
		"«cosnt» a = 1\nfn f() {}\n",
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
		"fn f() {\nmatch a {\n1 {\nif b «c»()\n}\nelse {\nd()\n}\n}\n}\n",
		"type «=» int\n",
		"type «type» Aa = int\n",
		"fn f( «(a» int) {}\n",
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
		"interface Foo { a() «b»() }\n", "interface Foo { a(x int) «b»(y int) }\n", "interface Foo { a() /* x */ «b»() }\n", "interface Foo { mut: a() «b»() }\n",
		"interface Foo {\n\ta()\n\tb() «c»()\n}\n", "struct Foo {\n\ta «(int, string)»\n}\n",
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
		"module main\n\n«a» const b = 1\n", "«a» fn f() {}\nfn g() {}\n", "fn f(a «]»string) {}\n",
		"fn f(a int «=» 2, b int) int {\n\treturn a\n}\n", "interface Foo {\n\tf(a int «=» 2) int\n}\n", "type Foo = fn (a int «=» 2, b int) int\n",
		"fn f() ?string «|» int {\n}\n", "fn f() (string, int) «|» string {\n}\n", "fn f(a string «|» int) {}\n", "interface Foo {\n\ta string«|»int\n}\n",
		"module main «os»\nfn main() {}\n", "fn (a Foo) «Foo».new() Foo {\n\treturn a\n}\n", "fn f[T](a T) [T] «{»\n\treturn a\n}\n",
		"struct Foo {\n\t«c».close int\n}\n", "struct Foo {\n«#line 1 \"a\"»\n\ta int\n}\n", "«$»fn f() {}\n", "«$»",
		"fn f(«1» a b) {}\n",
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
		"fn f() {} «1»\nfn main() {}\n", "fn f() {} «1»\nfn g() {}\n", "«strut» Aa {\n\tb int\n}\nfn main() {}\n", "$if linux {\n\tf()\n}\nfn «f»() {}\n",
		"import os\n«module main»\n", "fn f\n«(»a int) {}\n", "fn (a Aa)«)» f() {}\n", "fn (a Aa) «(») {}\n", "fn (a A«a»\nfn main() {}\n",
		"fn «1»() {}\n", "fn f() «mut» {}\n", "fn f(«a»\nint) {}\n", "fn f(a int\n«,» b int) {}\n", "fn f(a int«;» b int) {}\n", "fn f(«,» a int) {}\n",
		"fn f(a«,» []int) {}\n", "fn f(«1» int) {}\n", "fn f(a «...») {}\n", "fn f(a ... «...»int) {}\n", "fn f(a [«)» {}\n", "fn f(a []«)» {}\n",
		"fn f(a ?«)» {}\n", "fn f(a &«)» {}\n", "fn f(a «*»int) {}\n", "fn f(a map[string]«)» {}\n", "fn f(a map[string «int») {}\n",
		"fn f(a [3«]»\nint) {}\n", "fn f(a «volatile» int) {}\n", "fn f(a $«b») {}\n", "fn f(a struct«)» {}\n", "fn f(«[]int») {}\n", "fn f(a fn«)» {}\n",
		"fn f(a fn«[»T](b T)) {}\n", "fn f(a Aa[«]») {}\n", "fn f(a b«.») {}\n", "fn f() (int, string «{»}\n", "fn f() «type» {}\n", "fn f[«1»]() {}\n",
		"fn f[«,» T]() {}\n", "fn f[T\n«]»() {}\n", "fn C.«(»a int)\n", "fn C.f(a in«t»\nfn C.g()\n", "type Aa = «=» int\n", "type Aa = int «|»\n",
		"type Aa\n«=» int\n", "type Aa «=»\n", "type Aa = f«n»\n", "type Aa = fn «b»(int)\n", "type Aa = fn (int, «,» int)\n", "const a «1»\n",
		"const a\n«=» 1\n", "const «,» a = 1\n", "const a = 1 «+»\n", "enum Aa «a» }\n", "enum Aa {\n\tb\n\t«1»\n}\n", "enum Aa {\n\tb,«,» c\n}\n",
		"enum Aa {\n\tb\n\t«=» 1\n}\n", "enum Aa {\n\tb «=»\n}\n", "interface Aa «b»() }\n", "interface Aa {\n\tb«(»\n}\n", "interface Aa {\n\t«b»\n}\n",
		"struct Aa «b» int }\n", "struct Aa {\n\tb int «]»\n}\n", "struct Aa {\n\t«b»\n}\n", "struct Aa {\n\tb, «c»\n}\n",
		"struct Aa {\n\tb int\n\t«string»\n}\n", "struct Aa {\n\tb int «string»\n}\n", "struct Aa {\n\tb [«]»\n}\n", "struct Aa {\n\tb [«]»\n\tint\n}\n",
		"struct Aa {\n\tb «*»int\n}\n", "struct Aa {\n\t«fn» (int)\n}\n", "struct Aa {\n\t«for»\n\tb int\n}\n",
		"struct Aa {\n\t$«b»\n}\n", "struct Aa {\n\tb int «=» \n}\n", "struct Aa {\n\t«b» = 1\n}\n", "@[a\n«]»\nfn f() {}\n", "@[a.«(»'b')]\nfn f() {}\n",
		"import a { «b»\n", "__global «1»\n", "__global «a»\n",
		"fn (a Aa)\n«f»() int {\n}\n", "fn (a Aa)\n«+» (b Aa) Aa {\n}\n", "fn (a Aa) + (b Aa) Aa\n«{»\n}\n", "enum Aa\n«as» u8 {\n\tb\n}\n",
		"fn f() !(int\n«,» string) {\n}\n", "@[«@flag»]\nenum Aa {\n\tb\n}\n", "[«@flag»]\nenum Aa {\n\tb\n}\n",
		"fn f[T «T»](a T) {}\n", "fn (mut «mut» a Aa) f() {}\n", "pub «pub» fn f() {}\n", "enum Aa as «{»\n\tb\n}\n",
		"@[«[»flag]\nenum Aa {\n\tb\n}\n", "struct Aa {\n\tb int @[«:» 'y']\n}\n",
		"module «@main»\n", "@[«$»if linux]\nfn f() {}\n", "@[deprecated(msg: 'a', «msg»: 'b')]\nfn f() {}\n",
		"import a { «,» b }\n", "import a { b,«,» c }\n", "struct Aa {\n\tb string«[»c]\n}\n", "«main»() {\n}\n", "fn C.f(a C«.») int\n", "fn (a Aa[T\n«]») f() {}\n",
		"«#include»\n", "«#include <b.h»\n", "«#include b.h»\n", "«#include <>»\n", "«#include \"b.h»\n", "«#insert \"b.h\" c»\n", "«#flag -lm -»\n", "«#flag -I»\n",
	}
	refusedCode = []string{
		"a\nfor «atomic» i := 0; i < 2; i++ {}",
		"a\nfor «volatile» i := 0; i < 2; i++ {}",
		"a\nif«$» b {\n}", "a\nmatch«$» @OS {\n'b' { c() }\nelse {}\n}", "a«$»b()", "a\nmatch b {\n1 { c() }\n«$»else { d() }\n}", "a\nfor mut «mut» b in c {\n}",
		"{'a' «1»}", "{a == b «c»}", "{'a': 1, 'b' «2»}",
		"'a' «'b'»", "'a${b}' «\"c\"»", "'«\\400»'", "'\\377«\\777»'",
		"0b11«2»", "0o11«8»", "0x1«g»2", "«0x»", "1«_»_000", "1_000«_»", "0x«_»1", "«3a»", "«1e»", "1e2«.»5", "1.2«.»3",
		"«``»", "«`ab`»", "`«\\j»`", "'«\\j»'", "'«\\x»g'", "'«\\u»345'", "'«\\uD8FF»'", "'${a}«\\j»'",
		"a - «-» -5", "a - «-»(((-5)))", "a[0]«?»", "f(?«)»",
		"Foo{\n\ta: 1\n\t«...»b\n}",
		"Foo{\n\t«...b.$(c.name)»\n}", "'${a.«$»(b.name)}'", "'${[«$»d('a', 1)]}'",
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
		"a\nselect {\nb := «<-c or { 0 }» {}\n}",
		"a\nselect {\nb = «(<-c)» {}\n}",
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
		"c 'a' + r «'b'»", "a\nassert b «c»", "a\nassert (b)«)»", "a\nassert b «{» c() }",
		"Foo{\n\t.a«:» 'b'\n}", "map{'a'«:» 1}", "map[u8][«u8»]{}", "fn (a int) «'b'» + c", "{if a != '' {b == c}«,» if d {e >= f}}\ndynamic_where := 1",
		"a\n«go» := 1", "'${b «c»}'", "'${b«)»} ${c}'", "a\nassert b == «==» 0", "a(fn (b int) «)» {\n\tc()\n})",
		"a\nb = c «=» d", "a «:=» b", "a\nb()«)»",
		"«[a]u7{packed: true}»", "«[0]u7{packed: true}»", "«[]u7{len: 0x8, packed: true}»", "«[]string{packed: true, len: 8}»",
		"[]u7{len: 8, «packed»: false}", "[]u7{«packed»: true}", "[]u7{len: a, «packed»: true}", "[8]u7{«packed»: true, init: 1}",
		"«<»", "1 «+»", "1 + «!=» 2", "(1 + «2»", "[1, «2»", "[1, «,» 2]", "[1\n«,» 2]", "{'b' «1»}", "{'b'\n«:» 1}", "{'b': «}»", "{'b': 1,«,» 'c': 2}",
		"b(1, «2»", "b(1\n«,» 2)", "b[«1»", "b[1\n«]»", "b[«]»", "b[1«:»2]", "b a«s»", "b i«s»", "b is «1»", "b!«!»", "& «&»b", "&«&»b", "«!»\nb()", "«.»",
		". «'b'»", "«?»", "1.«.»", "«..»3", "b. «.»c", "int(«1»\nc()", "int(1«,» ", "sizeof(in«t»", "sizeo«f»", "b dum«p»", "«struct»", "selec«t»",
		"«goto»", "«atomic»", "«$»", "$«(»'b')", "$b «c»", "$d('b' «1»)", "$d «'b'», 1", "$en«v»", "[..]int«{»}", "[..]in«t»\n1, 2]",
		"map[string]int{«,» }", "Aa{b: 1,«,» c: 2}", "Aa{...b,«,» c: 2}", "Aa{...b, c «2»}", "fn (b int «{»}", "fn [b «(») {}", "fn [b «=» 1] () {}",
		"fn («[]int») {}", "b(|c«)»", "b(|c,«|» c)", "b(|«1»| c)", "b(|c| «)»", "a\na\n«,» b := 1, 2", "«'${b'»", "'${b «c»}'", "a\nmut i := 0\ni = «=» 1",
		"a\nif «a»\nif b {\n}", "a\nif «{»\n}", "a\nif a «b»() }", "a\nif a {\n} else «b»()", "a\nif a«,» b {\n}", "a\nif (a «{»\n}", "a\nif a && {\n«}»",
		"a\nfor a «b»()", "a\nfor «mut» in b {\n}", "a\nfor i, «mut» in b {\n}", "a\nfor «mut» i := 0; i < 2; i++ {\n}", "a\nfor «atomic» in b {\n}", "a\nfor i in {\n«}»", "a\nfor i, «in» b {\n}", "a\nfor i «0»..2 {\n}", "a\nfor i := 0; i < 2 «{»\n}",
		"a\nfor i := 0 «i» < 2; i++ {\n}", "a\nfor i := 0\n«;» i < 2; i++ {\n}", "a\nfor a, b «{»\n}", "a\nfor «)» {\n}", "a\n$for a «b» {\n}",
		"a\n$for in «Aa».fields {\n}", "a\n$if «{»\n}", "a\n$if linux && {\n«}»", "a\n$if linux «windows» {\n}", "a\n$if (linux «{»\n}",
		"a\n$if linux {\n} $else «if» windows {\n}", "a\n$if linux {\n} $else «b»()", "a\n$match @OS { 'linux', «{»} $else {} }",
		"a\n$match «b()» { 1 {} $else {} }", "a\n$match «1 + 2» { 3 {} $else {} }", "a\n$match «b[0]» { 1 {} $else {} }",
		"a\n$match @OS { «{»} $else {} }", "a\nmatch a «b» { 1 {} else {} }", "a\nmatch a «1» {} else {} }", "a\nmatch a { 1 «2» {} else {} }",
		"a\nmatch a { 1 «b»() else {} }", "a\nmatch a { 1\n«,» 2 {} else {} }", "a\nmatch a { 1 {}«,» else {} }", "a\nmatch a { case «1» {} else {} }",
		"a\nselect { a := <-b «}»", "a\nselect «a» := <-b {} }", "a\nselect { «> c <- 1» {} }", "a\nselect {\n> 5 {}\n«else» {}\n}", "a\nselect { > {} «}»\n}", "a\nlock a\n«{»\n}", "a\nunsafe «b»()", "a\ndefer «b»()",
		"a\na() or «b»", "a\na() o«r»", "a\ngot«o»", "a\nasser«t»", "a\nmut «1» := 2", "a\na(1) «)»", "a\na(1) «]»",
		"a() «{»}", "a\na() «{»\nb()\n}", "a\nb := 1 «{» c() }", "a\na++ «{»\n}", "a\nb = 2 «{»}",
		"a\nb «c»", "a\nb «1»", "a\nb() «c»\nd", "a\nb := 1 «2»", "a\nvar «a» = 1", "a\nreturn 1, 2 «3»", "a\nb == 1 «c»()", "a\nmut b «int»",
		"a\n$dbg«()»", "[1]!«!»", "a\n$«return»", "a\nif b {\n$«break»\n}", "a\nfor «shared» i := 0; i < 2; i++ {\n}", "a\nfor «shared» b in c {\n}",
		"a\n$for b, «c» in Foo.fields {\n}", "$embed_file('a', «1»)", "a\ndefer {\nb($res«)»\n}", "a\nb($compile_warn«)»",
		"sql b {\n\tselect from Foo where c == «&»d\n}", "sql b {\n\tselect from Foo where c == 1 «&» d == 2\n}",
		"sql b {\n\tselect from Foo where c == 1 && «&&» d == 2\n}", "sql b {\n\tselect from Foo where «||» c == 1\n}", "sql b {\n\tselect from Foo where (c == 1 || «||» d == 2)\n}",
		"'b' a«s»", "b as «1»", "b is «!»", "b i«n»", "b !i«n»",
		"Foo{1\n«,» 2}", "[]int{len: 4\n«,» init: 1}", "int\n\t«(»a)", "fn [a\n«]» (b int) {}", "fn [a]\n«(»b int) {}", "f(|a\n«|» a)",
		"a\nfor b\n«,» c in d {\n}", "a\nfor b\n«in» c {\n}", "a\nshared\n«b» := c", "a\nif b\n«:=» c() {\n}", "a\n$for b in C.fields\n«{»\n}", "a\nselect {\nb := <-c\n«{»\n}\n}",
		"Foo{...a «a», x: 3}", "Foo{...«...»a}", "chan int{cap: 2 «2»}",
		"f(mut «mut» a)", "a\nmut «mut» b := 1", "a\n«shared» shared b := c", "f(«||»x| x)", "a\nfor {\nbreak «break»\n}",
		"a\nb := c «d»(e)", "a\nb = c «d».e()", "a\nb «++» c", "a\n$if «.typ» is int {\n}",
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
		"fn f(a int) int\nrequires a > 0, a < 9 : 'much'\nensures\n\tresult > 0\n\tresult < old(a)\n{\n\treturn a\n}\n",
		"fn f(a int) (lo int, hi int)\nensures lo < hi\n{\n\treturn a, a + 1\n}\nfn g() (int, int) {\n\treturn 1, 2\n}\n",
		"fn (mut a Aa) f(n int)\nmodifies a.b\nensures a.b == n\n{\n\ta.b = n\n}\n",
		"spec fn big(a int) bool {\n\treturn a > 9\n}\nspec interface Aa {\n\tf(a int) int {\n\t\trequires a > 0\n\t\tensures result > a\n\t}\n}\nfn requires(ensures int) {\n\tspec := ensures\n\trequires(spec)\n}\n",
		"struct Aa {\n\tlo int\n\thi int\n} invariant lo <= hi\nstruct Bb {\n\ta int\n} dynamic_predicate a > 0\nstruct Cc {}\n",
		"type Da = distinct int\ntype Ra = int in 0..100\ntype Rb = int in -5..5\ntype Po = $pair[int, string]()\ntype Distinct = int\n",
		"comptime fn pair[T, U]() type {\n\treturn struct {\n\t\ta T\n\t\tb U\n\t}\n}\n",
		"module a\n\npub const C.X int\n__global C.y int\n",
		"fn f() {\n\tdump(u8(1,),)\n\ta := 1 b := 2\n\tc[0] ^= a c[1] ^= b\n}\n",
		"@[translated]\nmodule a\n\nconst b int\n",
		"@[inline]\n@[foo: 'a'; a.b; a.c]\nfn f() {}\n",
		"enum Foo {\n\ta @[b]\n\tc [d: e]\n\t[f]\n\tg = 1 @[h]\n}\n",
		"struct Foo {\n\tmod.Baz\n\tBox[int]\n\tother.Box[int]\npub module_mut:\n\ta, b int @[c]\n\tpub mut d int\n\tpub e int = 1 @[f]\n\tmut g map[string]int\n}\n",
		"struct Foo {\n\ta int\n\tBar @[skip]\n\tb int\n}\n",
		"struct Foo {\n\ta (int)\n\ta ??int\n\tData [8]u8\n\tb [2]struct {\n\t\tc int\n\t}\n}\n",
		"interface Foo[T] {\n\tBar\n\ta int\n\tf[U]() T\nmut:\n\tb int\n}\n",
		"type Foo = Num(int) | Empty\ntype Bar[T] = fn (T) mod.T\ntype A = int\n",
		"fn f[T Foo, U mod.Bar[int]]() {}\n",
		"fn C.f(int, ...)\nfn f(a int, b ...int) {}\nfn g(byte, a u8, b int, ...) {}\ntype Foo = fn (int, a u8)\n",
		"#flag -lm\n#include <a.h>\n#line 12 \"a.b\" // c\n#line 3\nfn f() {}\n",
		"fn f() {\n}\nf()\n",
		"$f(1)\n$g[int](1)\n$comptime(h())\nfn f() {}\nfn main() {}\n$f(2)\n$a.f()\n",
		"struct Foo {\n\ta []u7{len: 8, packed: true}\n}\nfn f(a []u7{packed: true, len: 8}) [2]i9{packed: true} {\n\treturn [2]i9{packed: true}\n}\n",
		in("a := []u7{\n\tlen: 8 // b\n\tpacked: true\n}"),
		in("a := [1_000.5e-3, 0xFF_ff, 0b1, 0O17, 1., 2.]\nb := 1..2\nc := 1.str()"),
		in("$dbg\na := [1]!\nb := select[0]\nselect {\n\t> 5 {}\n}\nc := $embed_file('a', zlib).len + $embed_file('a', .zlib).len"),
		in("a := '\\x41\\101\\u2605\\U0001F600\\n\\0 ${b['\\t']} \\\n\\${'\nc := `\\xe2\\x98\\x85`\nd := `★`"),
		in("a := c'${b} \\j'\nd := r'${ \\j'\ne := js'${f}'"),
		in("a - -5\nb := a - -(c)"),
		in("shared := 1\na := shared & 1\nb := shared == a\nshared << 2"),
		in("a := b.\n\t\tc +\n\td.\n\t\te()"),
		in("a.\nb()\na.\nb.c = c.\n\ttype\nd := .\ne\nf := a.\nB{}\nfor g in a.\nh {\n}\ni := []a.\nB{}"),
		in("defer {\na := fn () ! {\nreturn b()!\n}\n$res()\n}\ndefer\n(fn) {\n}"),
		in("unsafe {\na = unsafe { nil }\ndefer { unsafe { b() } }\n}"),
		in("a := [3]int{init: 1}\nb := []int{len: 2, init: 0}\nc := chan int{}\nd := []?int{}"),
		in("select {\na := <-b {}\nc <- 1 {}\n5 * ms {}\n}"),
		in("match a {\nFoo {}\nmod.Bar[int] {}\n$int {}\n$embed_file('a').len {}\nelse {}\n}"),
		in("$match $int {\nint {}\n$else {}\n}\n$match a.b {\nint {}\n$else {}\n}\n$match 'a' {\n'a' {}\n$else {}\n}"),
		in("if {'a': 1} == b {\n}\nif v := (*p) {\n}\nmatch {'a': 1} {\nelse {}\n}"),
		in("a := {\nif b := c {\nd == b\n},\ne == 1\n}\nsql f {\ndynamic select from Foo where a\n}!"),
		in("_ = 1\nmut a, _ := b()\nassert a, 'b'"),
		in("f(g(int()))"),
		"type C Foo = int\n",
		"import a import b.c { d } import e as f\nfn C.f(A int)\ntype B = fn (A int)\n",
		in("a\nc?.d()\ne?\n(f)"),
		in("a := 1 b := 2\nc() d()\nif e { f = 1 f }"),
		in("a, 1 := b()"),
		in("a := Bb\n{1, 2}\nc := Bb\n{\n\td: 1\n}\nfor e in 0 ..\n\t3 {\n}\nf(1,\n\t2)\nfor g, h\n\tin i {\n}\nj := Kk\n\t(l)\nm := Nn{...o\n, p: 1}\nif a { b() } return"), "fn (a Aa) f() int\n{\n}\nfn g(a fn (b int) int)\n{\n\tc := fn (int int) int { return int }\n}\n",
		in("a := b\nc(d)\nfor {\nif a { break } else { continue }\n}\nfor b in c { match b { 1 { break } else {} } }\nd(shared shared)"),
		in("a := B{1, 2}\nb := [B{c: 1}, B{}]\nd := B{...a, c: 1}\nfor e := 0; e < 2; e ++ {\n}\nf ++\ng--"),
		"struct Aa {\n\tmut mut int\n}\nenum Bb as u8 {\n\tc\n}\n",
		"import a { b c }\n\n#include <b.h> # c\n#include @VMODROOT/b.h\n#include linux <b.h>\n#include \"b.h\" // c\n#insert B_H\n#flag linux -lm\n#flag -I @VMODROOT/c\n",
		in("a := {\nif b == 1 {\nc = b\n}if\n, d := e {\ne = d\n}\n}\nsql f {\ndynamic update g set a where h == 1\n}!"),
	} {
		parseOK(t, src)
	}
}

func TestForgiven(t *testing.T) {
	src := in("a(1 2)\nb()\nc := shared shared\nd := {'e': 4 'f': 5}")
	f := parseOK(t, src)
	body := f.Decls[len(f.Decls)-1].(*FnDecl).Body
	for i, want := range []string{"", "", ":= shared", ""} {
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
// says nothing then, and that the tree is the same without it. Without one of those between
// ‹ and › there is an error.
func TestWithoutMarks(t *testing.T) {
	mark := regexp.MustCompile(`«(.*?)»|‹(.*?)›`)
	for _, marked := range []string{
		in("a := {'b'‹:› 1«,» c.d‹:› 2«,»}\nb(c«,» {'d': 1}«,» {})"),
		in("a(b«,» c«,» d: 1«,» e: 2«,»)\na(b.c(1)«,»\n\t2)"),
		in("a := B{c: 1«,» d: 2«,»}\ne := []B{len: 1«,» cap: 2}\nf := B{...a«,» c‹:› 1«,» d‹:› .g}"),
		in("a := int(b‹)›\nc(D(d‹)›, 2)\ne := []B(f‹)›\ng := &B(h‹)›\ni := [u8(1‹)›, 2]\nj := map[string]int(k‹)›\n'${f64(l‹)›:.2f}'"),
		in("a := [1«,» 2«,» b«,»]"),
		in("a := Bb[int](c‹)›\nd := uint(e‹)›\nf(&g)"),
		in("a := (b + c‹)›\nd := (b)"),
		in("a := b[c‹]›\nd := b[c..e‹]›\nf := '${b[1‹]›}'\na[1‹]› <- 2\ng := Bar[int‹]›{}"),
		in("a := sizeof ‹(›B‹)›\nc := typeof ‹(›d).name\ndump ‹(›a)\ne := sizeof(B‹)› == 8\nf := __offsetof(B«,» c‹)› == $__offsetof(B«,» d‹)›"),
		"fn f(a [3‹]› int, b map[string‹]› int, c map[B‹]›[]string, d D[int‹]›) {}\n",
		"fn (mut a B‹)› c ‹(›d int, mut e B) {\n\tf()\n}\n\nfn g() (int, string‹)› {}\n",
		"fn (mut a B[T‹]›) c(d int«,» mut e B«,» shared f B«,»\n\tg int) {}\n",
		"type A = fn (b int«,» c string) int\n",
		"interface Aa {\n\tb(c int«,» d int)\nmut«:»\n\te int\n}\n",
		"@[b«:» 'c'«;» d]\nfn f() {}\n",
		in("a(fn [b] ‹(›c int«,» mut d E) {})\nf := [..]int ‹[›1, 2]"),
		in("a(|b, c‹|› b + c)"),
		in("if a ‹{›\nb()\n} else if c ‹{›\nd()\n} else ‹{›\ne()\n}"),
		in("for a in b ‹{›\nc()\n}\nfor a := 0‹;› a < 1‹;› a++ ‹{›\nd()\n}\n$for e ‹in› F.fields ‹{›\ng()\n}\ne()"),
		in("match a ‹{›\n1, 2 ‹{› b() ‹}›\nelse ‹{›\nc()\n}\n}\nd()"),
		in("a() or ‹{› b }\nc := unsafe ‹{› nil }\ndefer ‹{›\nd()\n}\nif e() or ‹{› true } {\n}"),
		in("lock a ‹{›\nb()\n}\nselect ‹{›\nc := <-d {\ne()\n}\n}"),
		in("a := struct ‹{›\nb: 1\n}\nc()"),
		in("match a {\n1 ‹{› b() }\n2 ‹{› c() ‹}›\nelse ‹{› d() }\n}"),
		in("match a {\n1 { b() or ‹{› 2 } }\n2 { if c ‹{› d() } }\nelse {}\n}"),
		in("a := 'b ${if c { 'd' } else ‹{› 'e' }}'\nf := 'g ${match h { 1 { i } else ‹{› j }}}'\nk := '${l() or ‹{› 2 }}'"),
		in("$if a {\nb()\n} $else ‹{›\nc()\n}\n$if d {\ne()\n} $else ‹{›\nif f {\ng()\n}\n}"),
		"struct Aa {\n\ta &int = unsafe ‹{› nil }\npub:\n\tb int\n}\n",
		"enum Aa ‹{›\n\tb\n\tc = 1\n}\n\nfn f() {}\n",
		"interface Aa ‹{›\n\tb int\n\tc()\n}\n\nfn f() {}\n",
		"import a { b«,» c }\n",
	} {
		full := parts(t, mark.ReplaceAllString(marked, "$1$2"))
		for _, at := range mark.FindAllStringIndex(marked, -1) {
			src := mark.ReplaceAllString(marked[:at[0]]+marked[at[1]:], "$1$2")
			if strings.HasPrefix(marked[at[0]:], "‹") {
				if len(Parse(src).Errors()) == 0 {
					t.Errorf("no error in %q", src)
				}
			} else if got := parts(t, src); !slices.Equal(got, full) {
				t.Errorf("%q gives\n%q, not\n%q", src, got, full)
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
		{in("lock a; rlock {\n}"), in("lock a {\n}")},
		{in("a := $embed_file('b' .zlib)"), in("a := $embed_file('b', .zlib)")},
		{in("shared shared = a"), in("shared = a")},
		{in("a++\n! if b {\n}"), in("a++!\nif b {\n}")},
		{in("a++\n?\nb()"), in("a++?\nb()")},
		{in("a++\n! for (b) {\n}"), in("a++!\nfor (b) {\n}")},
		{"fn f(module , a []u8) {}\n", "fn f(module, a []u8) {}\n"},
		{"interface Aa[T] {\n\ta[]int\n\tb[U](c U)\n}\n", "interface Aa[T] {\n\ta []int\n\tb[U](c U)\n}\n"},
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
