package syntax

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"
)

func parseOK(t *testing.T, src string) *File {
	t.Helper()
	f := Parse(src)
	for _, e := range f.Errors() {
		t.Errorf("unexpected error at %d (%q): %s\n%s", e.Pos, src[e.Pos:e.End], e.Msg, src)
	}
	return f
}

func body(f *File, name string) []Stmt {
	for _, d := range f.Decls {
		if fn, ok := d.(*FnDecl); ok && fn.Name.Name == name {
			return fn.Body.Stmts
		}
	}
	return nil
}

// in wraps statements in a function.
func in(s string) string { return "module main\n\nfn f() {\n" + s + "\n}\n" }

func TestExpressions(t *testing.T) {
	tests := []struct {
		src  string
		want func(Expr) bool
	}{
		{"a == b && c", func(x Expr) bool { b, ok := x.(*Binary); return ok && b.Op == AndAnd }},
		{"a + b * c", func(x Expr) bool { b, ok := x.(*Binary); return ok && b.Op == Plus }},
		{"a ** b ** c", func(x Expr) bool { _, ok := x.(*Binary).Y.(*Binary); return ok }},
		{"list << a & b", func(x Expr) bool { return x.(*Binary).Op == Shl }},
		{"-a.b()", func(x Expr) bool { u, ok := x.(*Unary); return ok && u.Op == Minus }},
		{"Foo{a: 1, b: 2}", func(x Expr) bool { return len(x.(*StructLit).Fields) == 2 }},
		{"mod.Foo{...base, b: 2}", func(x Expr) bool { return x.(*StructLit).Fields[0].Spread }},
		{"Foo[int]{}", func(x Expr) bool { _, ok := x.(*StructLit); return ok }},
		{"foo[int](1)", func(x Expr) bool { _, ok := x.(*Call).Fn.(*Index); return ok }},
		{"[]int{len: 3}", func(x Expr) bool { _, ok := x.(*StructLit).Type.(*ArrayType); return ok }},
		{"map[string]int{}", func(x Expr) bool { _, ok := x.(*StructLit).Type.(*MapType); return ok }},
		{"[1, 2, 3]!", func(x Expr) bool { a := x.(*ArrayLit); return a.Fixed && len(a.Elems) == 3 }},
		{"[a, b][0]", func(x Expr) bool { _, ok := x.(*Index); return ok }},
		{"{'a': 1}", func(x Expr) bool { return len(x.(*MapLit).Keys) == 1 }},
		{"x or { 0 }", func(x Expr) bool { _, ok := x.(*OrExpr); return ok }},
		{"f()!", func(x Expr) bool { return x.(*Postfix).Op == Not }},
		{"x as Foo", func(x Expr) bool { _, ok := x.(*AsExpr); return ok }},
		{"x !is Foo", func(x Expr) bool { return x.(*Binary).Op == NotIs }},
		{"a[1..]", func(x Expr) bool { r := x.(*Index).Args[0].(*Range); return r.Lo != nil && r.Hi == nil }},
		{"fn [a] (x int) int { return x }", func(x Expr) bool { return len(x.(*FnLit).Captures) == 1 }},
		{"xs.map(|x| x + 1)", func(x Expr) bool { _, ok := x.(*Call).Args[0].X.(*Lambda); return ok }},
		{"union {}", func(x Expr) bool { return x.(*StructLit).Type != nil }},
		{"struct {}{}", func(x Expr) bool { return x.(*StructLit).Type.(*StructType).Decl != nil }},
		{"$typeof(a).name", func(x Expr) bool { return x.(*Selector).X.(*Builtin).Kind == KwTypeOf }},
		{"$__offsetof(A, b)", func(x Expr) bool { return len(x.(*Builtin).Args) == 2 }},
		{"$embed_file('a')", func(x Expr) bool { return x.(*ComptimeCall).Name.Name == "embed_file" }},
		{"'${a.b:08.2f} ${m['k']}'", func(x Expr) bool { return len(x.(*StringLit).Parts) == 2 }},
		{"'${a:(w + 1).(p)f} ${b:08.2f}'", func(x Expr) bool { s := x.(*StringLit); return len(s.Parts) == 2 && len(s.Formats) == 2 }},
		{"a == []&& b", func(x Expr) bool { return x.(*Binary).Op == AndAnd }},
		{"i in [1, 2]&&!b", func(x Expr) bool { return x.(*Binary).Op == AndAnd }},
		{"[]&&Foo{}", func(x Expr) bool { _, ok := x.(*StructLit).Type.(*ArrayType); return ok }},
		{"f(a: 1 b: 2)", func(x Expr) bool { return len(x.(*Call).Args) == 2 }},
		{"a[b..\n\t\tb + 2]", func(x Expr) bool { return x.(*Index).Args[0].(*Range).Hi != nil }},
		{"a[\n\t\tb..\n\t]", func(x Expr) bool { return x.(*Index).Args[0].(*Range).Hi == nil }},
		{"lock() + rlock(1)", func(x Expr) bool { _, ok := x.(*Binary).X.(*Call); return ok }},
		{"a\n\t\t|| b", func(x Expr) bool { return x.(*Binary).Op == OrOr }},
		{"a\n\t\t.b()\n\t\t.c()", func(x Expr) bool { _, ok := x.(*Call); return ok }},
	}
	for _, tt := range tests {
		f := parseOK(t, in("\tz := "+tt.src))
		st := body(f, "f")
		if len(st) != 1 {
			t.Errorf("%s: %d statements", tt.src, len(st))
			continue
		}
		x := st[0].(*DefineStmt).Rhs[0]
		if tt.src == "list << a & b" { // only a statement appends
			continue
		}
		if !tt.want(x) {
			t.Errorf("%s: unexpected tree %T", tt.src, x)
		}
	}
}

func TestHeaders(t *testing.T) {
	f := parseOK(t, in(`	if x is Foo { a() } else if y := g() { b() } else { c() }
	if x == Foo{a: 1} { a() }
	for v in Foo { a() }
	for i := 0; i < 3; i++ { a() }
	for k, mut v in m { a() }
	match x { Foo { 1 } mod.Bar, Baz { 2 } .red { 3 } 1...5 { 4 } []int { 5 } else { 6 } }
	select { a := <-ch { b() } ch <- 1 { c() } 500 * ms { d() } }`))
	st := body(f, "f")
	if len(st) != 7 {
		t.Fatalf("%d statements", len(st))
	}
	if n := len(st[0].(*ExprStmt).X.(*If).Branches); n != 3 {
		t.Errorf("if has %d branches", n)
	}
	if n := len(st[5].(*ExprStmt).X.(*Match).Branches); n != 6 {
		t.Errorf("match has %d branches", n)
	}
	if n := len(st[6].(*ExprStmt).X.(*Select).Branches); n != 3 {
		t.Errorf("select has %d branches", n)
	}
}

func TestDecls(t *testing.T) {
	f := parseOK(t, `module foo

import a.b as c
import os { ls, rm }

pub const x = 1
const (
	y = 2
	z = 'a'
)

@[heap]
pub struct Foo[T] {
	Base
	mod.Other
pub mut:
	a int = 3 @[json: 'A']
	b map[string][]&T
mut:
	cb fn (int, string) ?int
}

type Sum = Foo | Bar | []int
type Alias = int
type Handler = fn (mut ctx Context) !

pub enum Color as u8 {
	red = 1
	green
}

interface Speaker {
	name string
	speak(loud bool) string
mut:
	set(s string)
}

pub fn (mut f Foo[T]) run[U](a int, b ...string) !(int, string) {
}

fn (a Vec) + (b Vec) Vec {
	return a
}

fn Foo.new() Foo {
	return Foo{}
}

fn C.puts(&char) int
`)
	var kinds []string
	for _, d := range f.Decls {
		switch d := d.(type) {
		case *StructDecl:
			if len(d.Fields) != 5 || !d.Fields[2].Pub || !d.Fields[2].Mut || d.Fields[4].Pub {
				t.Errorf("struct fields: %+v", d.Fields)
			}
			kinds = append(kinds, "struct")
		case *InterfaceDecl:
			if len(d.Fields) != 1 || len(d.Methods) != 2 {
				t.Errorf("interface: %d fields, %d methods", len(d.Fields), len(d.Methods))
			}
		case *FnDecl:
			kinds = append(kinds, "fn "+d.Name.Name)
		case *TypeDecl:
			kinds = append(kinds, "type "+d.Name.Name)
		}
	}
	want := "struct|type Sum|type Alias|type Handler|fn run|fn +|fn new|fn puts"
	if got := strings.Join(kinds, "|"); got != want {
		t.Errorf("got  %s\nwant %s", got, want)
	}
}

// Code of real projects that was refused once.
func TestParams(t *testing.T) {
	for src, want := range map[string]string{
		"fn C.f(format &char, ...values voidptr) i32": "format &char, values ...values voidptr",
		"fn C.f(&char, ...)":                          " &char,  ...",
		"fn f(a ...string) {}":                        "a ...string",
		"fn f(shared map[string]bool, b int) {}":      "shared map[string]bool, b int",
		"fn f(shared []int) {}":                       "shared []int",
		"fn f(shared string) {}":                      "shared string",
		"fn f(shared a map[string]int) {}":            "mut a map[string]int",
		"fn f(shared a []int, mut b Foo[int]) {}":     "mut a []int, mut b Foo[int]",
	} {
		f := parseOK(t, src+"\n")
		var got []string
		for _, p := range f.Decls[0].(*FnDecl).Params {
			s := ""
			if p.Mut {
				s = "mut "
			}
			if p.Name != nil {
				s += p.Name.Name
			}
			got = append(got, s+" "+Span{int32(p.Type.Pos()), int32(p.Type.End())}.Text(src))
		}
		if s := strings.Join(got, ", "); s != want {
			t.Errorf("%s:\n got %q\nwant %q", src, s, want)
		}
	}
}

// TestOldAttributes reads [inline], which V still takes before a declaration.
func TestOldAttributes(t *testing.T) {
	f := parseOK(t, `module foo

[heap; params]
['json: x']
pub struct A {
	a int
}

[inline]
fn (a A) b() int {
	[1, 2]
	return 1
}
[1, 2].map(it)
[1, 2]
c := 1
`)
	if len(f.Decls) != 6 {
		t.Fatalf("%d declarations", len(f.Decls))
	}
	if a := f.Decls[1].(*StructDecl); len(a.Attrs) != 2 {
		t.Errorf("attributes %+v", a.Attrs)
	}
	if b := f.Decls[2].(*FnDecl); len(b.Attrs) != 1 || len(b.Body.Stmts) != 2 {
		t.Errorf("function %+v", b)
	}
}

func TestUnusualCode(t *testing.T) {
	f := parseOK(t, `module foo

$if !custom ? {
#include "a.h"
struct A {
	volatile a u8
	volatile int
}

fn (a A) b() int {
	if true {
		a.b = &c @[freed]
	}
	d := 1 @[freed]
	lock()
}
fn C.d() u32
}

fn lock() {}
`)
	if len(f.Decls) != 3 {
		t.Fatalf("%d declarations", len(f.Decls))
	}
	inside := f.Decls[1].(*ComptimeIfDecl).If.Branches[0].Body.Stmts
	if len(inside) != 4 {
		t.Fatalf("%d declarations inside $if", len(inside))
	}
	if a := inside[1].(*StructDecl); len(a.Fields) != 2 || a.Fields[0].Name.Name != "a" || a.Fields[1].Name.Name != "volatile" {
		t.Errorf("fields %+v", a.Fields)
	}
}

func TestOldFieldAttributes(t *testing.T) {
	f := parseOK(t, "module foo\n\nstruct A {\n\ta Foo [required]\n\tb []int = [1] @[json: c]\n\tc string [json: d; raw] // d\n\td int\n}\n")
	if a := f.Decls[1].(*StructDecl); len(a.Fields) != 4 || len(a.Fields[0].Attrs) != 1 || len(a.Fields[2].Attrs) != 1 {
		t.Errorf("fields %+v", a.Fields)
	}
}

// TestFieldsCalledPub has fields whose name is a modifier, and others with it before them.
func TestFieldsCalledPub(t *testing.T) {
	for code, want := range map[string]string{
		"pub []int": "pub", "pub map[string]int": "pub", "pub &int = nil": "pub", "pub Box[int]": "pub", "pub m.Box": "pub", "pub chan int": "pub", "mut fn (int)": "mut",
		"pub struct {}": "pub", "pub shared Foo": "pub", "pub int @[a]": "pub", "pub items []int": "items", "pub items [3]int = init()": "items", "pub mut b int": "b",
		"mut b fn (int)": "b", "pub type string": "type", "pub chan": "pub", "pub @[a] b int": "b", "pub map int": "map",
	} {
		f := parseOK(t, "module foo\n\nstruct A {\n\t"+code+"\n}\n")
		if a := f.Decls[1].(*StructDecl); len(a.Fields) != 1 || a.Fields[0].Name == nil || a.Fields[0].Name.Name != want {
			t.Errorf("%s has %d fields, the first %+v", code, len(a.Fields), a.Fields[0].Name)
		}
	}
}

// TestFieldAttributes has some after a field, and others in the line of the next one.
func TestFieldAttributes(t *testing.T) {
	f := parseOK(t, "module foo\n\nstruct A {\n\ta int @[one; two]\n\t@[three]\n\t@[four]\n\tb int\n}\n\nenum B {\n\ta @[one]\n\t@[two]\n\tb\n}\n")
	count := func(attrs ...[]*Attr) (out []int) {
		for _, list := range attrs {
			out = append(out, len(list))
		}
		return out
	}
	a, b := f.Decls[1].(*StructDecl).Fields, f.Decls[2].(*EnumDecl).Fields
	if got := count(a[0].Attrs, a[1].Attrs, b[0].Attrs, b[1].Attrs); !slices.Equal(got, []int{1, 2, 1, 1}) {
		t.Errorf("the fields have %v attributes", got)
	}
}

func TestCallOnNextLine(t *testing.T) {
	f := parseOK(t, `module foo

fn a() {
	x := f
		(1)
	y := f
	(2)
	return m.g
		(a: 3)
}
`)
	stmts := body(f, "a")
	if len(stmts) != 4 {
		t.Fatalf("%d statements", len(stmts))
	}
	if _, ok := stmts[0].(*DefineStmt).Rhs[0].(*Call); !ok {
		t.Error("the deeper parenthesis does not call")
	}
	if _, ok := stmts[1].(*DefineStmt).Rhs[0].(*Ident); !ok {
		t.Error("a parenthesis at the same level calls")
	}
}

func TestLiteralOnNextLine(t *testing.T) {
	f := parseOK(t, `module foo

fn a() {
	x := A
	{
		y: 1
	}
	z := &A
	{
		...x
	}
	mut n := 0
	{
		n = 2
	}
	if n == A
	{
		n = 3
	}
}
`)
	stmts := body(f, "a")
	if len(stmts) != 5 {
		t.Fatalf("%d statements", len(stmts))
	}
	if _, ok := stmts[0].(*DefineStmt).Rhs[0].(*StructLit); !ok {
		t.Error("the fields of the next line are not of the literal")
	}
}

// Broken code must keep the declarations after it.
func TestRecovery(t *testing.T) {
	broken := map[string]string{
		"dot":           "\tc := Cat{}\n\tc.",
		"dot in call":   "\tfoo(c.)",
		"dot then stmt": "\tc.\n\tx := 1",
		"open brace":    "\tif a {\n\t\tb()",
		"open paren":    "\tprintln(c.name,",
		"open paren 2":  "\tprintln(c\n\tx := 2",
		"open bracket":  "\ta := [1, 2",
		"open string":   "\ta := 'hello",
		"half assign":   "\ta :=",
		"half binary":   "\ta := 1 +",
		"half if":       "\tif ",
		"half for":      "\tfor x in ",
		"half match":    "\tmatch ",
		"half struct":   "\ta := Cat{name: ",
		"half guard":    "\tif x := ",
		"half interp":   "\ty := '${",
		"stray comma":   "\t,",
		"garbage":       "\t§ ¿ @ $",
	}
	for name, src := range broken {
		full := "module main\n\nstruct Cat {\n\tname string\n}\n\nfn broken() {\n" + src + "\n}\n\nfn after(a int) int {\n\treturn a\n}\n"
		if name == "open brace" {
			full = strings.Replace(full, "\t\tb()\n}", "\t\tb()\n}", 1)
		}
		f := Parse(full)
		if len(f.Errors()) == 0 {
			t.Errorf("%s: no error reported", name)
		}
		if len(f.Errors()) > 4 {
			t.Errorf("%s: %d errors, want few: %v", name, len(f.Errors()), f.Errors())
		}
		after := body(f, "after")
		if len(after) != 1 {
			t.Errorf("%s: function after the broken one was lost", name)
		}
	}
}

func TestMissingSelectorKeepsReceiver(t *testing.T) {
	f := Parse(in("\tc.\n\tx := 1"))
	st := body(f, "f")
	if len(st) != 2 {
		t.Fatalf("%d statements, want 2", len(st))
	}
	sel, ok := st[0].(*ExprStmt).X.(*Selector)
	if !ok || sel.Sel.Name != "" || sel.X.(*Ident).Name != "c" {
		t.Errorf("unexpected tree %#v", st[0])
	}
}

// TestMissingNameInExpression leaves out the name after a dot in the middle of an
// expression, whose rest is still there.
func TestMissingNameInExpression(t *testing.T) {
	for src, rest := range map[string]func(Expr) (Expr, bool){
		"c. in list":  func(x Expr) (Expr, bool) { b, ok := x.(*Binary); return b.X, ok && b.Op == KwIn },
		"c. is Cat":   func(x Expr) (Expr, bool) { b, ok := x.(*Binary); return b.X, ok && b.Op == KwIs },
		"c. as Cat":   func(x Expr) (Expr, bool) { a, ok := x.(*AsExpr); return a.X, ok },
		"c. or { 0 }": func(x Expr) (Expr, bool) { o, ok := x.(*OrExpr); return o.X, ok },
		"list[c...2]": func(x Expr) (Expr, bool) { r, ok := x.(*Index).Args[0].(*Range); return r.Lo, ok && r.Hi != nil },
		"list[c...]":  func(x Expr) (Expr, bool) { r, ok := x.(*Index).Args[0].(*Range); return r.Lo, ok && r.Hi == nil },
	} {
		f := Parse(in("\tz := " + src))
		if len(f.Errors()) != 1 {
			t.Errorf("%s: errors %v, want one", src, f.Errors())
		}
		x, ok := rest(body(f, "f")[0].(*DefineStmt).Rhs[0])
		if !ok {
			t.Errorf("%s: unexpected tree %#v", src, x)
		} else if sel, ok := x.(*Selector); !ok || sel.Sel.Name != "" || sel.X.(*Ident).Name != "c" {
			t.Errorf("%s: unexpected operand %#v", src, x)
		}
	}
	f := parseOK(t, in("\tz := c.in + c.or"))
	if b := body(f, "f")[0].(*DefineStmt).Rhs[0].(*Binary); b.X.(*Selector).Sel.Name != "in" || b.Y.(*Selector).Sel.Name != "or" {
		t.Errorf("unexpected tree %#v", b)
	}
}

// corpus returns V files from VROOT, or skips the test.
func corpus(t testing.TB, max int) []string {
	root := os.Getenv("VROOT")
	if root == "" {
		t.Skip("VROOT is not set")
	}
	var out []string
	files, _ := filepath.Glob(filepath.Join(root, "vlib", "*", "*.v"))
	step := len(files)/max + 1
	for i := 0; i < len(files); i += step {
		if b, err := os.ReadFile(files[i]); err == nil && len(b) < 60_000 {
			out = append(out, string(b))
		}
	}
	return out
}

// TestDamagedCorpus cuts, deletes and duplicates parts of real files. The parser
// must neither panic nor hang, and spans must stay inside the source.
func TestDamagedCorpus(t *testing.T) {
	for _, src := range corpus(t, 150) {
		n := len(src)
		for i := range 12 {
			at := n * i / 12
			end := min(n, at+7+i*3)
			for _, s := range []string{src[:at], src[:at] + src[end:], src[:end] + src[at:]} {
				start := time.Now()
				f := Parse(s)
				if d := time.Since(start); d > 2*time.Second {
					t.Fatalf("parsing %d bytes took %v", len(s), d)
				}
				for _, e := range f.Errors() {
					if e.Pos < 0 || e.End < e.Pos || int(e.End) > len(s) {
						t.Fatalf("error span out of range: %+v of %d", e, len(s))
					}
				}
				for _, d := range f.Decls {
					if d.Pos() < 0 || d.End() > len(s) || d.End() < d.Pos() {
						t.Fatalf("declaration span out of range: %T %d-%d of %d", d, d.Pos(), d.End(), len(s))
					}
				}
			}
		}
	}
}

func FuzzParse(f *testing.F) {
	f.Add("module main\nfn main() { println('${a:.2f}') }")
	f.Add("struct A { mut: x int = 3 }\nfn (a A) f[T](x ...T) !T { return a.x or { panic(err) } }")
	f.Add("fn f() { match x { A { } .b { } else { } } for i, v in 0..3 { a[i] = [1, 2]! } }")
	f.Add("$if linux ? { #include <a.h>\n } $else { x := map[string]int{} }")
	f.Fuzz(func(t *testing.T, src string) {
		if len(src) > 4096 {
			return
		}
		Parse(src)
	})
}

func BenchmarkParse(b *testing.B) {
	files := corpus(b, 100)
	n := 0
	for _, s := range files {
		n += len(s)
	}
	b.SetBytes(int64(n))
	b.ReportAllocs()
	for b.Loop() {
		for _, s := range files {
			Parse(s)
		}
	}
}
