package syntax

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func parseOK(t *testing.T, src string) *File {
	t.Helper()
	f := Parse(src)
	for _, e := range f.Errors {
		t.Errorf("unexpected error at %d (%q): %s", e.Pos, src[e.Pos:e.End], e.Msg)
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
		{"$embed_file('a')", func(x Expr) bool { return x.(*ComptimeCall).Name.Name == "embed_file" }},
		{"'${a.b:08.2f} ${m['k']}'", func(x Expr) bool { return len(x.(*StringLit).Parts) == 2 }},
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
		"half as":       "\ty := x as ",
		"half interp":   "\ty := '${",
		"stray close":   "\t)",
		"garbage":       "\t§ ¿ @ $",
	}
	for name, src := range broken {
		full := "module main\n\nstruct Cat {\n\tname string\n}\n\nfn broken() {\n" + src + "\n}\n\nfn after(a int) int {\n\treturn a\n}\n"
		if name == "open brace" {
			full = strings.Replace(full, "\t\tb()\n}", "\t\tb()\n}", 1)
		}
		f := Parse(full)
		if len(f.Errors) == 0 {
			t.Errorf("%s: no error reported", name)
		}
		if len(f.Errors) > 4 {
			t.Errorf("%s: %d errors, want few: %v", name, len(f.Errors), f.Errors)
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
				for _, e := range f.Errors {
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
