package syntax

import (
	"fmt"
	"math/rand/v2"
	"os"
	"reflect"
	"strconv"
	"strings"
	"testing"
)

const several = `@[has_globals]
module main

import os { ls }
import strings as s

// vtest build: linux
struct Point {
	x int
	y int = 3
}

// add adds.
fn (a Point) + (b Point) Point {
	return Point{a.x + b.x, a.y + b.y}
}

@[inline]
pub fn (mut p Point) move[T](by ...T) !T {
	for i, v in by {
		p.x += int(v) // more
	}
	if p.x > 3 && by.len in [1, 2, 3] {
		return error('no: ${p.x:03d} ${ls('.') or { [] }.len}')
	}
	return by[0]
}

#flag -lm

fn C.puts(&char) int

[inline]
fn old(a int) (int, string) { return a, 'x' }

$if linux {
	fn inside() {
		println('a')
	}
}

fn main() {
	mut p := Point{
		x: 1
	}
	x := match p.x {
		1 { 'one' }
		else { "other ${p.y}" }
	}
	p.move(1, 2) or { panic(err) }
	f := fn [p] (a int) int {
		return a + p.x
	}
	println(f(2) + x.len)
	$if debug ? {
		println(typeof(x).name)
	} $else {
		a := [1, 2]!
		b := {'a': [0]int{}, 'b': []}
	}
	unsafe { *(&int(0)) = 1 }
	lock p { p.x++ }
	select {
		v := <-ch { println(v) }
		else {}
	}
	/* a comment { */
}

const last = fn () int { return 1 }

fn end() {
	x := ` + "`a`" + `
	return
}
`

// samples are what is typed, deleted or pasted in the middle of a function.
var samples = []string{
	"", " ", "\n", ".", "(", ")", "{", "}", "[", "]", "'", "\"", "`", "${", ",", " := ", " or { }", "fn ", "fn (a int) {}", "mut ", "?", "!", "&", "<-",
	"if x {\n\t}", "match x {", "\nfn g() {\n", "\n@[a]\n", "\nconst a = 1\n", "\n[a]\n", "x := 1", "/*", "*/", "// vtest build: windows\n", "0x", "é", "$if a {", "#",
	"for i in 0 .. 3 { a(i) }", "println(1, ))\n", "'${x}'", "a[", "map[string]", "struct {", "sql db {", "return", "}\n\nfn g() {",
}

// TestAgain edits the bodies of functions. The parser may give up on one, but when it
// does not the result must be that of parsing all of the file.
func TestAgain(t *testing.T) {
	files := []string{several, strings.ReplaceAll(several, "vtest", "test")}
	rounds := 3000
	if os.Getenv("VROOT") != "" {
		files, rounds = append(files, corpus(t, 200)...), 200
	}
	seed, _ := strconv.Atoi(os.Getenv("STRESS"))
	tried, done := 0, 0
	for n, src := range files {
		r := rand.New(rand.NewPCG(uint64(seed), uint64(n)))
		f := Parse(src)
		var fns []*FnDecl
		for _, d := range f.Decls {
			if d, ok := d.(*FnDecl); ok && d.Body != nil {
				fns = append(fns, d)
			}
		}
		if len(fns) == 0 {
			continue
		}
		for range rounds {
			d := fns[r.IntN(len(fns))]
			from := int(d.Body.P) + 1 + r.IntN(max(1, int(d.Body.E-d.Body.P)-1))
			to := from
			if r.IntN(3) == 0 {
				to = min(int(d.Body.RBrace), from+r.IntN(30))
			}
			if to < from || f.Enclosing(from, to) != d {
				continue
			}
			what := samples[r.IntN(len(samples))]
			now := src[:from] + what + src[to:]
			tried++
			by := len(now) - len(src)
			got := f.Again(d, now[d.P:int(d.E)+by])
			if got == nil {
				continue
			}
			done++
			if why := differ(f, d, got, Parse(now), int32(by)); why != "" {
				t.Fatalf("file %d: %q in place of %q in\n%s\n%s", n, what, src[from:to], d.Text(src), why)
			}
		}
	}
	t.Logf("%d of %d edits stayed inside of a function", done, tried)
	if done < tried/2 {
		t.Errorf("only %d of %d edits stayed inside of a function", done, tried)
	}
}

// differ tells how the file that was, with d replaced by what got has, is different from
// the one that is. What follows d has moved by some bytes.
func differ(was *File, d *FnDecl, got, is *File, by int32) string {
	if len(was.Decls) != len(is.Decls) {
		return fmt.Sprintf("%d declarations, not %d", len(is.Decls), len(was.Decls))
	}
	for i, x := range was.Decls {
		y := is.Decls[i]
		switch {
		case x == Stmt(d):
			if why := unlike(reflect.ValueOf(got.Decls[0]), reflect.ValueOf(y), d.P); why != "" {
				return "in the function: " + why
			}
		case x.Pos() < d.Pos():
			if why := unlike(reflect.ValueOf(x), reflect.ValueOf(y), 0); why != "" {
				return "before the function: " + why
			}
		default:
			if why := unlike(reflect.ValueOf(x), reflect.ValueOf(y), by); why != "" {
				return "after the function: " + why
			}
		}
	}
	var errs []Error
	for _, e := range was.Errors() {
		if e.Pos < d.P {
			errs = append(errs, e)
		}
	}
	for _, e := range got.Errors() {
		errs = append(errs, Error{e.Pos + d.P, e.End + d.P, e.Msg})
	}
	for _, e := range was.Errors() {
		if e.Pos >= d.E {
			errs = append(errs, Error{e.Pos + by, e.End + by, e.Msg})
		}
	}
	if fmt.Sprint(errs) != fmt.Sprint(is.Errors()) {
		return fmt.Sprintf("the errors are %v, not %v", errs, is.Errors())
	}
	return ""
}

// unlike tells what is different in two trees, the second of which has moved.
func unlike(a, b reflect.Value, by int32) string {
	if a.Kind() != b.Kind() || a.Type() != b.Type() {
		return fmt.Sprintf("%v is %v", a.Type(), b.Type())
	}
	switch a.Kind() {
	case reflect.Pointer, reflect.Interface:
		if a.IsNil() || b.IsNil() {
			if a.IsNil() != b.IsNil() {
				return fmt.Sprintf("%v: %v is %v", a.Type(), a, b)
			}
			return ""
		}
		return unlike(a.Elem(), b.Elem(), by)
	case reflect.Struct:
		for i := range a.NumField() {
			if why := unlike(a.Field(i), b.Field(i), by); why != "" {
				return a.Type().Name() + "." + a.Type().Field(i).Name + ": " + why
			}
		}
	case reflect.Slice:
		if a.Len() != b.Len() {
			return fmt.Sprintf("%d elements, not %d", a.Len(), b.Len())
		}
		for i := range a.Len() {
			if why := unlike(a.Index(i), b.Index(i), by); why != "" {
				return why
			}
		}
	case reflect.Int32:
		if a.Int()+int64(by) != b.Int() && (a.Int() >= 0 || a.Int() != b.Int()) {
			return fmt.Sprintf("at %d, not %d", a.Int()+int64(by), b.Int())
		}
	default:
		if !a.Equal(b) {
			return fmt.Sprintf("%v, not %v", a, b)
		}
	}
	return ""
}

// TestAgainWords edits functions where how something is read depends on a word that is in
// another place of the file, or that the edit brings or takes away.
func TestAgainWords(t *testing.T) {
	const conditions = "fn a() {\n\tx := 1\n\ty := { b == 1, c == 2 }\n}\n"
	for _, tt := range []struct{ src, old, new string }{
		{conditions + "\nfn b() {\n\tsql db {\n\t\tselect from B\n\t}!\n}\n", "x := 1", "x := 12"},
		{conditions + "\n// dynamic sql\nfn b() {}\n", "c == 2 }", "c == }"},
		{conditions, "x := 1", "x := 12"},
		{conditions, "x := 1", "x := 'sql'"},
		{strings.Replace(conditions, "x := 1", "x := 'sql'", 1), "'sql'", "'sq'"},
	} {
		at := strings.Index(tt.src, tt.old)
		f := Parse(tt.src)
		d := f.Enclosing(at, at+len(tt.old))
		if d == nil {
			t.Fatalf("no function at %q", tt.old)
		}
		now := tt.src[:at] + tt.new + tt.src[at+len(tt.old):]
		by := len(tt.new) - len(tt.old)
		if got := f.Again(d, now[d.P:int(d.E)+by]); got != nil {
			if why := differ(f, d, got, Parse(now), int32(by)); why != "" {
				t.Errorf("%q in place of %q: %s in\n%s", tt.new, tt.old, why, now)
			}
		} else if !strings.Contains(tt.new+tt.old, "sql") {
			t.Errorf("%q in place of %q: all is read again", tt.new, tt.old)
		}
	}
}

// TestAgainOthers edits a function that tells how others are read, where one of them has a brace
// that can be left over in two places. Either all is read again, or it stays as it was.
func TestAgainOthers(t *testing.T) {
	const doubtful = "fn b(x bool) bool {\n\t_ = x\n()c {\n\t\treturn true\n\t} $else {\n\t\treturn false\n\t}\n}\n\nfn d() {}\n"
	for _, tt := range []struct{ src, old, new string }{
		{"fn a() {\n\tx := 1\n}\n", "1", "["},
		{"fn a() {\n\tx := [\n}\n", "[", "1"},
		{"fn a() {\n\tx := 1\n}\n", "1", "c(1"},
		{"fn a() {\n\tx := (1))\n}\n", "))", ")"},
		{"fn a() {\n\t$if linux {\n\t\tx := 1\n\t}\n}\n", "linux {", "\n"},
		{"fn a() {\n\t$if \n\t\tx := 1\n\t}\n}\n", "$if \n", "$if linux {\n"},
		{"fn a() {\n\tif x {\n\t\tx := 1\n\t}\n}\n", "x {", "x"},
	} {
		src := tt.src + "\n" + doubtful
		at := strings.Index(src, tt.old)
		f := Parse(src)
		d := f.Enclosing(at, at+len(tt.old))
		if d == nil {
			t.Fatalf("no function at %q", tt.old)
		}
		now := src[:at] + tt.new + src[at+len(tt.old):]
		by := len(tt.new) - len(tt.old)
		if got := f.Again(d, now[d.P:int(d.E)+by]); got != nil {
			if why := differ(f, d, got, Parse(now), int32(by)); why != "" {
				t.Errorf("%q in place of %q: %s in\n%s", tt.new, tt.old, why, now)
			}
		}
	}
}
