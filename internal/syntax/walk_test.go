package syntax

import (
	"os"
	"path/filepath"
	"reflect"
	"testing"
)

var nodeType = reflect.TypeFor[Node]()

// fieldNodes finds by reflection the nodes that the fields of a struct hold.
func fieldNodes(v reflect.Value, out map[Node]bool) {
	switch v.Kind() {
	case reflect.Interface, reflect.Pointer:
		if !v.IsNil() && v.Type().Implements(nodeType) {
			out[v.Interface().(Node)] = true
		}
	case reflect.Slice:
		for i := range v.Len() {
			fieldNodes(v.Index(i), out)
		}
	case reflect.Struct:
		for i := range v.NumField() {
			if v.Type().Field(i).IsExported() && !v.Type().Field(i).Anonymous {
				fieldNodes(v.Field(i), out)
			}
		}
	}
}

// TestChildrenIsComplete checks Children against reflection, so that a new field
// of the tree cannot be forgotten.
func TestChildrenIsComplete(t *testing.T) {
	kinds := map[reflect.Type]bool{}
	check := func(src string) {
		for _, d := range Parse(src).Decls {
			Walk(d, func(n Node) bool {
				want := map[Node]bool{}
				fieldNodes(reflect.ValueOf(n).Elem(), want)
				if fn, ok := n.(*FnDecl); ok && len(fn.Results) > 0 { // what it returns has names, and both are its children
					delete(want, fn.Ret)
				}
				got := map[Node]bool{}
				Children(n, func(c Node) { got[c] = true })
				for c := range want {
					if !got[c] {
						t.Errorf("Children(%T) leaves out a %T: %q", n, c, src[c.Pos():c.End()])
					}
				}
				kinds[reflect.TypeOf(n)] = true
				return true
			})
		}
	}
	check(`module main
import a.b as c { d }
@[inline] pub const x = 1
__global y int = 2
enum E as u8 { a = 1 }
struct S[T] implements I { A
mut: b int = 3 @[required] }
interface I { J
c int
d(x int) string }
type U = int | string
type Pct = int in 0..100
type Po = $pair[int]()
fn half(n int) (lo int, hi int)
requires n > 0 : 'small'
ensures lo <= hi
{ return 1, 2 }
struct Span { lo int } invariant lo > 0
$if linux { fn g() {} }
fn (mut s S[T]) f[T](a int, ...b string) !(int, string) {
	mut q, w := 1, 'a${b}c'
	q = w[1..2]
	for i := 0; i < 3; i++ { continue }
	outer: for a, b in m { break outer }
	defer { q++ }
	assert q == 1, 'msg'
	if v := g() { } else if q is int { } else { }
	match q { 1, 2 { } else { } }
	select { z := <-ch { } else { } }
	h := fn [q] (a int) int { return 1 }
	k := |x, y| x + y
	n := unsafe { nil }
	lock s { }
	t := spawn g()
	sizeof(int)
	u := $env('X')
	r := g()! or { panic(err) }
	o := (r as int)
	p := S{ ...s, b: 2 }
	l := [1, 2]
	mm := {'a': 1}
	e := E.a
	ee := .a
	g(mut q, a: 1)
	x := []map[string]&chan int{}
	y := fn (int) int {}
	db := sql conn {
		insert a into S
		select sum(b) from S join U on S.a == U.a where b == 1 order by b limit 1
		dynamic update S set { a = 1 } where b == 2
		update S set a = 1 where b in [1]
	}!
	z.$(f.name) = -1
	return 1, 'x'
}
`)
	if root := os.Getenv("VROOT"); root != "" {
		for _, p := range []string{"vlib/builtin/array.v", "vlib/os/os.v", "vlib/json2/decode.v", "vlib/v/tests/comptime/comptime_if_expr_test.v"} {
			b, err := os.ReadFile(filepath.Join(root, p))
			if err != nil {
				t.Fatal(err)
			}
			check(string(b))
		}
	}
	if len(kinds) < 60 {
		t.Errorf("only %d kinds of node were tried", len(kinds))
	}
}

func TestPathTo(t *testing.T) {
	src := "fn main() {\n\tprintln(foo.bar)\n}\n"
	at := func(off int) []Node { return Parse(src).PathTo(off) }
	path := at(len("fn main() {\n\tprintln(foo.b"))
	if len(path) < 2 {
		t.Fatalf("path is %v", path)
	}
	if id, ok := path[len(path)-1].(*Ident); !ok || id.Name != "bar" {
		t.Errorf("innermost node is %T", path[len(path)-1])
	}
	if _, ok := path[len(path)-2].(*Selector); !ok {
		t.Errorf("its parent is %T", path[len(path)-2])
	}
	if path := at(len(src)); len(path) != 0 {
		t.Errorf("a node contains the end of the file: %v", path)
	}
}
