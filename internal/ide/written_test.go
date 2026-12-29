package ide_test

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

const typeBranches = `module main

interface Shape {
	sides int
	grow(by int) bool
}

struct Box[T] {
	item T
	size int
}

fn (b Box[T]) first() T {
	return b.item
}

fn (b Box[T]) swap(item T, n int) T {
	return b.item
}

fn put[T](item T, size int) Box[T] {
	return Box[T]{item, size}
}

`

// TestWrittenTypes looks at values of a type parameter where $if tells what it is: that is
// good to find members, but it is not their type.
func TestWrittenTypes(t *testing.T) {
	src := typeBranches + `fn f[T](val T, list []T) T {
	$if T is Shape {
		mut made/*T*/ := T{}
		same/*T*/ := val
		app/*&T*/ := unsafe { &T(voidptr(&val)) }
		all/*[]T*/ := [made]
		box/*Box[T]*/ := put(made, 1)
		one/*T*/ := box.first()
		item/*T*/ := box.item
		sides/*int*/ := made.sides
		grown/*bool*/ := made.grow(sides)
		for x in list {
			println(x)
		}
		call := fn [T](p voidptr) {
			inner/*&T*/ := unsafe { &T(p) }
			println(inner.sides)
		}
	} $else $if T is string {
		text/*T*/ := val + 'a'
		size/*int*/ := text.len
	}
	$match T {
		Shape {
			other/*T*/ := T{}
			return other
		}
		$else {}
	}
	num/*T*/ := $if T is i8 {
		T(123)
	} $else {
		T(12)
	}
	word/*string*/ := $if T is string {
		val.str()
	} $else {
		'b'
	}
	return num
}
`
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config())
	hints := map[int]string{}
	for _, h := range ide.Hints(s, path, syntax.Span{E: int32(len(src))}) {
		hints[h.At] = h.Text
	}
	for at := 0; ; {
		i := strings.Index(src[at:], "/*")
		if i < 0 {
			break
		}
		at += i
		want, _, _ := strings.Cut(src[at+2:], "*/")
		if hints[at] != want {
			t.Errorf("the hint of %s is %q, not %q", src[max(0, at-6):at], hints[at], want)
		}
		if h := ide.Hover(s, path, at); h == nil || !strings.HasSuffix(h.Code, " "+want) {
			t.Errorf("the hover of %s is %+v, not %q", src[max(0, at-6):at], h, want)
		}
		if strings.HasSuffix(want, "T") {
			if l := ide.TypeDefinition(s, path, at); len(l) > 0 {
				t.Errorf("the type of %s is at %v", src[max(0, at-6):at], l)
			}
		}
		at += len(want)
	}
	if h := ide.Hover(s, path, strings.Index(src, "sides\n\t\tgrown")); h == nil || !strings.Contains(h.Code, "sides int") {
		t.Errorf("the member of what $if tells is %+v", h)
	}
}

// TestWrittenCalls is TestWrittenTypes for what is shown of a call.
func TestWrittenCalls(t *testing.T) {
	for code, want := range map[string]string{
		"put(¦val, 1)":                  "fn put(item T, size int) Box[T]",
		"val.grow(¦1)":                  "fn grow(by int) bool",
		"put(val, 1).swap(¦val, 1)":     "fn swap(item T, n int) T",
		"put(val.sides, 1).swap(¦1, 1)": "fn swap(item int, n int) int",
	} {
		before, after, _ := strings.Cut(typeBranches+"fn f[T](val T) {\n\t$if T is Shape {\n\t\t"+code+"\n\t}\n}\n", "¦")
		path := filepath.Join(vtest.Write(t, "-- main.v --\n"+before+after), "main.v")
		if s := ide.SignatureHelp(cache.New(vtest.Config()), path, len(before)); s == nil || s.Label != want {
			t.Errorf("%s\n got %+v\nwant %s", code, s, want)
		}
	}
}
