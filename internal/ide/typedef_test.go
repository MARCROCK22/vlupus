package ide_test

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestTypeDefinitions asks where the type of each name after a mark is declared.
func TestTypeDefinitions(t *testing.T) {
	src := `struct Foo {
	next ?fn () &Foo
}

fn makes() fn (int) !Foo {
	return fn (n int) !Foo {
		return Foo{}
	}
}

enum Color {
	red
}

struct Bar {
	next &Foo
}

type Either = Bar | Foo | int

fn either(x Either) {
	match x {
		Bar, Foo { println(x./*Foo*/next) }
		else {}
	}
}

type Shape = /*Shape*/Round(int) | Flat

fn C.open_handle(n int) C.handle

type C.handle = voidptr

fn shape(s Shape) {
	match s {
		Shape./*Shape*/Round(r) { println(r) }
		Shape./*Shape*/Flat {}
	}
}

fn main() {
	shape(Shape./*Shape*/Round(1))
	println(Color./*Color*/from(0)!)
	println([1]./*Foo*/map(Foo{}))
	list := [/*Foo*/makes()]
	foo := Foo{}
	println(foo./*Foo*/next)
	/*Foo*/each := [foo.next]
	println(each)
	println(/*Foo*/foo)
	/*string*/text := 'text'
	println(/*string*/string(text))
	println(/*string*/@FILE)
	println(/*map*/map[string]int{})
	/**/number := list.len
	println(number)
	$if windows {
		/*WinError*/code := /*WinError*/win_error()
		println(code)
		println(voidptr(C./*handle*/open_handle(1)))
	}
}
`
	path := filepath.Join(vtest.Write(t, "-- error_windows.v --\nenum WinError {\n\tclosed\n}\n\nfn win_error() WinError {\n\treturn .closed\n}\n-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config())
	for rest := src; ; {
		_, after, ok := strings.Cut(rest, "/*")
		if !ok {
			break
		}
		want, name, _ := strings.Cut(after, "*/")
		rest = name
		got := ""
		if l := ide.TypeDefinition(s, path, len(src)-len(name)); len(l) > 0 {
			got = l[0].Span.Text(l[0].File.Text())
		}
		if got != want {
			t.Errorf("the type of %.10q is %q, not %q", name, got, want)
		}
	}
}
