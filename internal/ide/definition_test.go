package ide_test

import (
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

var definitions = map[string]string{
	"type parameters": `
interface /*n*/Named {
	name string
}

struct Box[/*t*/T /*>n*/Named] {
	item /*>t*/T
}

fn (b Box[/*r*/T]) get(other /*>r*/T) []/*>r*/T {
	return [b.item, other]
}

fn first[/*f*/T /*>n*/Named, /*u*/U](list []/*>f*/T, other /*>u*/U) !/*>f*/T {
	x := /*>f*/T(list[0])
	return x
}
`,
	"variables that nobody writes": `
fn main() {
	list := [1, 2].filter(it > 1)
	println(list./*it*/map(/*>it*/it * 2))
	println(list./*a*/sorted(/*>a*/a > /*>a*/b))
	n := may(1) or /*or*/{
		println(/*>or*/err)
		0
	}
	if x := may(n) {
		println(x)
	} else /*else*/{
		println(/*>else*/err)
	}
	println([]int{len: 3, /*init*/init: /*>init*/index * 2})
}

fn may(n i64) !i64 {
	return n
}
`,
	"sql": `
struct /*u*/User {
	/*n*/name string
}

struct Pet {
	/*o*/owner string
}

fn find(db int) ! {
	users := sql db {
		create table /*>u*/User
		select from /*>u*/User where name in (select owner from Pet)
	}!
	println(users[0]./*>n*/name)
	first := sql db {
		select from Pet
	} or { [] }
	println(first[0]./*>o*/owner)
	/*c*/count := sql db {
		select count from Pet where owner == 'a'
	}!
	println(/*>c*/count + 1)
}
`,
	"assembly": `
fn main() {
	/*a*/a := 1
	mut /*b*/b := 0
	/*rax*/rax := 2
	asm amd64 {
		mov rax, /*>a*/a
		mov other, rax
		; =r (/*>b*/b)
		; r (/*>a*/a)
		  r (/*>rax*/rax) as other
		; rax
	}
}
`,
	"parameters without a body": `
interface Shape {
	scale(/*f*//*>f*/factor int) int
}

fn C.write(/*fd*//*>fd*/fd int) int

type Handler = fn (/*k*//*>k*/kind int) int
`,
	"declared once for each platform": `
$if some_flag ? {
	fn /*one*//*>one*/size() int { return 1 }
	struct /*s*//*>s*/Box { /*x*//*>x*/x int }
	fn (b Box) /*m*//*>m*/get() int { return b.x }
} $else {
	fn /*two*//*>two*/size() int { return 2 }
	struct /*r*//*>r*/Box { /*y*//*>y*/y int }
	fn (b Box) /*g*//*>g*/get() int { return b.y }
}
`,
}

func TestDefinitionInBuiltin(t *testing.T) {
	src := "fn f(a string, b []string, c map[string]int) ?string {\n\tstring_ := map[string]bool{}\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config())
	for _, name := range []string{"string", "map"} {
		for _, m := range regexp.MustCompile(`\b`+name+`\b`).FindAllStringIndex(src, -1) {
			l := ide.Definition(s, path, m[0])
			if len(l) != 1 || filepath.Base(l[0].File.Path) != name+".v" || l[0].Span.Text(l[0].File.Text()) != name {
				t.Errorf("the %s at %d leads to %v", name, m[0], l)
			}
		}
	}
	if l := ide.Definition(s, path, strings.Index(src, "int")); l != nil {
		t.Errorf("int leads to %v", l)
	}
}

// TestDefinition asks where the name after each /*>x*/ is declared, which is after /*x*/.
func TestDefinition(t *testing.T) {
	mark := regexp.MustCompile(`/\*(>?)(\w+)\*/`)
	marks := regexp.MustCompile(`^(/\*>?\w+\*/)*`)
	for name, src := range definitions {
		t.Run(name, func(t *testing.T) {
			path := filepath.Join(vtest.Write(t, "-- main.v --"+src), "main.v")
			s := cache.New(vtest.Config())
			src := strings.TrimPrefix(src, "\n")
			places := map[string]int{}
			all := mark.FindAllStringSubmatchIndex(src, -1)
			for _, m := range all {
				m[1] += len(marks.FindString(src[m[1]:])) // where the name begins
				if m[2] == m[3] {
					places[src[m[4]:m[5]]] = m[1]
				}
			}
			for _, m := range all {
				if m[2] == m[3] {
					continue
				}
				got := -1
				if l := ide.Definition(s, path, m[1]); len(l) > 0 && l[0].File.Path == path {
					got = l[0].Span.Pos()
				}
				if want := places[src[m[4]:m[5]]]; got != want {
					t.Errorf("%q leads to %d, not to %d", src[m[0]:min(m[1]+10, len(src))], got, want)
				}
			}
		})
	}
}
