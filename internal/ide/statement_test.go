package ide_test

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestStatements writes complete ones.
func TestStatements(t *testing.T) {
	const head = "module main\n\nimport things\n\ntype Any = things.Opts | []int\n\nenum Side {\n\tleft\n\tright\n}\n\n@[flag]\nenum Bits {\n\tone\n}\n\n" +
		"fn may() !int {\n\treturn 1\n}\n\nfn maybe() ?string {\n\treturn none\n}\n\nfn act() ! {}\n\n" +
		"struct Link {\n\tnext &Chain\n}\n\ntype Chain = Link | int\n\ntype Expr = Num(int) | Void\n\nfn open() ?shared things.Opts {\n\treturn none\n}\n\n"
	for _, c := range []struct{ code, want string }{
		{"fn f() int {\n\tret¦\n}", "return ${1:0}$0"},
		{"fn f() things.Opts {\n\treturn¦\n}", "return ${1:things.Opts{\\}}$0"},
		{"fn f() (int, ?string) {\n\tret¦\n}", "return ${1:0}, ${2:none}$0"},
		{"fn f() ([]int, Side) {\n\tret¦\n}", "return ${1:[]int{\\}}, ${2:Side.left}$0"},
		{"fn f() []int {\n\tret¦\n}", "return ${1:[]}$0"},
		{"fn f() !int {\n\tret¦\n}", "return ${1:0}$0 | return error('$1')$0"},
		{"fn f() ! {\n\tret¦\n}", "return error('$1')$0"},
		{"fn f() ! {\n\tact() or { ret¦ }\n}", "return err | return error('$1')$0"},
		{"fn f() ?int {\n\tret¦\n}", "return ${1:0}$0 | return none"},
		{"fn f() ? {\n\tret¦\n}", "return none"},
		{"fn f() {\n\tret¦\n}", ""},
		{"fn f() things.Shape {\n\tret¦\n}", ""}, // it would be nil
		{"fn f() Chain {\n\tret¦\n}", ""},        // it would be a Link without its reference
		{"fn f() Expr {\n\tret¦\n}", "return ${1:Expr.Void}$0"},
		{"fn f() int {\n\tdefer {\n\t\tret¦\n\t}\n}", ""},
		{"fn f() int {\n\tg := fn () string { ret¦ }\n}", "return ${1:''}$0"},
		{"fn f() int {\n\tprintln(ret¦)\n}", ""},
		{"fn f() int {\n\tret¦ 1\n}", ""},

		{"fn f(s Side, b Bits) {\n\tmat¦\n}", "match s {\n\t.left {$1}\n\t.right {$2}\n}$0"},
		{"fn f(a Any, n int) {\n\tmat¦\n}", "match a {\n\tthings.Opts {$1}\n\t[]int {$2}\n}$0"},
		{"fn f(s Side) {\n\tx := mat¦\n}", ""},

		{"fn f(mut items []int, itself []int) {\n\tit¦\n}", "items << "},
		{"fn f(mut items []int) {\n\tprintln(it¦)\n}", ""},
		{"fn f(shared items []int) {\n\tit¦\n}", ""},
		{"fn f(shared items []int) {\n\tlock items { it¦ }\n}", "items << "},

		{"fn f() ! {\n\tact() ¦\n}", "or { return err } | or { panic(err) }"},
		{"fn f() {\n\tact() o¦\n}", "or { return } | or { panic(err) }"},
		{"fn main() {\n\tact() or¦\n}", "or { panic(err) }"},
		{"fn f() {\n\tx := may() ¦\n}", "or { ${1:0} }$0 | or { return } | or { panic(err) }"},
		{"fn f(m map[string]int) {\n\tx := m['a'] ¦\n}", ""}, // it gives a value always
		{"fn f(m map[string]int) {\n\tx := m['a'] o¦\n}", "or { ${1:0} }$0 | or { return } | or { panic('$1') }$0"},
		{"fn f(m map[string]?int) {\n\tx := m['a'] o¦\n}", "or { ${1:0} }$0 | or { return } | or { panic('$1') }$0"},
		{"fn f(m map[string]int) {\n\tx := &m['a'] o¦\n}", "or { return } | or { panic('$1') }$0"},
		{"fn f() {\n\tshared x := open() ¦\n}", "or { return } | or { panic('$1') }$0"},
		{"fn f(s ?string) {\n\tx := s ¦\n}", "or { ${1:''} }$0 | or { return } | or { panic('$1') }$0"},
		{"fn f() !int {\n\treturn maybe() ¦\n}", "or { return error('$1') }$0 | or { ${1:''} }$0 | or { panic('$1') }$0"},
		{"fn f(on bool) {\n\tx := if on { may() ¦ } else { 1 }\n}", "or { ${1:0} }$0 | or { return } | or { panic(err) }"},
		{"fn f() {\n\tif x := may() ¦\n}", ""},
		{"fn f() {\n\tact() ¦ or {}\n}", ""},
		{"fn f() {\n\tx := act ¦\n}", ""},
	} {
		text := head + c.code
		before, after, _ := strings.Cut(text, "¦")
		dir := vtest.Write(t, "-- v.mod --\nModule {}\n-- main.v --\n"+before+after+"\n"+things)
		list := ide.Complete(cache.New(vtest.Config()), filepath.Join(dir, "main.v"), len(before))
		var got []string
		if list != nil {
			for _, it := range list.Items {
				if it.Kind == ide.KindSnippet {
					if it.Snippet != "" {
						got = append(got, it.Snippet)
					} else {
						got = append(got, it.Insert)
					}
				}
			}
		}
		if got := strings.Join(got, " | "); got != c.want {
			t.Errorf("%s\nis %q\nwant %q", c.code, got, c.want)
		}
	}
}
