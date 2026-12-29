package ide_test

import (
	"cmp"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// taken completes at the ¦ of main.v in an archive and returns the file once that the item called
// label is taken, with the places to go to, or "" if there is no such item.
func taken(t *testing.T, archive, label string) string {
	t.Helper()
	at, text := -1, ""
	for _, f := range vtest.Split(archive) {
		if before, after, ok := strings.Cut(f.Text, "¦"); ok {
			at, text = len(before), before+after
		}
	}
	dir := vtest.Write(t, strings.Replace(archive, "¦", "", 1))
	list := ide.Complete(cache.New(vtest.Config()), filepath.Join(dir, "main.v"), at)
	if list == nil {
		return ""
	}
	i := slices.IndexFunc(list.Items, func(it ide.Choice) bool { return it.Label == label })
	if i < 0 {
		var labels []string
		for _, it := range list.Items {
			labels = append(labels, it.Label)
		}
		t.Logf("there is no %s in %v", label, labels)
		return ""
	}
	it := list.Items[i]
	edits := append([]ide.Edit{{Span: list.Replace, New: cmp.Or(it.Snippet, it.Insert, it.Label)}}, it.Edits...)
	slices.SortFunc(edits, func(a, b ide.Edit) int { return b.Span.Pos() - a.Span.Pos() })
	for _, e := range edits {
		text = text[:e.Span.Pos()] + e.New + text[e.Span.End():]
	}
	return text
}

// TestPostfix writes code around the value before a dot.
func TestPostfix(t *testing.T) {
	const head = "module main\n\nimport things\n\ntype Any = things.Opts | []int\n\nenum Side {\n\tleft\n\tright\n}\n\nstruct S {\nmut:\n\tnames []string\n}\n\n" +
		"type Expr = Num(int) | Void\n\nfn may() !int {\n\treturn 1\n}\n\nfn maybe() ?string {\n\treturn none\n}\n\nfn side() ?Side {\n\treturn none\n}\n\nfn table() !map[string]int {\n\treturn error('')\n}\n\n" +
		"fn (s Side) str() string {\n\treturn s.word() + short(s)\n}\n\nfn pair() !(int, int, Side) {\n\treturn error('')\n}\n\n" +
		"@[nocopy]\nstruct Only {}\n\ntype May = ?int\n\nfn act() ! {}\n\n"
	for _, c := range []struct{ code, label, want string }{
		{"fn f(items []int) {\n\titems.¦\n}", "for!", "for ${1:item} in items {\n\t$0\n}"},
		{"fn f(items []int) {\n\titems.fo¦\n}", "fori!", "for ${1:i}, ${2:item} in items {\n\t$0\n}"},
		{"fn f(items []int) {\n\titems.for¦\n}", "for!", "for ${1:item} in items {\n\t$0\n}"},
		{"fn f(items []int) {\n\titems.for!¦\n}", "for!", "for ${1:item} in items {\n\t$0\n}"},
		{"fn f(items []int, item int) {\n\titems.¦\n}", "for!", "for ${1:item2} in items {\n\t$0\n}"},
		{"fn f(list []things.Opts) {\n\tlist.¦\n}", "for!", "for ${1:opts} in list {\n\t$0\n}"},
		{"fn f(s S) {\n\ts.names.¦\n}", "for!", "for ${1:name} in s.names {\n\t$0\n}"},
		{"fn f(m map[string]int) {\n\tm.¦\n}", "for!", "for ${1:key}, ${2:n} in m {\n\t$0\n}"},
		{"fn f(n int) {\n\tn.¦\n}", "for!", "for ${1:i} in 0 .. n {\n\t$0\n}"},
		{"fn f(n int) {\n\tn.¦\n}", "print!", "println(n)"},
		{"fn f(n int) {\n\tn.¦\n}", "return!", ""},
		{"fn f(n int) int {\n\tn.¦\n}", "return!", "return n"},
		{"fn f(n int) !int {\n\tmay().¦\n}", "return!", ""},
		{"fn f(n int) string {\n\tn.¦\n}", "return!", ""},
		{"fn f(n int) {\n\tn.str().¦\n}", "var!", "${1:s} := n.str()$0"},
		{"fn f(s &S) {\n\ts.¦\n}", "var!", ""}, // V does not let it keep the reference
		{"fn (o &S) f() {\n\to.¦\n}", "var!", "${1:s} := o$0"},
		{"fn f(l []int) {\n\tl.¦\n}", "var!", "${1:list} := l.clone()$0"},
		{"fn f() ! {\n\tmay().¦\n}", "var!", "${1:n} := may() or { return err }$0"},
		{"fn f() {\n\tmay().¦\n}", "var!", "${1:n} := may() or { ${2:0} }$0"},
		{"fn f() {\n\tact().¦\n}", "var!", ""},
		{"fn f() {\n\tact().¦\n}", "or!", "act() or { return }"},
		{"fn main() {\n\tact().¦\n}", "or!", "act() or { panic(err) }"},
		{"fn f() !int {\n\tact().¦\n}", "or!", "act() or { return err }"},
		{"fn f() !int {\n\tn := maybe().¦\n}", "or!", "n := maybe() or { return error('$1') }$0"},
		{"fn f() ?int {\n\tn := maybe().¦\n}", "or!", "n := maybe() or { return none }"},
		{"fn f() int {\n\tn := maybe().¦\n}", "or!", "n := maybe() or { ${1:''} }$0"},
		{"fn f() int {\n\tn := side().¦\n}", "or!", "n := side() or { ${1:Side.left} }$0"},
		{"fn f(m map[string]?int) {\n\tn := m['a'].¦\n}", "or!", "n := m['a'] or { ${1:0} }$0"},
		{"fn f(m map[string]?int) {\n\tn := &m['a'].¦\n}", "or!", "n := &m['a'] or { return }"},
		{"fn main() {\n\tn := table().¦\n}", "or!", "n := table() or { ${1:map[string]int{\\}} }$0"},
		{"fn f() {\n\tdefer {\n\t\tact().¦\n\t}\n}", "or!", "act() or { panic(err) }"},
		{"fn f() {\n\tn := maybe().¦\n}", "print!", ""},
		{"fn f() {\n\tmaybe().¦\n}", "if!", "if ${1:s} := maybe() {\n\t$0\n}"},
		{"fn f(on bool) {\n\ton.¦\n}", "if!", "if on {\n\t$0\n}"},
		{"fn f(o ?int) {\n\to.¦\n}", "ifnone!", "if o == none {\n\t$0\n}"},
		{"fn f(o &S) {\n\to.¦\n}", "ifnotnil!", "if o != unsafe { nil } {\n\t$0\n}"},
		{"fn f(mut l []int) {\n\tl.¦\n}", "append!", "l << $0"},
		{"fn f(l []int) {\n\tl.¦\n}", "append!", ""},
		{"fn f(mut s S) {\n\ts.names.¦\n}", "append!", "s.names << $0"},
		{"fn f(s Side) {\n\ts.¦\n}", "match!", "match s {\n\t.left {$1}\n\t.right {$2}\n}$0"},
		{"fn f(e Expr) {\n\te.¦\n}", "match!", "match e {\n\tExpr.Num {$1}\n\tExpr.Void {$2}\n}$0"},
		{"fn f(a Any) {\n\ta.¦\n}", "match!", "match a {\n\tthings.Opts {$1}\n\t[]int {$2}\n}$0"},
		{"fn f() {\n\tthings.¦\n}", "print!", ""},
		{"fn f() {\n\tS.¦\n}", "print!", ""},
		{"fn f(n int) {\n\tprintln(n.¦)\n}", "print!", ""},

		// The names that V does not take.
		{"fn f(ints []int) {\n\tints.¦\n}", "for!", "for ${1:int2} in ints {\n\t$0\n}"},
		{"fn f(maps []int) {\n\tmaps.¦\n}", "for!", "for ${1:map2} in maps {\n\t$0\n}"},
		{"fn f(mains []int) {\n\tmains.¦\n}", "for!", "for ${1:main2} in mains {\n\t$0\n}"},

		// Several values.
		{"fn f() {\n\tpair().¦\n}", "var!", "${1:n}, ${2:n2}, ${3:side2} := pair() or { return }$0"},
		{"fn f() {\n\tpair().¦\n}", "if!", "if ${1:n}, ${2:n2}, ${3:side2} := pair() {\n\t$0\n}"},

		// The line is what the block gives.
		{"fn f(on bool) {\n\tx := if on { may().¦ } else { 1 }\n}", "var!", ""},
		{"fn f(on bool) {\n\tx := if on { may().¦ } else { 1 }\n}", "or!", "x := if on { may() or { ${1:0} }$0 } else { 1 }"},
		{"fn f(on bool) {\n\tx := if on { if on { may().¦ } else { 2 } } else { 1 }\n}", "if!", ""},
		{"fn f(s Side) int {\n\treturn match s {\n\t\t.left { may().¦ }\n\t\telse { 1 }\n\t}\n}", "if!", ""},
		{"fn f(n int) {\n\tx := unsafe { n.¦ }\n}", "print!", ""},
		{"fn f(n int) {\n\tx := may() or { n.¦ }\n}", "print!", ""},
		{"fn f(n int) {\n\tif n == 1 { n.¦ } else { act()! }\n}", "print!", "if n == 1 { println(n) } else { act()! }"},

		// Something shared needs a lock.
		{"fn f(shared s S) {\n\ts.¦\n}", "print!", ""},
		{"fn f(shared s S) {\n\ts.names.¦\n}", "for!", ""},
		{"fn f() {\n\tshared n := S{}\n\tn.¦\n}", "var!", ""},
		{"fn f(shared s S) {\n\trlock s { s.names.¦ }\n}", "print!", "rlock s { println(s.names) }"},

		// What V does not print, copy or take in an if.
		{"fn (s Side) word() string {\n\ts.¦\n}", "print!", ""},
		{"fn short(s Side) string {\n\ts.¦\n}", "print!", ""},
		{"fn f(l [2]voidptr) {\n\tl.¦\n}", "var!", ""},
		{"fn f() {\n\tint(-1).¦\n}", "for!", ""},
		{"fn f() {\n\tint(3).¦\n}", "for!", "for ${1:i} in 0 .. int(3) {\n\t$0\n}"},
		{"fn f(l [2]int) {\n\tl.reverse().¦\n}", "for!", ""},
		{"fn f(l [2]int) {\n\tl.¦\n}", "for!", "for ${1:n} in l {\n\t$0\n}"},
		{"fn f() {\n\t?map[string]int(none).¦\n}", "var!", ""},
		{"fn f() {\n\tnothing().¦\n}\n\nfn nothing() ? {}", "print!", ""},
		{"fn f(o ?struct { a int }) {\n\to.¦\n}", "var!", "${1:value} := o or { return }$0"},
		{"@[noalloc: strict]\nfn f(items []int) {\n\titems.¦\n}", "var!", ""},
		{"@[noalloc: strict]\nfn f(items []int) {\n\titems.¦\n}", "print!", ""},
		{"@[noalloc]\nfn f(n int) {\n\tn.¦\n}", "var!", "${1:n2} := n$0"},
		{"fn (s Side) near() string {\n\ts.¦\n}", "print!", "println(s)"},
		{"fn (f Far) far() string {\n\tf.¦\n}\n-- far.v --\nmodule main\n\nstruct Far {}\n\nfn (f Far) str() string {\n\treturn f.far()\n}", "print!", ""},
		{"fn f(c char) {\n\tc.¦\n}", "print!", ""},
		{"fn f(l [2]&S) {\n\tl.¦\n}", "var!", ""},
		{"fn f(o Only) {\n\to.¦\n}", "var!", ""},
		{"fn f(m May) {\n\tm.¦\n}", "if!", ""},
		{"fn f() {\n\t?int(1).¦\n}", "if!", ""},

		// V takes the name after the dot from the next line.
		{"fn f(items []int) {\n\titems.¦\n\tprintln('')\n}", "for!", "for ${1:item} in items {\n\t$0\n}"},
		{"fn f(n int) {\n\tn.¦\n\ta := 1\n}", "print!", "println(n)\n\ta := 1"},
		{"fn f(n int) {\n\tm := n.¦\n\tprintln('')\n}", "print!", ""},
		{"fn f() int {\n\tn := maybe().¦\n\tprintln('')\n}", "or!", "n := maybe() or { ${1:''} }$0\n\tprintln('')"},
	} {
		got := taken(t, "-- v.mod --\nModule {}\n-- main.v --\n"+head+c.code+"\n"+things, c.label)
		_, got, _ = strings.Cut(got, "fn act() ! {}\n\n")
		_, got, _ = strings.Cut(got, "{\n\t")
		got = strings.TrimPrefix(got, "defer {\n\t\t")
		if got, _, _ = strings.Cut(got, "\n}\n"); strings.Contains(c.want, "$0\n}") && got != "" {
			got += "\n}"
		}
		got = strings.TrimSuffix(got, "\n\t}")
		if strings.TrimSuffix(got, "\n}") != strings.TrimSuffix(c.want, "\n}") {
			t.Errorf("%s\nwith %s it is %q\nwant %q", c.code, c.label, got, c.want)
		}
	}
}

// TestPostfixInBuiltin does not print a number in the method that println calls for it.
func TestPostfixInBuiltin(t *testing.T) {
	path := filepath.Join(vtest.Config().VRoot, "vlib", "builtin", "string.v")
	text, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	const head = "pub fn (n int) str() string {\n"
	before, after, _ := strings.Cut(string(text), head)
	before += head + "\tn."
	list := ide.Complete(cache.New(vtest.Config()).WithOpen(path, before+"\n"+after, 1), path, len(before))
	has := func(label string) bool {
		return slices.ContainsFunc(list.Items, func(it ide.Choice) bool { return it.Label == label })
	}
	if !has("var!") || has("print!") {
		t.Errorf("var! is offered: %v, print!: %v", has("var!"), has("print!"))
	}
}
