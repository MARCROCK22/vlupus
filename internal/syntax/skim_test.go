package syntax

import (
	"fmt"
	"io/fs"
	"math/rand/v2"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"testing"
)

// declared lists what a file declares, and where it begins.
func declared(f *File) string {
	var b strings.Builder
	if f.Module != nil {
		fmt.Fprintln(&b, "module", f.Module.Name.Name, f.Module.Span)
	}
	b.WriteString(imported(f.Imports))
	name := func(what string, id *Ident, n Node) {
		if id != nil && id.Name != "" {
			fmt.Fprintln(&b, what, id.Name, id.Span, n.Pos())
		}
	}
	var list func(decls []Stmt)
	list = func(decls []Stmt) {
		for _, d := range decls {
			switch d := d.(type) {
			case *FnDecl:
				name("fn "+d.Lang, d.Name, d)
				name("static", d.Static, d)
				if d.Receiver != nil && d.Receiver.Type != nil {
					fmt.Fprintln(&b, "of", f.Src[d.Receiver.Type.Pos():d.Receiver.Type.End()])
				}
			case *StructDecl:
				name("struct "+d.Lang, d.Name, d)
			case *InterfaceDecl:
				name("interface "+d.Lang, d.Name, d)
			case *EnumDecl:
				name("enum", d.Name, d)
			case *TypeDecl:
				name("type "+d.Lang, d.Name, d)
			case *ConstDecl:
				for _, sp := range d.Specs {
					name("const", sp.Name, sp)
				}
			case *GlobalDecl:
				for _, sp := range d.Specs {
					name("global", sp.Name, sp)
				}
			case *ComptimeIfDecl:
				for _, br := range d.If.Branches {
					list(br.Body.Stmts)
				}
			}
		}
	}
	list(f.Decls)
	return b.String()
}

func imported(list []*ImportDecl) string {
	var b strings.Builder
	for _, im := range list {
		fmt.Fprint(&b, "import ", im.Span)
		for _, id := range im.Path {
			fmt.Fprint(&b, " ", id.Name)
		}
		fmt.Fprintln(&b)
	}
	return b.String()
}

// skims reports whether Skim does without Heads.
func skims(src string) bool {
	l := newLexer(src, 0, 0)
	l.skips = skipsAll
	l.run(0, func() bool { return false })
	f, sure := l.file()
	return sure && len(f.errors) == 0
}

func TestSkim(t *testing.T) {
	for _, tt := range []struct {
		src  string
		skip bool // Heads is not needed
	}{
		{"#!/usr/bin/env v\nmodule main\nimport os\nfn main() {\n\tprintln('}')\n}\nfn b() {}\n", true},
		{"pub fn (mut s []Foo) a[T](x fn (int) int) !(int, string) {\n\tif x { y() } // }\n\t/* } /* } */ */\n}\nconst a = 1\n", true},
		{"fn a() {\n\tx := '${b['}']} {'\n\ty := r'\\'\n\tz := c\"}\"\n\tw := `}`\n\tv := `\\``\n}\nfn b() {}\n", true},
		{"pub struct A {\n\tb struct {\n\t\tc int = '}'\n\t}\n}\nenum B as u8 {\n\ta = 1\n}\ninterface Cc {\n\td() int\n}\nunion D {}\n", true},
		{"$if linux {\n\tfn a() { b() }\n\tstruct C { d int }\n} $else {\n\tfn e() {}\n}\nfn f() {}\n", true},
		{"$if linux {\n\t$if a ? {\n\t\timport b\n\t} $else {\n\t\timport c\n\t}\n}\nfn d() {}\n", true},
		{"type Aa = fn (int) int\n\n$if linux {\n\tfn b() {}\n}\n", true},
		{"const a = fn () int {\n\treturn 1\n}\nconst b = [\n\t'x',\n]\nfn c() {\n}\n", true},
		{"fn C.a(b int) int\n\nfn c()\n{\n\td()\n}\nstruct C.E {\n\tf int\n}\n", true},
		{"fn a(b int,\n\tc int) !int {\n\t#include <x{.h>\n}\nfn d() struct { e int } {\n\treturn 1\n}\nfn f() {}\n", false}, // the first brace is that of a type
		{"@[attr: 'x{']\nfn (a A) + (b A) A {\n\treturn a\n}\n@[inline]\npub fn b() {}\n", true},
		{"fn a() {}\nprintln('a')\nfor x in y {\n\tz()\n}\nif b { c() }\n", true},
		{"fn a() {\n\tb(\n}\nfn c() {}\n", false},       // a parenthesis is missing
		{"fn a() {\n\tif b {\n}\n\nfn c() {}\n", false}, // a brace
		{"fn a() {\n\tb('x)\n}\n\nfn c() {}\n", false},  // a quote
		{"fn a() {\n\tb := foo['a, int]('}')\n}\nfn c() {\n}\n", true},
		{"@[has_globals]\nmodule a\n\nimport b.c { D, e }\nimport f as g\nimport h {\n\ti\n}\n\n@[inline]\nfn j() {\n}\n", true},
		{"import a\n[deprecated]\n@[b; c]\nfn d() {}\n", true},
		{"import a\nfn b() {}\nimport c\n", true},
		{"import a\n// import b\nfn important() {}\n", true},
		{"import a {\nb }\nimport c", true},
		{"#!/usr/bin/env v\nimport a // b\nprintln('import c')\n", true},
		{"import a.\nfn b() {}\n", false}, // a name
		{"module a\n\n$match @OS {\n\t'linux' {\n\t\timport b\n\t}\n}\n$if c ? {\n\t$if d ? {\n\t\timport e\n\t}\n}\nfn f() {}\n", true},
		{"fn a() {}\n}\nfn b() {}\n", false},
		{"fn a() {", false},
	} {
		if got := skims(tt.src); got != tt.skip {
			t.Errorf("does without Heads: %v\n%s", got, tt.src)
		}
		if got, want := declared(Skim(tt.src)), declared(Parse(tt.src)); got != want {
			t.Errorf("%s\n got %s\nwant %s", tt.src, got, want)
		}
		if got, want := imported(Imports(tt.src)), imported(Parse(tt.src).Imports); got != want {
			t.Errorf("%s\n got %s\nwant %s", tt.src, got, want)
		}
	}
}

// Only what is surely the end of a body is taken for it, and most strings do not make it
// unsure.
func TestBodyEnd(t *testing.T) {
	for _, tt := range []struct {
		body string // the text after the brace
		sure bool
	}{
		{"\tb(a, 'c, {d')\n}", true},
		{"\tb := [c, 'd, {e', 'f, g]']\n}", true},
		{"\tb['c, {d'] = &'e {'\n}", false}, // it only looks like a lifetime
		{"\tb := c['d, int]('}')\n}", false},
		{"\tb := fn ['d, int]('}')\n}", false},
		{"\tb(&'d int, '}')\n}", false},
		{"\tb(c]\n}", false},
		{"\t$if b {\n\t\tc.$(d)\n\t}\n}", true},
		{"\t${\n\t}\n}", false},
	} {
		end, sure := bodyEnd("{"+tt.body, 1)
		if sure != tt.sure || sure && end != len(tt.body) {
			t.Errorf("%s: got %d, %v", tt.body, end, sure)
		}
	}
}

// TestSkimSources compares Skim with Parse on the code of V, whole and damaged.
func TestSkimSources(t *testing.T) {
	root := os.Getenv("VROOT")
	if root == "" {
		t.Skip("VROOT is not set")
	}
	var wg sync.WaitGroup
	var mu sync.Mutex
	files, parsed, damaged, differ := 0, 0, 0, 0
	work := make(chan string)
	for range runtime.GOMAXPROCS(0) {
		wg.Go(func() {
			for path := range work {
				b, err := os.ReadFile(path)
				if err != nil {
					continue
				}
				src := string(b)
				skipped := skims(src)
				whole := Parse(src)
				if got, want := declared(Skim(src))+imported(Imports(src)), declared(whole)+imported(whole.Imports); got != want {
					t.Errorf("%s:\n got %.2000s\nwant %.2000s", path, got, want)
				}
				mu.Lock()
				files++
				if !skipped {
					parsed++
				}
				mu.Unlock()
				if len(src) < 10 {
					continue
				}
				r := rand.New(rand.NewPCG(uint64(len(src)), 1))
				pieces := []string{".", "(", ")", "{", "}", "[", "]", "'", "`", "\"", "${", ",", " := ", " or {", "fn ", "mut ", "?", "\n", "if ", "match ", "struct ", "$if ", "@[", "&", "/*", "//", "#", "asm ", "sql "}
				for range 3 {
					off := r.IntN(len(src))
					var text string
					switch r.IntN(4) {
					case 0:
						text = src[:off]
					case 1:
						text = src[:off] + src[min(len(src), off+r.IntN(40)):]
					case 2:
						text = src[:off] + pieces[r.IntN(len(pieces))] + src[off:]
					case 3:
						end := off + strings.IndexByte(src[off:]+"\n", '\n')
						text = src[:off] + pieces[r.IntN(len(pieces))] + src[end:]
					}
					whole := Parse(text)
					got, want := declared(Skim(text))+imported(Imports(text)), declared(whole)+imported(whole.Imports)
					mu.Lock()
					damaged++
					if got != want {
						if differ++; differ <= 10 {
							t.Errorf("%s damaged at %d, %q:\n got %.600s\nwant %.600s", path, off, text[max(0, off-60):min(len(text), off+60)], got, want)
						}
					}
					mu.Unlock()
				}
			}
		})
	}
	filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() && (strings.HasSuffix(p, ".v") || strings.HasSuffix(p, ".vsh")) {
			work <- p
		}
		return nil
	})
	close(work)
	wg.Wait()
	t.Logf("%d files, %d of them in two ways; %d damaged, %d of them differ", files, parsed, damaged, differ)
}
