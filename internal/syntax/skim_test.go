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

// declared lists what a file declares, and where.
func declared(f *File) string {
	var b strings.Builder
	if f.Module != nil {
		fmt.Fprintln(&b, "module", f.Module.Name.Name, f.Module.Span)
	}
	for _, im := range f.Imports {
		fmt.Fprint(&b, "import ", im.Span)
		for _, id := range im.Path {
			fmt.Fprint(&b, " ", id.Name)
		}
		fmt.Fprintln(&b)
	}
	name := func(what string, id *Ident, n Node) {
		if id != nil && id.Name != "" {
			fmt.Fprintln(&b, what, id.Name, id.Span, n.Pos(), n.End())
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

// skims reports whether Skim does without Parse.
func skims(src string) bool {
	l := &lexer{src: src}
	if !l.skim() {
		return false
	}
	p := &parser{src: src, toks: l.toks}
	p.file(&File{Src: src})
	return len(p.errs) == 0
}

func TestSkim(t *testing.T) {
	for _, tt := range []struct {
		src  string
		skip bool // the bodies can be skipped
	}{
		{"#!/usr/bin/env v\nmodule main\nimport os\nfn main() {\n\tprintln('}')\n}\nfn b() {}\n", true},
		{"pub fn (mut s []Foo) a[T](x fn (int) int) !(int, string) {\n\tif x { y() } // }\n\t/* } /* } */ */\n}\nconst a = 1\n", true},
		{"fn a() {\n\tx := '${b['}']} {'\n\ty := r'\\'\n\tz := c\"}\"\n\tw := `}`\n\tv := `\\``\n}\nfn b() {}\n", true},
		{"pub struct A {\n\tb struct {\n\t\tc int = '}'\n\t}\n}\nenum B as u8 {\n\ta = 1\n}\ninterface C {\n\td() int\n}\nunion D {}\n", true},
		{"$if linux {\n\tfn a() { b() }\n\tstruct C { d int }\n} $else {\n\tfn e() {}\n}\nfn f() {}\n", true},
		{"type A = fn (int) int\n\n$if linux {\n\tfn b() {}\n}\n", true},
		{"const a = fn () int {\n\treturn 1\n}\nconst b = [\n\t'x',\n]\nfn c() {\n}\n", true},
		{"fn C.a(b int) int\n\nfn c()\n{\n\td()\n}\nstruct C.E {\n\tf int\n}\n", true},
		{"fn a(b int,\n\tc int) !int {\n\t#include <x{.h>\n}\nfn d() struct { e int } {\n\treturn 1\n}\nfn f() {}\n", true},
		{"@[attr: 'x{']\nfn (a A) + (b A) A {\n\treturn a\n}\n@[inline]\npub fn b() {}\n", true},
		{"println('a')\nfor x in y {\n\tz()\n}\nfn a() {}\nif b { c() }\n", true},
		{"fn a() {\n\tb(\n}\nfn c() {}\n", false},                 // a parenthesis is missing
		{"fn a() {\n\tif b {\n}\n\nfn c() {}\n", false},           // a brace
		{"fn a() {\n\tb('x)\n}\n\nfn c() {}\n", false},            // a quote
		{"fn a() {\n\tb := foo['a, int]()\n}\nfn c() {\n", false}, // that is a lifetime
		{"fn a() {}\n}\nfn b() {}\n", false},
		{"fn a() {", false},
	} {
		if got := skims(tt.src); got != tt.skip {
			t.Errorf("skips the bodies: %v\n%s", got, tt.src)
		}
		if got, want := declared(Skim(tt.src)), declared(Parse(tt.src)); got != want {
			t.Errorf("%s\n got %s\nwant %s", tt.src, got, want)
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
				if got, want := declared(Skim(src)), declared(Parse(src)); got != want {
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
					got, want := declared(Skim(text)), declared(Parse(text))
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
	t.Logf("%d files, %d of them parsed whole; %d damaged, %d of them differ", files, parsed, damaged, differ)
}
