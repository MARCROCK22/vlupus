package server

import (
	"encoding/json"
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

const strange = `module strange

@[params]
pub struct Año { // ñ is not a letter in V
	a   map[string][]&int
	b		fn (x int,
		y /* "é𝕍"	\ */ string) !int = unsafe { nil } // é
}

/* é𝕍 */ fn   (mut  x  &Thing[T])   long  (a /* <"\é𝕍"> */ int,
	b ...string) ?(int,   string) { return none }

$if linux { fn only() {} } $else { const other = '𝕍' }
$match @OS { 'linux' { __global volatile C.x int } $else { union U { Año @[é] pub int } } }
interface Both { a int
	b() int }
enum E { one two = 5 }
type Sum = Año | E
const ( x = 1
	y = '𝕍é' ) fn after() {}
fn C.puts(&char) int
struct Unfinished { a
fn (
`

// tree converts symbols one by one, for encoding/json.
func tree(f *cache.File, list []ide.Symbol) []lsp.DocumentSymbol {
	out := []lsp.DocumentSymbol{}
	for _, s := range list {
		out = append(out, lsp.DocumentSymbol{
			Name: s.Name, Detail: s.Detail, Kind: int(s.Kind), Range: rangeOf(f, s.Span.Union(s.NameSpan)),
			SelectionRange: rangeOf(f, s.NameSpan), Children: tree(f, s.Children),
		})
	}
	return out
}

// flat is tree without levels.
func flat(uri string, list []lsp.DocumentSymbol, in string) []lsp.SymbolInformation {
	out := []lsp.SymbolInformation{}
	for _, s := range list {
		out = append(out, lsp.SymbolInformation{Name: s.Name, Kind: s.Kind, Location: lsp.Location{URI: uri, Range: s.Range}, ContainerName: in})
		out = append(out, flat(uri, s.Children, s.Name)...)
	}
	return out
}

// TestSymbolsJSON checks what is written by hand, with the code of V too if there is any.
func TestSymbolsJSON(t *testing.T) {
	sources := []string{strange, strings.ReplaceAll(strange, "\n", "\r\n"), ""}
	for i := range len(strange) { // as it is while it is being written
		sources = append(sources, strange[:i])
	}
	for _, f := range vtest.Split(demo) {
		sources = append(sources, f.Text)
	}
	for _, root := range []string{vtest.Config().VRoot, os.Getenv("VROOT")} {
		filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
			if err == nil && !d.IsDir() && cache.IsSource(path) {
				b, _ := os.ReadFile(path)
				sources = append(sources, string(b))
			}
			return nil
		})
	}
	count := 0
	for _, src := range sources {
		f := cache.NewFile("a.v", src)
		list := ide.Symbols(f)
		want := tree(f, list)
		lines := f.Lines().Cursor()
		raw := appendSymbols(nil, &lines, list)
		if n := sizeOf(list); n < len(raw)*9/10 || n > len(raw)*13/10 && len(list) > 0 {
			t.Fatalf("%d bytes were expected, not %d, for %s", n, len(raw), src)
		}
		var a, b any
		if err := json.Unmarshal(raw, &a); err != nil {
			t.Fatalf("%v in %s", err, raw)
		}
		wantRaw, _ := json.Marshal(want)
		json.Unmarshal(wantRaw, &b)
		if !reflect.DeepEqual(a, b) {
			t.Fatalf("got %s\nwant %s\nfor %s", raw, wantRaw, src)
		}
		if got, want := flatSymbols("u", f.Lines(), list), flat("u", want, ""); !slices.Equal(got, want) {
			t.Fatalf("got %v\nwant %v\nfor %s", got, want, src)
		}
		count += len(list)
	}
	t.Logf("%d symbols in %d sources", count, len(sources))
}

// TestSymbolsAgain asks for the symbols of the same version of a file, and of others.
func TestSymbolsAgain(t *testing.T) {
	c := start(t, demo, nil)
	c.open("main.v")
	names := func() (out []string) {
		var list []lsp.DocumentSymbol
		c.call("textDocument/documentSymbol", c.at("main.v", "|module main"), &list)
		for _, s := range list {
			out = append(out, s.Name+" "+s.Detail)
			if got := c.show(c.uri("main.v"), s.SelectionRange); !strings.HasSuffix(got, ":"+s.Name) {
				t.Errorf("%s is at %s", s.Name, got)
			}
		}
		return out
	}
	first := names()
	c.equal("symbols", first, []string{"Config struct", "area_of fn (c Config, scale int) !int", "main fn ()"})
	c.equal("the same version", names(), first)
	c.edit("main.v", "import os\n", "import os\n\nconst added = 'é'\n")
	c.equal("after an edit", names(), append([]string{"added const"}, first...))
	c.edit("main.v", "const added = 'é'\n", "")
	c.equal("without it", names(), first)
}
