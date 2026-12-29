package cache

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

func TestImports(t *testing.T) {
	src := "module main\r\n\r\nimport os\r\nimport net.http as web\nimport  time { now,\n\tsleep }\nimport x.y{z}\nimport a// b\nimport c /* d */\n" +
		"import e; import f\nimport \nimportant := 1\n\nfn main() {\n\timport_it()\n}\nimport last"
	got := imports(src)
	want := []string{"os", "net.http", "time", "x.y", "a", "c", "e", "last"}
	if !slices.Equal(got, want) {
		t.Errorf("got %q, want %q", got, want)
	}
	// The parser agrees about those of a usual file.
	src = "module main\n\nimport os\nimport net.http as web\nimport time { now }\n\nfn main() {}\n"
	var parsed []string
	for _, d := range syntax.Parse(src).Decls {
		if im, ok := d.(*syntax.ImportDecl); ok {
			var names []string
			for _, n := range im.Path {
				names = append(names, n.Text(src))
			}
			parsed = append(parsed, strings.Join(names, "."))
		}
	}
	if got := imports(src); !slices.Equal(got, parsed) {
		t.Errorf("got %q, the parser %q", got, parsed)
	}
}

// TestModule reads the module of files whose clause is around the end of what is read at
// first.
func TestHead(t *testing.T) {
	dir := t.TempDir()
	s := New(project.Config{})
	const size = 4096
	comment := func(n int) string { return "//" + strings.Repeat("a", n-3) + "\n" }
	for what, src := range map[string]string{
		"empty":     "",
		"short":     "module short\n",
		"no end":    "module noend",
		"none":      comment(100),
		"none long": comment(size) + comment(size),
		"long line": comment(2 * size),
		"far":       comment(3*size) + "module far\n",
		"cut":       comment(size-9) + "module cut_in_two\n",
		"cut early": comment(size-3) + "module early\n",
		"exact":     comment(size-13) + "module exact\n",
		"exact end": comment(size-9) + "module ab",
	} {
		path := filepath.Join(dir, "file.v")
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		if got, want := s.Head(path), project.ReadHead(src); got != want {
			t.Errorf("%s: got %v, want %v", what, got, want)
		}
	}
	if got := s.Head(filepath.Join(dir, "missing.v")); got != (project.Head{}) {
		t.Errorf("a file that does not exist is of %v", got)
	}
}
