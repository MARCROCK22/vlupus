package ide_test

import (
	"cmp"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

// TestSnippets looks at pieces of code that V was asked about, most of them wrong or not finished.
// Each line of the file has the first error, or `-`, a tab and the code: what goes in main, or a
// whole file after `@@`, with ⏎ and ⇥ for the ends of its lines and its tabs. V refuses those with an
// error, or takes them for something else without a word, and compiles the others.
func TestSnippets(t *testing.T) {
	root := os.Getenv("VROOT")
	if root == "" {
		t.Skip("VROOT is not set")
	}
	b, err := os.ReadFile(filepath.Join("testdata", "snippets.txt"))
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	s := cache.New(project.Config{VRoot: project.Clean(root), Target: project.Host()})
	n := 0
	for line := range strings.Lines(string(b)) {
		want, code, ok := strings.Cut(strings.TrimRight(line, "\r\n"), "\t")
		if !ok {
			continue
		}
		n++
		t.Run(fmt.Sprint(n), func(t *testing.T) {
			src := strings.NewReplacer("⏎", "\n", "⇥", "\t").Replace(code)
			if whole, ok := strings.CutPrefix(src, "@@"); ok {
				src = whole + "\n"
			} else {
				src = "fn main() {\n" + src + "\n}\n"
			}
			path := filepath.Join(dir, fmt.Sprint(n), "a.v")
			if err := os.MkdirAll(filepath.Dir(path), 0o777); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(path, []byte(src), 0o666); err != nil {
				t.Fatal(err)
			}
			if got := firstError(s, project.Clean(path)); got != want {
				t.Errorf("got %s\nwant %s\n%s", got, want, src)
			}
		})
	}
}

// firstError returns where the first error of a file is and what it says, `-` if there is none.
func firstError(s *cache.Snapshot, path string) string {
	all := slices.DeleteFunc(ide.Diagnostics(s, path), func(d sema.Diag) bool { return d.Severity != sema.Error })
	if len(all) == 0 {
		return "-"
	}
	first := slices.MinFunc(all, func(a, b sema.Diag) int {
		return cmp.Or(cmp.Compare(a.Span.P, b.Span.P), cmp.Compare(a.Msg, b.Msg))
	})
	line, col := s.File(path).Lines().Position(first.Span.Pos())
	return fmt.Sprintf("%d:%d %s", line+1, col+1, first.Msg)
}
