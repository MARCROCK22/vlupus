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
	var now strings.Builder
	defer func() { written(t, "snippets.txt", now.String()) }()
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
			got := firstError(s, project.Clean(path))
			fmt.Fprintf(&now, "%s\t%s\n", got, code)
			if got != want {
				t.Errorf("got %s\nwant %s\n%s", got, want, src)
			}
		})
	}
}

// written writes what the expected results of a test are now in the file name of the directory that WRITE names, if it does.
func written(t *testing.T, name, text string) {
	dir := os.Getenv("WRITE")
	if dir == "" {
		return
	}
	path := filepath.Join(dir, name)
	if err := os.MkdirAll(filepath.Dir(path), 0o777); err != nil {
		t.Error(err)
	}
	if err := os.WriteFile(path, []byte(text), 0o666); err != nil {
		t.Error(err)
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

// TestBodies is TestSnippets for the bodies of many functions of one file, with what is declared for all of them
// before a line that says `===`. What a function returns is between two `@` before its body. Where the first error
// is counts from the line where the body begins.
func TestBodies(t *testing.T) {
	root := os.Getenv("VROOT")
	if root == "" {
		t.Skip("VROOT is not set")
	}
	tables, err := filepath.Glob(filepath.Join("testdata", "bodies", "*.txt"))
	if err != nil || len(tables) == 0 {
		t.Fatal("no tables", err)
	}
	dir := t.TempDir()
	s := cache.New(project.Config{VRoot: project.Clean(root), Target: project.Host()})
	for _, table := range tables {
		name := strings.TrimSuffix(filepath.Base(table), ".txt")
		t.Run(name, func(t *testing.T) {
			b, err := os.ReadFile(table)
			if err != nil {
				t.Fatal(err)
			}
			src, rest, ok := strings.Cut(strings.ReplaceAll(string(b), "\r\n", "\n"), "===\n")
			if !ok {
				t.Fatal("no line with ===")
			}
			type body struct {
				want, code string
				first      int // its first line
			}
			var bodies []body
			line := strings.Count(src, "\n")
			var all strings.Builder
			all.WriteString(src)
			for l := range strings.Lines(rest) {
				want, code, ok := strings.Cut(strings.TrimRight(l, "\n"), "\t")
				if !ok {
					continue
				}
				in, ret := code, ""
				if after, ok := strings.CutPrefix(code, "@"); ok {
					ret, in, _ = strings.Cut(after, "@")
				}
				text := fmt.Sprintf("fn x%d() %s {\n%s\n}\n", len(bodies), ret, strings.ReplaceAll(in, "⏎", "\n"))
				bodies = append(bodies, body{want, code, line + 1})
				line += strings.Count(text, "\n")
				all.WriteString(text)
			}
			all.WriteString("fn main() {}\n")
			path := filepath.Join(dir, name, "a.v")
			if err := os.MkdirAll(filepath.Dir(path), 0o777); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(path, []byte(all.String()), 0o666); err != nil {
				t.Fatal(err)
			}
			path = project.Clean(path)
			got := make([]string, len(bodies))
			diags := ide.Diagnostics(s, path)
			slices.SortFunc(diags, func(a, b sema.Diag) int {
				return cmp.Or(cmp.Compare(a.Span.P, b.Span.P), cmp.Compare(a.Msg, b.Msg))
			})
			for _, d := range diags {
				if d.Severity != sema.Error {
					continue
				}
				at, col := s.File(path).Lines().Position(d.Span.Pos())
				line := int(at)
				i, _ := slices.BinarySearchFunc(bodies, line+2, func(b body, line int) int { return cmp.Compare(b.first, line) })
				if i == 0 {
					t.Errorf("line %d, before the bodies: %s", line+1, d.Msg)
				} else if i--; got[i] == "" {
					got[i] = fmt.Sprintf("%d:%d %s", line+1-bodies[i].first, col+1, d.Msg)
				}
			}
			var now strings.Builder
			fmt.Fprintf(&now, "%s===\n", src)
			for i, b := range bodies {
				fmt.Fprintf(&now, "%s\t%s\n", cmp.Or(got[i], "-"), b.code)
				if cmp.Or(got[i], "-") != b.want {
					t.Errorf("got %s\nwant %s\n%s", cmp.Or(got[i], "-"), b.want, b.code)
				}
			}
			written(t, filepath.Join("bodies", name+".txt"), now.String())
		})
	}
}
