package sema_test

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

var noted = regexp.MustCompile(` // (ERROR|WARNING|NOTICE) `)

// notes returns what is said of a file, and what its comments announce, with how serious it is.
func notes(s *cache.Snapshot, path string) (got, want []string) {
	f := s.File(path)
	names := map[sema.Severity]string{sema.Error: "ERROR", sema.Warning: "WARNING", sema.Notice: "NOTICE"}
	for _, e := range f.SyntaxErrors() {
		line, _ := f.Lines().Position(int(e.Pos))
		got = append(got, fmt.Sprintf("%d: syntax: %s", line+1, e.Msg))
	}
	for _, d := range s.Problems(path) {
		line, _ := f.Lines().Position(d.Span.Pos())
		got = append(got, fmt.Sprintf("%d: %s %s", line+1, names[d.Severity], d.Msg))
	}
	for i, line := range strings.Split(f.Text(), "\n") {
		line = strings.TrimRight(line, "\r")
		at := noted.FindAllStringSubmatchIndex(line, -1)
		for k, m := range at {
			end := len(line)
			if k+1 < len(at) {
				end = at[k+1][0]
			}
			want = append(want, fmt.Sprintf("%d: %s %s", i+1, line[m[2]:m[3]], line[m[1]:end]))
		}
	}
	slices.Sort(got)
	slices.Sort(want)
	return got, want
}

// TestNotes runs over programs that V compiles, more or less, and has something to say about.
func TestNotes(t *testing.T) {
	b, err := os.ReadFile(filepath.Join("testdata", "notes.txt"))
	if err != nil {
		t.Fatal(err)
	}
	s := cache.New(vtest.Config())
	dir := vtest.Write(t, strings.ReplaceAll(string(b), "\r\n", "\n"))
	for _, f := range vtest.Split(string(b)) {
		if filepath.Ext(f.Name) != ".v" {
			continue
		}
		got, want := notes(s, filepath.Join(dir, filepath.FromSlash(f.Name)))
		for _, x := range got {
			if !slices.Contains(want, x) {
				t.Errorf("%s:%s", f.Name, x)
			}
		}
		for _, x := range want {
			if !slices.Contains(got, x) {
				t.Errorf("%s: nothing says %s", f.Name, x)
			}
		}
	}
}

// TestDeprecatedSince has what V says as the days go by.
func TestDeprecatedSince(t *testing.T) {
	for days, want := range map[int]sema.Severity{
		-1: sema.Notice, 0: sema.Warning, 1: sema.Warning, project.Patience - 1: sema.Warning, project.Patience + 1: sema.Error,
	} {
		since := time.Now().AddDate(0, 0, -days).Format(time.DateOnly)
		dir := vtest.Write(t, "-- main.v --\n@[deprecated: 'x'; deprecated_after: '"+since+"']\nfn old() {\n}\n\nfn main() {\n\told()\n}\n")
		found := cache.New(vtest.Config()).Problems(filepath.Join(dir, "main.v"))
		if len(found) != 1 || found[0].Severity != want || !strings.Contains(found[0].Msg, since) {
			t.Errorf("%d days after: got %v, want %v", days, found, want)
		}
	}
}
