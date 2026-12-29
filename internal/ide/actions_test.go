package ide_test

import (
	"context"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestFixes asks for the changes that solve each problem of the programs in
// testdata/fixes.txt. The file tells which ones there should be and what they do;
// UPDATE=1 writes there what they do now. If VROOT is set, V must not find anything
// wrong in the programs that come out, except where the problems are that are left.
func TestFixes(t *testing.T) {
	const golden = "testdata/fixes.txt"
	data, err := os.ReadFile(golden)
	if err != nil {
		t.Fatal(err)
	}
	var updated strings.Builder
	var judges []func()
	for i, c := range strings.Split(strings.ReplaceAll(string(data), "\r\n", "\n"), "\n=== ") {
		if i == 0 {
			updated.WriteString(c)
			continue
		}
		name, rest, _ := strings.Cut(c, "\n")
		archive, want, _ := strings.Cut(rest, "-- fixes --\n")
		want = strings.TrimSpace(want)
		dir := vtest.Write(t, archive)
		s := cache.New(vtest.Config())
		before := sync.OnceValue(func() string { return ask(t, dir, archive) })
		var got []string
		for _, f := range vtest.Split(archive) {
			path := filepath.Join(dir, filepath.FromSlash(f.Name))
			if !cache.IsSource(path) {
				continue
			}
			var all []ide.Action
			for _, d := range ide.Diagnostics(s, path) {
				all = append(all, ide.Fixes(context.Background(), s, []string{dir}, path, d.Span)...)
			}
			if a := ide.OrganizeImports(context.Background(), s, []string{dir}, path); a != nil {
				all = append(all, *a)
			}
			for _, a := range all {
				edited := edited(a.Edits)
				text := describe(dir, s, a, edited)
				if slices.Contains(got, text) {
					continue
				}
				got = append(got, text)
				if os.Getenv("VROOT") != "" {
					judges = append(judges, func() { judge(t, s, name+": "+a.Title, archive, dir, edited, before()) })
				}
			}
		}
		if text := strings.Join(got, "\n"); text != want && os.Getenv("UPDATE") == "" {
			t.Errorf("%s:\ngot:\n%s\n\nwant:\n%s", name, text, want)
		}
		fmt.Fprintf(&updated, "\n=== %s\n%s-- fixes --\n%s\n", name, archive, strings.Join(got, "\n"))
	}
	if os.Getenv("UPDATE") != "" {
		if err := os.WriteFile(golden, []byte(updated.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	cache.Parallel(len(judges), func(i int) { judges[i]() })
}

// edited returns what the files hold after an action.
func edited(edits map[*cache.File][]ide.Edit) map[string]string {
	out := map[string]string{}
	for f, list := range edits {
		var b strings.Builder
		at := int32(0)
		for _, e := range list {
			b.WriteString(f.Text()[at:e.Span.P])
			b.WriteString(e.New)
			at = e.Span.E
		}
		out[f.Path] = b.String() + f.Text()[at:]
	}
	return out
}

// describe tells the title of an action and the lines it takes and puts.
func describe(dir string, s *cache.Snapshot, a ide.Action, after map[string]string) string {
	mark := "*"
	if a.Preferred {
		mark = "**"
	}
	out := mark + " " + a.Title
	for _, path := range slices.Sorted(maps.Keys(after)) {
		name, _ := filepath.Rel(dir, path)
		out += "\n" + filepath.ToSlash(name)
		old, now := strings.Split(s.File(path).Text(), "\n"), strings.Split(after[path], "\n")
		for len(old) > 0 || len(now) > 0 {
			if len(old) > 0 && len(now) > 0 && old[0] == now[0] {
				old, now = old[1:], now[1:]
				continue
			}
			// The nearest line that both have.
			i, j := len(old), len(now)
			for n := range len(old) + len(now) {
				for k := range n + 1 {
					if k < len(old) && n-k < len(now) && old[k] == now[n-k] && i == len(old) && j == len(now) {
						i, j = k, n-k
					}
				}
			}
			for _, l := range old[:i] {
				out += "\n-" + l
			}
			for _, l := range now[:j] {
				out += "\n+" + l
			}
			old, now = old[i:], now[j:]
		}
	}
	return out
}

var (
	complaint = regexp.MustCompile(`(?m)^(.+\.vs?h?):(\d+):\d+: (error: .*)`)
	quoted    = regexp.MustCompile("`[^`]+`")
)

// ask returns what V says about the program in dir.
func ask(t *testing.T, dir, archive string) string {
	if files := vtest.Split(archive); len(files) == 1 {
		dir = filepath.Join(dir, files[0].Name)
	}
	out, err := exec.Command(filepath.Join(os.Getenv("VROOT"), "v"), "-check", dir).CombinedOutput()
	if err != nil && !complaint.Match(out) {
		t.Errorf("V fails:\n%s", out)
	}
	return string(out)
}

// judge asks V about a program after some changes. dir is where it was before, and
// before what V said then.
func judge(t *testing.T, s *cache.Snapshot, what, archive, dir string, after map[string]string, before string) {
	left := map[string]bool{}
	s = s.WithEdits(after)
	copied := vtest.Write(t, archive)
	for _, f := range vtest.Split(archive) {
		path := filepath.Join(dir, filepath.FromSlash(f.Name))
		if src, ok := after[path]; ok {
			if err := os.WriteFile(filepath.Join(copied, filepath.FromSlash(f.Name)), []byte(src), 0o644); err != nil {
				t.Error(err)
				return
			}
		}
		if !cache.IsSource(path) {
			continue
		}
		for _, d := range ide.Diagnostics(s, path) {
			line, _ := s.File(path).Lines().Position(d.Span.Pos())
			left[fmt.Sprint(filepath.Base(path), ":", line+1)] = true
			if d.Code == "undefined" { // V repeats it wherever the name is
				left[quoted.FindString(d.Msg)] = true
			}
		}
	}
	for _, m := range complaint.FindAllStringSubmatch(ask(t, copied, archive), -1) {
		if !left[filepath.Base(m[1])+":"+m[2]] && !left[quoted.FindString(m[3])] && !strings.Contains(before, m[3]) {
			t.Errorf("%s\nV says: %s", what, m[0])
		}
	}
}
