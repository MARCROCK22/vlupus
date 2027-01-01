package cache_test

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestUnused edits the files that use what another one declares.
func TestUnused(t *testing.T) {
	dir := vtest.Write(t, `-- a.v --
module main

const limit = 1

// helper is not used because of this.
fn helper() {
}

fn own() {
}

fn main() {
	own()
	other()
}
-- b.v --
module main

fn other() {
	helper()
	println(limit)
	println(1)
}
-- c_windows.c.v --
module main

fn only_windows() {
}
-- c_nix.c.v --
module main

fn only_nix() {
}
-- d_test.v --
module main

fn test_d() {
	only_nix()
	only_windows()
}
-- page/page.v --
module page

fn title() string {
	return 'a'
}

pub fn show() string {
	return $tmpl('page.html')
}
-- page/page.html --
@{title()}
`)
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	s := cache.New(vtest.Config())
	for _, name := range []string{"a.v", "b.v"} {
		s = s.WithOpen(at(name), s.File(at(name)).Text(), 1)
	}
	unused := func(s *cache.Snapshot, name string) (out []string) {
		text := s.File(at(name)).Text()
		for _, d := range s.Problems(at(name)) {
			if strings.HasPrefix(d.Code, "unused") {
				out = append(out, d.Code+" "+text[d.Span.P:d.Span.E])
			}
		}
		return out
	}
	check := func(what string, s *cache.Snapshot, name string, want ...string) {
		t.Helper()
		if got := unused(s, name); !slices.Equal(got, want) {
			t.Errorf("%s: got %q in %s, want %q", what, got, name, want)
		}
		if got := unused(s.Exact(), name); !slices.Equal(got, want) {
			t.Errorf("%s: got %q in %s when all is read again, want %q", what, got, name, want)
		}
	}
	edit := func(s *cache.Snapshot, name, from, to string) *cache.Snapshot {
		t.Helper()
		f := s.File(at(name))
		i := strings.Index(f.Text(), from)
		out := s.WithEdited(f.Edited(i, i+len(from), to), 2)
		if out.Exact() == out {
			t.Fatalf("all of %s was read again", name)
		}
		return out
	}
	for _, name := range []string{"a.v", "b.v", "c_nix.c.v", "c_windows.c.v", "page/page.v"} {
		check("at first", s, name)
	}

	// What is used in another file.
	alike := edit(s, "b.v", "println(1)", "println(2)")
	if check("another number", alike, "a.v"); !alike.Alike(s, at("a.v")) {
		t.Error("nothing of a.v changes, but it is not alike")
	}
	less := edit(alike, "b.v", "helper()", "")
	if check("without the call", less, "a.v", "unused-function helper"); less.Alike(alike, at("a.v")) {
		t.Error("helper is not used any more, but a.v is alike")
	}
	less = edit(less, "b.v", "limit", "2")
	check("without the constant", less, "a.v", "unused-constant limit", "unused-function helper")
	more := edit(less, "b.v", "println(2)", "helper()")
	if check("the call again", more, "a.v", "unused-constant limit"); more.Alike(less, at("a.v")) {
		t.Error("helper is used again, but a.v is alike")
	}

	// And in the same one, where a comment is not a use.
	gone := edit(less, "a.v", "own()\n\tother", "println(3)\n\tother")
	check("without the own one", gone, "a.v", "unused-constant limit", "unused-function helper", "unused-function own")
	check("in a comment", edit(gone, "a.v", "println(3)", "// own()"), "a.v", "unused-constant limit", "unused-function helper", "unused-function own")
	check("back", edit(gone, "a.v", "println(3)", "own()"), "a.v", "unused-constant limit", "unused-function helper")
}

// TestUntested edits a function of a file for tests that has none.
func TestUntested(t *testing.T) {
	dir := vtest.Write(t, "-- a_test.v --\nmodule main\n\nfn helper() {\n\tprintln(1)\n}\n")
	path := filepath.Join(dir, "a_test.v")
	s := cache.New(vtest.Config())
	text := s.File(path).Text()
	s = s.WithOpen(path, text, 1)
	s.Problems(path)
	i := strings.Index(text, "1)")
	edited := s.WithEdited(s.File(path).Edited(i, i+1, "22"), 2)
	if edited.Exact() == edited {
		t.Fatal("all of the file was read again")
	}
	for _, s := range []*cache.Snapshot{s, edited, edited.Exact()} {
		if got := s.Problems(path); len(got) != 1 || got[0].Code != "test" {
			t.Errorf("got %v, want the error about a file with nothing to test", got)
		}
	}
}
