package cache

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

func TestModulesNamed(t *testing.T) {
	dir := vtest.Write(t, `
-- v.mod --
Module {}
-- main.v --
module main
-- json/json.v --
module json
-- a/json/json.v --
module json
-- b/json2/json.v --
module json2
-- b/js/js.v --
module js
-- zebra/zebra.v --
module zebra
`)
	s := New(vtest.Config())
	all := s.Modules(dir)
	if !slices.ContainsFunc(all, func(m project.Module) bool { return m.Dir == filepath.Join(dir, "a", "json") }) {
		t.Fatalf("modules: %v", all)
	}
	for _, prefix := range []string{"", "j", "js", "json", "json2", "json3", "o", "zebra", "zz", "J"} {
		var want []project.Module
		for _, m := range all {
			if strings.HasPrefix(m.Path[strings.LastIndexByte(m.Path, '.')+1:], prefix) {
				want = append(want, m)
			}
		}
		slices.SortStableFunc(want, func(a, b project.Module) int { return strings.Compare(a.Name(), b.Name()) })
		if got := s.ModulesNamed(dir, prefix); !slices.Equal(got, want) {
			t.Errorf("%q: got %v, want %v", prefix, got, want)
		}
	}
}

// TestModulesOfChanged writes a file as another program does, which makes it empty first.
func TestModulesOfChanged(t *testing.T) {
	dir := vtest.Write(t, "-- v.mod --\nModule {}\n-- main.v --\nmodule main\n-- shapes/shapes.v --\nmodule shapes\n")
	path := filepath.Join(dir, "shapes", "shapes.v")
	s := New(vtest.Config())
	for _, src := range []string{"", "module shapes\n", "module main\n", "module shapes\n\nfn f() {}\n"} {
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		s = s.WithDiskChanges([]string{path})
		s.File(path)
		there := slices.ContainsFunc(s.Modules(dir), func(m project.Module) bool { return m.Path == "shapes" })
		if want := strings.Contains(src, "module shapes"); there != want {
			t.Errorf("with %q the module is there: %v", src, there)
		}
	}
}

// TestModulesOfOlder asks for the modules of an older Snapshot when there is a newer one.
func TestModulesOfOlder(t *testing.T) {
	dir := vtest.Write(t, "-- v.mod --\nModule {}\n-- main.v --\nmodule main\n-- shapes/shapes.v --\nmodule main\n")
	path := filepath.Join(dir, "shapes", "shapes.v")
	old := New(vtest.Config())
	old.File(path)
	old.Index([]string{dir}, func() bool { return true })
	if err := os.WriteFile(path, []byte("module shapes\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	s := old.WithDiskChanges([]string{path})
	for _, of := range []*Snapshot{old, s} {
		if there := slices.ContainsFunc(of.Modules(dir), func(m project.Module) bool { return m.Path == "shapes" }); there != (of == s) {
			t.Errorf("the module is there: %v", there)
		}
	}
}

// TestModulesOfBefore lists the modules in a snapshot when a file has already changed, as what
// goes on in the background does.
func TestModulesOfBefore(t *testing.T) {
	dir := vtest.Write(t, "-- v.mod --\nModule {}\n-- main.v --\nmodule main\n-- shapes/shapes.v --\nmodule main\n")
	path := filepath.Join(dir, "shapes", "shapes.v")
	before := New(vtest.Config())
	before.File(path)
	if err := os.WriteFile(path, []byte("module shapes\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	s := before.WithDiskChanges([]string{path})
	before.Modules(dir)
	if !slices.ContainsFunc(s.Modules(dir), func(m project.Module) bool { return m.Path == "shapes" }) {
		t.Error("the module that the file has now is not there")
	}
}
