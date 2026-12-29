package cache_test

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

const project = `
-- v.mod --
Module {}
-- main.v --
module main

import lib

fn main() {
	println(lib.one())
}
-- other.v --
module main

fn helper() {}
-- lib/lib.v --
module lib

pub fn one() string {
	return 'x'
}
`

func messages(s *cache.Snapshot, path string) (out []string) {
	for _, d := range s.Check(path).Diags() {
		out = append(out, d.Msg)
	}
	return out
}

func TestSnapshotsShare(t *testing.T) {
	dir := vtest.Write(t, project)
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	s := cache.New(vtest.Config())
	if got := messages(s, at("main.v")); len(got) > 0 {
		t.Fatalf("reports %q", got)
	}
	w := s.World(s.Config.Target)
	lib, builtin, own := w.Package(at("lib")), w.Builtin, w.Package(dir)
	parsed := s.File(at("other.v")).Unit()

	n := s.WithOpen(at("main.v"), s.File(at("main.v")).Text()+"\nfn more() {\n\tlib.two()\n}\n", 2)
	w2 := n.World(n.Config.Target)
	if w2.Package(at("lib")) != lib || w2.Builtin != builtin {
		t.Error("an edit rebuilt packages it does not touch")
	}
	if w2.Package(dir) == own {
		t.Error("an edit kept the old package")
	}
	if n.File(at("other.v")).Unit() != parsed {
		t.Error("an edit parsed another file again")
	}
	if got := messages(n, at("main.v")); !slices.Equal(got, []string{"module `lib` has no `two`"}) {
		t.Errorf("after the edit: %q", got)
	}
	if got := messages(s, at("main.v")); len(got) > 0 {
		t.Errorf("the old snapshot changed: %q", got)
	}

	if n.WithDiskChanges([]string{at("main.v")}) != n {
		t.Error("saving an open file changed something")
	}

	// The same text again costs nothing.
	same := n.WithOpen(at("main.v"), n.File(at("main.v")).Text(), 3)
	if same.File(at("main.v")).Unit() != n.File(at("main.v")).Unit() || same.World(same.Config.Target).Package(dir) != w2.Package(dir) {
		t.Error("an edit without changes lost the analysis")
	}
}

// TestManyPackages edits a project with more packages than those that a snapshot has
// apart from the ones that it shares.
func TestManyPackages(t *testing.T) {
	src := project
	const folders = 100
	for i := range folders {
		src += fmt.Sprintf("-- m%d/m.v --\nmodule m%[1]d\n\npub fn one() int {\n\treturn 1\n}\n-- m%[1]d/m_test.v --\nmodule m%[1]d\n\nfn test_one() {\n\tassert one() == 1\n}\n", i)
	}
	dir := vtest.Write(t, src)
	at := func(i int, name string) string { return filepath.Join(dir, fmt.Sprint("m", i), name) }
	s := cache.New(vtest.Config())
	packages := func(s *cache.Snapshot, i int) [2]*sema.Package {
		_, lib, _ := s.PackageOf(at(i, "m.v"))
		_, test, _ := s.PackageOf(at(i, "m_test.v"))
		return [2]*sema.Package{lib, test}
	}
	was := make([][2]*sema.Package, folders)
	for i := range was {
		was[i] = packages(s, i)
	}
	for edited := range folders {
		n := s.WithEdits(map[string]string{at(edited, "m.v"): fmt.Sprintf("module m%d\n\npub fn two() int {\n\treturn 2\n}\n", edited)})
		if got := messages(n, at(edited, "m_test.v")); !slices.Equal(got, []string{"undefined name `one`"}) {
			t.Fatalf("after the edit of m%d: %q", edited, got)
		}
		for i := range was {
			now := packages(n, i)
			if i <= edited == (now[0] == was[i][0]) || i <= edited == (now[1] == was[i][1]) {
				t.Fatalf("after the edit of m%d, those of m%d are the old ones: %v and %v", edited, i, now[0] == was[i][0], now[1] == was[i][1])
			}
		}
		if got := messages(s, at(edited, "m_test.v")); len(got) > 0 {
			t.Fatalf("the snapshot before the edit of m%d changed: %q", edited, got)
		}
		s = n
	}
}

func TestFilesComeAndGo(t *testing.T) {
	dir := vtest.Write(t, project)
	main, added := filepath.Join(dir, "main.v"), filepath.Join(dir, "extra", "extra.v")
	s := cache.New(vtest.Config())
	src := "module main\n\nimport extra\n\nfn main() {\n\textra.run()\n}\n"
	missing := []string{"cannot find module `extra`"}
	s = s.WithOpen(main, src, 1)
	if got := messages(s, main); !slices.Equal(got, missing) {
		t.Fatalf("before: %q", got)
	}
	// A module that only exists in the editor counts.
	open := s.WithOpen(added, "module extra\n\npub fn run() {}\n", 1)
	if got := messages(open, main); len(got) > 0 {
		t.Errorf("with the unsaved module: %q", got)
	}
	if got := messages(open.WithClosed(added), main); !slices.Equal(got, missing) {
		t.Errorf("after closing it: %q", got)
	}

	os.MkdirAll(filepath.Dir(added), 0o755)
	os.WriteFile(added, []byte("module extra\n\npub fn run() {}\n"), 0o644)
	made := s.WithDiskChanges([]string{added})
	if got := messages(made, main); len(got) > 0 {
		t.Errorf("with the module on disk: %q", got)
	}
	if got := made.Stale([]string{dir}); len(got) > 0 {
		t.Errorf("stale files right after reading them: %q", got)
	}
	os.WriteFile(added, []byte("module extra\n\npub fn walk() {}\n"), 0o644)
	if got := made.Stale([]string{dir}); !slices.Equal(got, []string{added}) {
		t.Errorf("stale files: %q", got)
	}
	if got := messages(made.WithDiskChanges([]string{added}), main); !slices.Equal(got, []string{"module `extra` has no `run`"}) {
		t.Errorf("after the change: %q", got)
	}
	os.Remove(added)
	if got := messages(made.WithDiskChanges([]string{added}), main); !slices.Equal(got, missing) {
		t.Errorf("after deleting it: %q", got)
	}

	// The list of sources knows a file that was saved while it was open, and
	// one that was deleted.
	listed := func(s *cache.Snapshot) bool { return slices.Contains(s.Sources([]string{dir}), added) }
	if !listed(open) {
		t.Error("an unsaved file is not listed")
	}
	os.WriteFile(added, []byte("module extra\n"), 0o644)
	saved := open.WithDiskChanges([]string{added})
	if !listed(saved) || !listed(saved.WithClosed(added)) {
		t.Error("a file saved while it was open is not listed")
	}
	os.Remove(added)
	gone := saved.WithDiskChanges([]string{added})
	if !listed(gone) || listed(gone.WithClosed(added)) {
		t.Error("a file deleted while it was open is listed only until it is closed")
	}

	// Its folder is moved, and it is saved again where it was.
	folder := filepath.Dir(added)
	os.WriteFile(added, []byte("module extra\n"), 0o644)
	there := s.WithDiskChanges([]string{added}).WithOpen(added, "module extra\n", 1)
	if err := os.Rename(folder, folder+"_moved"); err != nil {
		t.Fatal(err)
	}
	away := there.WithDiskChanges([]string{folder, folder + "_moved"})
	if !listed(away) || listed(away.WithClosed(added)) {
		t.Error("an open file whose folder moved is listed only until it is closed")
	}
	os.MkdirAll(folder, 0o755)
	os.WriteFile(added, []byte("module extra\n"), 0o644)
	if !listed(away.WithDiskChanges([]string{added}).WithClosed(added)) {
		t.Error("a file saved again after its folder moved is not listed")
	}
}

// TestFolders renames a folder and installs a module, of which editors do not tell.
func TestFolders(t *testing.T) {
	dir := vtest.Write(t, project+`-- needs.v --
module main

import extra

fn needs() {
	println(extra.two())
}
`)
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	cfg := vtest.Config()
	cfg.VModules = []string{at("modules_dir")}
	s := cache.New(cfg)
	if got := messages(s, at("needs.v")); len(got) == 0 {
		t.Error("a missing module is not reported")
	}
	if got := s.Moved([]string{dir}); len(got) > 0 {
		t.Errorf("nothing changed, yet it reports %q", got)
	}
	if err := os.MkdirAll(at("modules_dir/extra"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(at("modules_dir/extra/extra.v"), []byte("module extra\n\npub fn two() string {\n\treturn 'x'\n}\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	s = s.WithDiskChanges(s.Moved([]string{dir}))
	if got := messages(s, at("needs.v")); len(got) > 0 {
		t.Errorf("after installing the module it reports %q", got)
	}

	if got := messages(s, at("main.v")); len(got) > 0 {
		t.Fatalf("reports %q", got)
	}
	if err := os.Rename(at("lib"), at("lib2")); err != nil {
		t.Fatal(err)
	}
	moved := s.Moved([]string{dir})
	if !slices.Equal(moved, []string{at("lib")}) {
		t.Errorf("moved: %q", moved)
	}
	s = s.WithDiskChanges([]string{at("lib"), at("lib2")})
	if got := messages(s, at("main.v")); len(got) == 0 {
		t.Error("a module whose folder is gone is not reported")
	}
	if s.File(at("lib/lib.v")) != nil {
		t.Error("a file of the old folder is still there")
	}
	if got := s.Sources([]string{dir}); !slices.Contains(got, at("lib2/lib.v")) || slices.Contains(got, at("lib/lib.v")) {
		t.Errorf("sources: %q", got)
	}
}

// TestAppears gives a folder the name that an import looks for. The editor only sees that the
// old one is gone.
func TestAppears(t *testing.T) {
	dir := vtest.Write(t, `
-- v.mod --
Module {}
-- main.v --
module main

import other

fn main() {
	println(other.two())
}
-- old/other.v --
module other

pub fn two() string {
	return 'x'
}
`)
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	s := cache.New(vtest.Config())
	s.File(at("old/other.v"))
	s.List(at("old"))
	if got := messages(s, at("main.v")); len(got) == 0 {
		t.Error("a missing module is not reported")
	}
	if err := os.Rename(at("old"), at("other")); err != nil {
		t.Fatal(err)
	}
	moved := s.Moved([]string{dir})
	if !slices.Equal(moved, []string{at("old")}) {
		t.Errorf("moved: %q", moved)
	}
	s = s.WithDiskChanges(moved)
	if got := messages(s, at("main.v")); len(got) > 0 {
		t.Errorf("with the folder in its place it reports %q", got)
	}
}

// TestComesAndGoes gives a folder another name twice, in a project with so many programs that the
// states share their packages. The second time the editor only sees that the old one is gone.
func TestComesAndGoes(t *testing.T) {
	var src strings.Builder
	src.WriteString("\n-- v.mod --\nModule {}\n-- here/here.v --\nmodule here\n")
	const programs = 100
	for i := range programs {
		fmt.Fprintf(&src, "-- a%d_test.v --\nfn test_a() {}\n", i)
	}
	dir := vtest.Write(t, src.String())
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	here, there := at("here"), at("there")
	s := cache.New(vtest.Config())
	for i, told := range [][]string{{here, there}, {there, here}, {here}} {
		from, to := here, there
		if i == 1 {
			from, to = there, here
		}
		for i := range programs {
			s.Check(at(fmt.Sprintf("a%d_test.v", i)))
		}
		s.Check(filepath.Join(from, "here.v"))
		if err := os.Rename(from, to); err != nil {
			t.Fatal(err)
		}
		s = s.WithDiskChanges(told)
		if got := s.List(to); !slices.Equal(got, []string{"here.v"}) {
			t.Errorf("%d: the folder has %q", i, got)
		}
	}
}

// TestStale changes files that were only read for the index, and does not tell.
// A module that is missing next to others of its author is not news each time a file is
// saved: all that is known would be found out again.
func TestMissing(t *testing.T) {
	elsewhere := "windows"
	if runtime.GOOS == elsewhere {
		elsewhere = "linux"
	}
	dir := vtest.Write(t, `-- modules_dir/someone/far/far_`+elsewhere+`.v --
module far
-- project/far.v --
module main

import someone.far
-- project/v.mod --
Module {
	name: 'project'
}
-- project/main.v --
module main

import someone.extra

fn main() {
	println(extra.two())
}
-- modules_dir/someone/other/other.v --
module other
`)
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	cfg, roots := vtest.Config(), []string{at("project")}
	cfg.VModules = []string{at("modules_dir")}
	for _, indexed := range []bool{false, true} {
		s := cache.New(cfg)
		if indexed {
			s.Index(roots, func() bool { return true })
		} else if got := messages(s, at("project/main.v")); len(got) == 0 {
			t.Error("a missing module is not reported")
		}
		if got := s.Moved(roots); len(got) > 0 {
			t.Errorf("nothing changed, yet it reports %q", got)
		}
		// It is being installed: the folder has nothing yet.
		if err := os.MkdirAll(at("modules_dir/someone/extra"), 0o755); err != nil {
			t.Fatal(err)
		}
		s = s.WithDiskChanges(s.Moved(roots))
		if !indexed && len(messages(s, at("project/main.v"))) == 0 {
			t.Error("a module without files is not reported")
		} else if indexed {
			s.Index(roots, func() bool { return true })
		}
		if err := os.WriteFile(at("modules_dir/someone/extra/extra.v"), []byte("module extra\n\npub fn two() string {\n\treturn 'x'\n}\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		moved := s.Moved(roots)
		if len(moved) == 0 {
			t.Error("an installed module is not noticed")
		}
		s = s.WithDiskChanges(moved)
		if got := messages(s, at("project/main.v")); len(got) > 0 {
			t.Errorf("after installing the module it reports %q", got)
		}
		if got := s.Moved(roots); len(got) > 0 {
			t.Errorf("it reports %q again", got)
		}
		if err := os.RemoveAll(at("modules_dir/someone/extra")); err != nil {
			t.Fatal(err)
		}
	}
}

// TestFlagsOfTests has a module that there only is with a flag, for the test that asks for it.
func TestFlagsOfTests(t *testing.T) {
	const asks = "// vtest vflags: -d big\n"
	dir := vtest.Write(t, `-- v.mod --
Module {
	name: 'project'
}
-- big/big_d_big.v --
module big

pub fn two() int {
	return 2
}
-- a_test.v --
`+asks+`import big

fn test_two() {
	assert big.two() == 2
}
-- b_test.v --
import big

fn test_two() {
	assert big.two() == 2
}
`)
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	roots := []string{dir}
	users := func(s *cache.Snapshot) []string {
		return s.Users(s.Naming(t.Context(), roots, nil, "two"), at("big"))
	}
	s := cache.New(vtest.Config())
	s.Index(roots, func() bool { return true })
	if got := users(s); !slices.Equal(got, []string{at("a_test.v"), at("big/big_d_big.v")}) {
		t.Errorf("the module is used in %q", got)
	}
	text, err := os.ReadFile(at("b_test.v"))
	if err != nil {
		t.Fatal(err)
	}
	n := s.WithOpen(at("b_test.v"), asks+string(text), 1)
	if got := users(n); !slices.Equal(got, []string{at("a_test.v"), at("b_test.v"), at("big/big_d_big.v")}) {
		t.Errorf("when the other test asks for the flag too, it is used in %q", got)
	}
}

func TestStale(t *testing.T) {
	dir := vtest.Write(t, project)
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	roots := []string{dir}
	s := cache.New(vtest.Config())
	s.Index(roots, func() bool { return true })
	if stale, moved := s.Stale(roots), s.Moved(roots); len(stale)+len(moved) > 0 {
		t.Fatalf("nothing changed, yet %q and %q", stale, moved)
	}
	naming := func(s *cache.Snapshot, name string) []string { return s.Naming(t.Context(), roots, nil, name) }
	if err := os.WriteFile(at("other.v"), []byte("module main\n\nfn hopper() {}\n"), 0o644); err != nil { // as long as before
		t.Fatal(err)
	}
	if got := s.Stale(roots); !slices.Equal(got, []string{at("other.v")}) {
		t.Errorf("stale: %q", got)
	}
	n := s.WithDiskChanges(s.Stale(roots))
	if len(naming(n, "helper")) > 0 || len(naming(n, "hopper")) != 1 || len(naming(s, "helper")) != 1 {
		t.Error("the index does not have the new text, or the old snapshot lost its own")
	}
	if got := n.Stale(roots); len(got) > 0 {
		t.Errorf("stale after reading it again: %q", got)
	}
	if err := os.RemoveAll(at("lib")); err != nil {
		t.Fatal(err)
	}
	if stale, moved := n.Stale(roots), n.Moved(roots); !slices.Equal(stale, []string{at("lib/lib.v")}) || !slices.Equal(moved, []string{at("lib")}) {
		t.Errorf("without a folder: %q and %q", stale, moved)
	}
	n = n.WithDiskChanges(n.Moved(roots))
	if got := naming(n, "module"); !slices.Equal(got, []string{at("main.v"), at("other.v")}) {
		t.Errorf("then these files are left: %q", got)
	}
}

// TestUnfinished opens a file while the package it belongs to is being built, with
// another text or with the one on the disk.
func TestUnfinished(t *testing.T) {
	dir := vtest.Write(t, project)
	main, other := filepath.Join(dir, "main.v"), filepath.Join(dir, "other.v")
	saved, err := os.ReadFile(main)
	if err != nil {
		t.Fatal(err)
	}
	for i := range 100 {
		s := cache.New(vtest.Config())
		go s.World(s.Config.Target).Package(dir)
		s = s.WithOpen(main, []string{"module main\n", string(saved)}[i%2], 1)
		go s.Warm(main)
		for _, path := range []string{main, other} {
			if _, p, _ := s.PackageOf(path); p.Key != dir {
				t.Fatalf("%s became a program of its own", path)
			}
		}
	}
}

// TestOpen opens a file as it is on the disk, before and after something read it.
func TestOpen(t *testing.T) {
	dir := vtest.Write(t, project)
	path := filepath.Join(dir, "main.v")
	s := cache.New(vtest.Config())
	src := s.File(path).Text()
	for version := range int32(3) {
		n := s.WithOpen(path, src, version)
		f := n.File(path)
		if !f.Open || f.Version != version || f.Text() != src {
			t.Errorf("version %d is %+v", version, f)
		}
		_, p, u := n.PackageOf(path)
		if version > 0 && p != s.World(s.Config.Target).Package(dir) {
			t.Error("the package was built again for the same text")
		}
		if u != f.Unit() || !slices.Contains(p.Units, u) {
			t.Error("the file has another tree than its package")
		}
		if got := messages(n, path); len(got) > 0 {
			t.Errorf("reports %q", got)
		}
		s = n
	}
}

func TestParallelPanics(t *testing.T) {
	defer func() {
		if r := recover(); r == nil {
			t.Error("the panic was lost")
		}
	}()
	cache.Parallel(100, func(i int) {
		if i == 50 {
			panic("oh")
		}
	})
}

// TestSpelledImport imports a module by two capitalizations, which Windows and
// macOS allow.
func TestSpelledImport(t *testing.T) {
	if runtime.GOOS != "windows" && runtime.GOOS != "darwin" {
		t.Skip("the names of files are exact here")
	}
	dir := vtest.Write(t, `
-- v.mod --
Module { name: 'app' }
-- shape/shape.v --
module shape
pub struct Shape {}
-- maker/maker.v --
module maker
import SHAPE as shape
pub fn make() shape.Shape { return shape.Shape{} }
-- main.v --
import maker
import shape
fn show(s shape.Shape) {}
fn main() { show(maker.make()) }
`)
	s := cache.New(vtest.Config())
	if in := s.Check(filepath.Join(dir, "main.v")); len(in.Diags()) > 0 {
		t.Errorf("got %v", in.Diags())
	}
}
