package ide_test

import (
	"cmp"
	"context"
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
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// The functions here answer about a whole project without an index, by reading and
// parsing every file.

func plainMentions(s *cache.Snapshot, files []string, names ...string) (out []string) {
	for _, path := range files {
		f := s.File(path)
		if f != nil && slices.ContainsFunc(names, func(name string) bool { return cache.Mentions(f.Text(), name) }) {
			out = append(out, path)
		}
	}
	return out
}

// declarations lists what WorkspaceSymbols searches in a file.
func declarations(f *cache.File) (out []cache.Found) {
	for _, sym := range ide.Symbols(f) {
		d := cache.Found{Path: f.Path, Module: f.Unit().Module, Decl: cache.Decl{Name: sym.Name}}
		d.Line, d.Col = f.Lines().Position(sym.NameSpan.Pos())
		d.EndLine, d.EndCol = f.Lines().Position(sym.NameSpan.End())
		for d.Kind = 0; ide.KindOf(d) != sym.Kind; d.Kind++ {
		}
		out = append(out, d)
	}
	return out
}

func plainSymbols(all []cache.Found, query string) []cache.Found {
	type scored struct {
		cache.Found
		score int
	}
	var list []scored
	for _, d := range all {
		score, ok := 0, true
		if query != "" {
			if score, ok = ide.Match(query, d.Name[strings.LastIndexByte(d.Name, '.')+1:]); !ok {
				score, ok = ide.Match(query, d.Name)
			}
		}
		if ok {
			list = append(list, scored{d, score})
		}
	}
	slices.SortStableFunc(list, func(a, b scored) int {
		return cmp.Or(a.score-b.score, len(a.Name)-len(b.Name), strings.Compare(a.Name, b.Name))
	})
	out := []cache.Found{}
	for _, d := range list[:min(len(list), 200)] {
		out = append(out, d.Found)
	}
	return out
}

// graph has what each file and module leads to.
type graph map[string][]string

func plainGraph(s *cache.Snapshot, files []string) graph {
	g := graph{}
	for todo := slices.Clone(files); len(todo) > 0; {
		n := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if _, known := g[n]; !known {
			g[n] = plainEdges(s, n)
			todo = append(todo, g[n]...)
		}
	}
	return g
}

func plainEdges(s *cache.Snapshot, n string) (out []string) {
	if !cache.IsSource(n) {
		_, dirs := s.Spread(n)
		for _, dir := range dirs {
			for _, name := range s.List(dir) {
				if filepath.Ext(name) == ".v" && !project.IsTest(name) {
					out = append(out, filepath.Join(dir, name))
				}
			}
		}
		return out
	}
	f := s.File(n)
	if f == nil {
		return nil
	}
	var imports []string
	for _, im := range f.Unit().Imports {
		imports = append(imports, im.Path)
	}
	if filepath.Ext(n) == ".vsh" {
		imports = append(imports, "os")
	} else {
		home, _ := s.Spread(filepath.Dir(n))
		out = append(out, home)
	}
	for _, im := range imports {
		if dir := s.Import(n, im); dir != "" {
			out = append(out, dir)
		}
	}
	return out
}

func (g graph) from(start ...string) map[string]bool {
	seen := map[string]bool{}
	for len(start) > 0 {
		n := start[len(start)-1]
		start = start[:len(start)-1]
		if !seen[n] {
			seen[n] = true
			start = append(start, g[n]...)
		}
	}
	return seen
}

func (g graph) back() graph {
	back := graph{}
	for from, list := range g {
		for _, to := range list {
			back[to] = append(back[to], from)
		}
	}
	return back
}

func everywhere(s *cache.Snapshot, o *sema.Object) bool {
	b := s.World(s.Config.Target).Builtin
	return o.Pkg == nil || b != nil && o.Pkg.Dir == b.Dir
}

func plainCandidates(s *cache.Snapshot, roots []string, path string, o *sema.Object, words ...string) []string {
	var files []string
	if o.Unit != nil {
		_, dirs := s.Spread(filepath.Dir(o.Unit.Path))
		for _, dir := range dirs {
			for _, n := range s.List(dir) {
				if ext := filepath.Ext(n); ext == ".v" || ext == ".vsh" {
					files = append(files, filepath.Join(dir, n))
				}
			}
		}
	}
	for _, f := range s.Sources(roots) {
		if o.Pub || o.Kind == sema.FieldObj || o.Kind == sema.EnumValueObj || o.Kind == sema.VariantObj || o.Owner != nil || project.IsTest(filepath.Base(f)) {
			files = append(files, f)
		}
	}
	files = append(files, path)
	slices.Sort(files)
	files = plainMentions(s, slices.Compact(files), words...)
	if everywhere(s, o) {
		return files
	}
	if cache.IsSource(o.Pkg.Key) {
		return slices.DeleteFunc(files, func(f string) bool { return f != o.Pkg.Key })
	}
	users := plainGraph(s, files).back().from(o.Pkg.Dir)
	return slices.DeleteFunc(files, func(f string) bool { return !users[f] })
}

func plainRelated(s *cache.Snapshot, roots []string, o *sema.Object) []string {
	files := s.Sources(roots)
	if everywhere(s, o) {
		return files
	}
	g := plainGraph(s, files)
	var users []string
	if cache.IsSource(o.Pkg.Key) {
		users = []string{o.Pkg.Key}
		g = plainGraph(s, users)
	} else {
		for n := range g.back().from(o.Pkg.Dir) {
			users = append(users, n)
		}
	}
	in := g.from(users...)
	files = slices.DeleteFunc(files, func(f string) bool { return !in[f] })
	if o.Unit != nil && !slices.Contains(files, o.Unit.Path) {
		files = append(files, o.Unit.Path)
	}
	return files
}

// objectAt returns what is named by the first use of a word in a file.
func objectAt(s *cache.Snapshot, path, word string) *sema.Object {
	f := s.File(path)
	if f == nil {
		return nil
	}
	i, in := strings.Index(f.Text(), word), s.Check(path)
	if i < 0 || in == nil {
		return nil
	}
	if u := in.UseAt(i); u != nil && u.Obj != nil && !u.Obj.Magic {
		return u.Obj
	}
	return nil
}

func isLocal(o *sema.Object) bool {
	return o.Kind == sema.VarObj || o.Kind == sema.ParamObj || o.Kind == sema.TypeParamObj || o.Kind == sema.ModuleObj
}

// compareIndex asks a snapshot about a project, and gets the same from another that has
// not read anything yet, without an index.
func compareIndex(t *testing.T, s, fresh *cache.Snapshot, roots, paths, words []string) {
	t.Helper()
	ctx := context.Background()
	files := fresh.Sources(roots)
	if got := s.Sources(roots); !slices.Equal(got, files) {
		t.Fatalf("sources of %q:\n got %q\nwant %q", roots, got, files)
	}
	var all []cache.Found
	for _, path := range files {
		all = append(all, declarations(fresh.File(path))...)
	}
	for _, query := range []string{"", "t", "one", "Thing", "th", "de", "pr"} {
		got, want := ide.WorkspaceSymbols(ctx, s, roots, query), plainSymbols(all, query)
		if fmt.Sprint(got) != fmt.Sprint(want) {
			t.Fatalf("symbols %q of %q:\n got %v\nwant %v", query, roots, got, want)
		}
	}
	for _, path := range paths {
		for _, word := range words {
			o, same := objectAt(s, path, word), objectAt(fresh, path, word)
			if o == nil || same == nil || isLocal(o) {
				continue
			}
			if got, want := ide.Candidates(ctx, s, roots, path, o, o.Name, "assert"), plainCandidates(fresh, roots, path, same, same.Name, "assert"); !slices.Equal(got, want) {
				t.Fatalf("candidates for %s in %s, of %q:\n got %q\nwant %q", o.Name, path, roots, got, want)
			}
			if got, want := ide.Related(s, roots, o), plainRelated(fresh, roots, same); !slices.Equal(got, want) {
				t.Fatalf("related to %s in %s, of %q:\n got %q\nwant %q", o.Name, path, roots, got, want)
			}
		}
	}
}

// TestNaming looks for words, and for what is not one.
func TestNaming(t *testing.T) {
	dir := vtest.Write(t, `
-- v.mod --
Module {}
-- main.v --
module main

import lib

struct Foo {}

fn (a Foo) + (b Foo) Foo { // only plus
	return a
}

// ünï.word1 2word @type
fn main() {}
-- lib/lib.v --
module lib

pub fn one_two() {}
-- node_modules/a.v --
module a

fn word1() {}
`)
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	s := cache.New(vtest.Config())
	ctx := context.Background()
	for range 2 {
		for _, tt := range []struct{ name, want string }{
			{"word1", "main.v"}, {"word", ""}, {"2word", "main.v"}, {"type", "main.v"}, {"plus", "main.v"}, {"+", "main.v"}, {"one_two", "lib/lib.v"}, {"one", ""},
			{"pub", "lib/lib.v"}, {"module", "lib/lib.v main.v"}, {"ünï", "main.v"}, {"", ""},
		} {
			var want []string
			for _, name := range strings.Fields(tt.want) {
				want = append(want, at(name))
			}
			if got := s.Naming(ctx, []string{dir}, nil, tt.name); !slices.Equal(got, want) {
				t.Errorf("%q is in %q, want %q", tt.name, got, want)
			}
		}
		if got, want := s.Naming(ctx, []string{at("lib")}, []string{at("main.v"), at("lib/lib.v"), at("none.v")}, "module"), []string{at("lib/lib.v"), at("main.v")}; !slices.Equal(got, want) {
			t.Errorf("with other files: %q, want %q", got, want)
		}
		s.Index([]string{dir}, func() bool { return true })
	}
}

// TestSymbolsOfV compares the index of all the code of V with what the parser finds.
func TestSymbolsOfV(t *testing.T) {
	root := os.Getenv("VROOT")
	if root == "" {
		t.Skip("VROOT is not set")
	}
	root = project.Clean(root)
	roots := []string{root}
	s := cache.New(project.Detect(root))
	files := s.Sources(roots)
	found := make([][]cache.Found, len(files))
	cache.Parallel(len(files), func(i int) {
		src, err := os.ReadFile(files[i])
		if err != nil {
			t.Error(err)
			return
		}
		found[i] = declarations(cache.NewFile(files[i], string(src)))
	})
	all := slices.Concat(found...)
	ctx := context.Background()
	got := s.Find(ctx, roots, 0, 1<<30, func(string) (int, bool) { return 0, true })
	slices.SortStableFunc(got, func(a, b cache.Found) int { return strings.Compare(a.Path, b.Path) })
	want := slices.Clone(all)
	inFile := func(a, b cache.Found) int {
		return cmp.Or(strings.Compare(a.Path, b.Path), cmp.Compare(a.Line, b.Line), cmp.Compare(a.Col, b.Col), strings.Compare(a.Name, b.Name))
	}
	slices.SortFunc(got, inFile)
	slices.SortFunc(want, inFile)
	if len(got) != len(want) {
		t.Errorf("%d declarations, want %d", len(got), len(want))
	}
	for i := range min(len(got), len(want)) {
		if got[i] != want[i] {
			t.Fatalf("got %v, want %v", got[i], want[i])
		}
	}
	for _, query := range []string{"", "a", "x", "new", "parse_expr", "Parser", "parser.expr", "Table.find", "[]", "str", "zzzz", "C.", "é", "_", "to_", "TOKEN", "+", "."} {
		got, want := ide.WorkspaceSymbols(ctx, s, roots, query), plainSymbols(all, query)
		if fmt.Sprint(got) != fmt.Sprint(want) {
			t.Errorf("symbols %q:\n got %.1000s\nwant %.1000s", query, fmt.Sprint(got), fmt.Sprint(want))
		}
	}
	t.Logf("%d files, %d declarations", len(files), len(all))
}

// TestGraphOfV compares the files that may use some of the declarations of V with those
// that searching all the texts gives.
func TestGraphOfV(t *testing.T) {
	root := os.Getenv("VROOT")
	if root == "" {
		t.Skip("VROOT is not set")
	}
	root = project.Clean(root)
	roots := []string{root}
	at := func(name string) string { return filepath.Join(root, filepath.FromSlash(name)) }
	fresh, cold, warm := cache.New(project.Detect(root)), cache.New(project.Detect(root)), cache.New(project.Detect(root))
	warm.Index(roots, func() bool { return true })
	ctx := context.Background()
	for _, tt := range []struct{ path, word string }{
		{"vlib/v/parser/parser.v", "parse_file("}, {"vlib/v/parser/parser.v", "Parser {"}, {"vlib/v/parser/parser.v", "tok "}, {"vlib/v/parser/expr.v", "check_expr("},
		{"vlib/os/os.v", "read_file("}, {"vlib/strings/builder_v.v", "write_string("}, {"vlib/builtin/string.v", "contains("},
		{"vlib/net/http/request.v", "Request {"}, {"vlib/json2/decode.v", "decode"}, {"cmd/v/v.v", "main("}, {"vlib/time/time.v", "Time {"},
	} {
		path := at(tt.path)
		o := objectAt(fresh, path, tt.word)
		if o == nil {
			t.Logf("nothing at %s in %s", tt.word, tt.path)
			continue
		}
		candidates, related := plainCandidates(fresh, roots, path, o, o.Name), plainRelated(fresh, roots, o)
		for what, s := range map[string]*cache.Snapshot{"cold": cold, "warm": warm} {
			x := objectAt(s, path, tt.word)
			if got := ide.Candidates(ctx, s, roots, path, x, x.Name); !slices.Equal(got, candidates) {
				t.Errorf("%s candidates for %s: %d, want %d", what, tt.word, len(got), len(candidates))
			}
			if got := ide.Related(s, roots, x); !slices.Equal(got, related) {
				t.Errorf("%s files related to %s: %d, want %d", what, tt.word, len(got), len(related))
			}
		}
		t.Logf("%s: %d candidates, %d related", tt.word, len(candidates), len(related))
	}
}
