package ide_test

import (
	"cmp"
	"context"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync/atomic"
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
		d := cache.Found{Path: f.Path, Module: f.Unit().Module, Name: sym.Name}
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
			last := d.Name[strings.LastIndexByte(d.Name, '.')+1:]
			if last == query || d.Name == query {
				score = -2
			} else if strings.EqualFold(last, query) || strings.EqualFold(d.Name, query) {
				score = -1
			} else if score, ok = ide.Match(query, last); !ok {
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
	for i, d := range list {
		if i < 200 || d.score < 0 {
			out = append(out, d.Found)
		}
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
	if strings.Contains(f.Text(), "$embed_file(") {
		imports = append(imports, "v.embed_file")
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
	builtin := filepath.Join(s.Config.VRoot, "vlib", "builtin")
	return o.Pkg == nil || (o.Pkg.Dir == builtin || o.Pkg.Dir == filepath.Join(builtin, "js")) && !project.IsTest(filepath.Base(o.Pkg.Key))
}

// plainHome returns the folder of the module that has o, "" if nothing can import it.
func plainHome(s *cache.Snapshot, o *sema.Object) string {
	if !cache.IsSource(o.Pkg.Key) {
		return o.Pkg.Dir
	}
	if o.Unit.Module == "main" && (o.Unit.Program || filepath.Ext(o.Pkg.Key) != ".v") || project.IsTest(filepath.Base(o.Pkg.Key)) {
		return ""
	}
	home, _ := s.Spread(filepath.Dir(o.Pkg.Key))
	return home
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
		private := !o.Pub && o.Lang == "" && !everywhere(s, o) && (o.Kind == sema.FnObj || o.Kind == sema.ConstObj || o.Kind == sema.GlobalObj)
		if !private || project.IsTest(filepath.Base(f)) {
			files = append(files, f)
		}
	}
	files = append(files, path)
	slices.Sort(files)
	files = plainMentions(s, slices.Compact(files), words...)
	if everywhere(s, o) {
		return files
	}
	home := plainHome(s, o)
	if home == "" {
		return slices.DeleteFunc(files, func(f string) bool { return f != o.Pkg.Key })
	}
	users := plainGraph(s, files).back().from(home)
	return slices.DeleteFunc(files, func(f string) bool { return !users[f] })
}

func plainRelated(s *cache.Snapshot, roots []string, o *sema.Object) []string {
	files := s.Sources(roots)
	if everywhere(s, o) {
		return files
	}
	builtin := filepath.Join(s.Config.VRoot, "vlib", "builtin") // every program has it
	g := plainGraph(s, slices.Concat(files, []string{builtin}))
	users := []string{builtin}
	home := plainHome(s, o)
	if home == "" {
		users = append(users, o.Pkg.Key)
		g = plainGraph(s, users)
	} else if g.from(builtin)[home] {
		return files
	} else {
		for n := range g.back().from(home) {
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
	return o.Kind == sema.VarObj || o.Kind == sema.ParamObj || o.Kind == sema.TypeParamObj || o.Kind == sema.ModuleObj || o.Kind == sema.LabelObj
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

// TestSameName asks for a name that more declarations have than are shown of the others.
func TestSameName(t *testing.T) {
	src := "module main\n\nfn getter() {}\n\nfn get() {}\n\nfn Get.x() {}\n\nconst C.GET int\n"
	for i := range 250 {
		src += fmt.Sprintf("\nfn (x LongName%d) get() {}\n", i)
	}
	dir := vtest.Write(t, "\n-- v.mod --\nModule {}\n-- main.v --\n"+src)
	s := cache.New(vtest.Config())
	for query, first := range map[string]string{"get": "get", "GET": "C.GET", "Get": "get", "c.get": "C.GET", "LongName7.get": "LongName7.get"} {
		found := ide.WorkspaceSymbols(context.Background(), s, []string{dir}, query)
		n := 0
		for _, f := range found {
			if strings.HasSuffix(f.Name, ".get") {
				n++
			}
		}
		if len(found) == 0 || found[0].Name != first || strings.EqualFold(query, "get") && (n != 250 || len(found) != 252) {
			t.Errorf("%q: %d found, %d methods, first %v", query, len(found), n, found[:min(len(found), 1)])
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

fn all(list ...int) {}
-- lib/lib.v --
module lib

pub fn one_two(o Opts) Opts {
	return Opts{ ...o }
}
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
			{"pub", "lib/lib.v"}, {"module", "lib/lib.v main.v"}, {cache.Spread, "lib/lib.v"}, {"ünï", "main.v"}, {"", ""},
		} {
			var want []string
			for name := range strings.FieldsSeq(tt.want) {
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

// TestBuiltinGone looks for problems when V has lost its builtin module, or most of it.
func TestBuiltinGone(t *testing.T) {
	const main = "\n-- main.v --\nfn main() {\n\tprintln([]string{}.len)\n}\n"
	for _, archive := range []string{main, main + "-- vlib/builtin/bare.v --\nmodule builtin\n\nfn start() {}\n"} {
		root := vtest.Write(t, archive)
		cfg := vtest.Config()
		cfg.VRoot = root
		if list := ide.Diagnostics(cache.New(cfg), filepath.Join(root, "main.v")); len(list) > 0 {
			t.Errorf("%v, want nothing", list)
		}
	}
}

// TestUsesOfWhatIsNotPub asks from each place for the uses of what other modules see
// although it is not pub: the names of C, and those of builtin.
func TestUsesOfWhatIsNotPub(t *testing.T) {
	root := vtest.Write(t, `
-- vlib/builtin/builtin.v --
module builtin

fn walk() {}
-- vlib/builtin/bare/bare.v --
module builtin

fn start() {
	walk()
}
-- vlib/gfx/gfx.v --
module gfx

fn C.query(n int) int

pub fn ask() int {
	return C.query(1)
}
-- one/one.v --
module main

import gfx

fn main() {
	C.query(gfx.ask())
}
-- two/two.v --
module main

import gfx

fn main() {
	C.query(gfx.ask())
}
`)
	cfg := vtest.Config()
	cfg.VRoot = root
	s := cache.New(cfg)
	for word, want := range map[string][]string{
		"walk(":  {"vlib/builtin/bare/bare.v", "vlib/builtin/builtin.v"},
		"query(": {"one/one.v", "two/two.v", "vlib/gfx/gfx.v", "vlib/gfx/gfx.v"},
	} {
		for _, from := range want {
			path := filepath.Join(root, filepath.FromSlash(from))
			var got []string
			for _, r := range ide.References(context.Background(), s, []string{root}, path, strings.Index(s.File(path).Text(), word)) {
				rel, _ := filepath.Rel(root, r.File.Path)
				got = append(got, filepath.ToSlash(rel))
			}
			slices.Sort(got)
			if !slices.Equal(got, want) {
				t.Errorf("%s) from %s is in %v, want %v", word, from, got, want)
			}
		}
	}
}

// TestUses asks for the uses of one name in files that nobody has looked at. It must be the
// same as when everything in them is known.
func TestUses(t *testing.T) {
	dir := vtest.Write(t, `
-- main.v --
module main

const total = add(1, 2)

fn add(a int, b int) int {
	return a + b
}

fn broken() {
	x := add(1,
	total )) }
	y := add(
}

fn (s Shop) add(n int) Shop {
	add(n, total)
	return s.add(n).add(add(1, n))
}

struct Shop {
	add int = add(3, 4)
	f   fn (int) int = fn (n int) int {
		return add(n, total)
	}
}

fn main() { println(add(total, 1)) } fn last() { add(1, 'a') }
-- script.vsh --
add := 1
fn other() int { return 2 }
total := add + other()
println(add + total)
-- lib/a_test.v --
// vtest build: windows
module lib

fn add() {}

fn test_add() {
	add()
}
`)
	files, words := []string{}, []string{"add", "total", "other", "Shop", "n", "x", "nothing"}
	for _, name := range []string{"main.v", "script.vsh", "lib/a_test.v"} {
		files = append(files, filepath.Join(dir, filepath.FromSlash(name)))
	}
	compareUses(t, vtest.Config(), files, func(*cache.File) []string { return words })
}

// TestUsesOfV is TestUses with code of V.
func TestUsesOfV(t *testing.T) {
	root := os.Getenv("VROOT")
	if root == "" {
		t.Skip("VROOT is not set")
	}
	root = project.Clean(root)
	cfg := project.Detect(root)
	var files []string
	for i, path := range cache.New(cfg).Sources([]string{filepath.Join(root, "vlib"), filepath.Join(root, "cmd")}) {
		if i%25 == 0 {
			files = append(files, path)
		}
	}
	compareUses(t, cfg, files, func(f *cache.File) (words []string) {
		list := declarations(f)
		for i := 0; i < len(list); i += len(list)/3 + 1 {
			words = append(words, list[i].Name[strings.LastIndexByte(list[i].Name, '.')+1:])
		}
		return append(words, "s", "len")
	})
}

func compareUses(t *testing.T, cfg project.Config, files []string, words func(*cache.File) []string) {
	uses := func(s *cache.Snapshot, path, name string) string {
		var b strings.Builder
		s.Uses(path, name, func(n *cache.Names) {
			for _, u := range n.Uses {
				if o := u.Obj; o != nil && o.Name == name {
					fmt.Fprintf(&b, "%d..%d %v %d %v", u.Span.P+n.By, u.Span.E+n.By, u.Def, o.Kind, o.Span)
					if o.Unit != nil {
						fmt.Fprintf(&b, " of %s", o.Unit.Path)
					}
					b.WriteString("\n")
				}
			}
		})
		return b.String()
	}
	known, asked := cache.New(cfg), cache.New(cfg)
	var some atomic.Int64
	cache.Parallel(len(files), func(i int) {
		if in := known.Check(files[i]); in != nil {
			in.Diags()
		}
		for _, name := range words(known.File(files[i])) {
			got, want := uses(asked, files[i], name), uses(known, files[i], name)
			if got != want {
				t.Errorf("uses of %s in %s:\n%s\nwant\n%s", name, files[i], got, want)
			}
			some.Add(int64(strings.Count(want, "\n")))
		}
	})
	if t.Logf("%d uses", some.Load()); some.Load() == 0 {
		t.Error("there are no uses")
	}
}
