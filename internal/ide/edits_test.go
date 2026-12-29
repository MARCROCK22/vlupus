package ide_test

import (
	"context"
	"fmt"
	"io/fs"
	"math/rand/v2"
	"os"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

const shop = `
-- v.mod --
Module {
	name: 'shop'
}
-- main.v --
module main

import lib
import os as system

// Cart is what is bought.
struct Cart {
mut:
	items []lib.Item
	total int
}

type Thing = Cart | int

const limit = 10

fn (mut c Cart) add(it lib.Item) ?int {
	if c.items.len > limit {
		return none
	}
	c.items << it
	c.total += it.price
	return c.total
}

// describe tells what a thing is.
fn describe(t Thing) string {
	return match t {
		Cart { 'cart of ${t.items.len} with ${t.total}' }
		int { 'number ${t}' }
	}
}

fn helper[T](list []T, f fn (T) bool) []T {
	mut out := []T{}
	for x in list {
		if f(x) {
			out << x
		}
	}
	return out
}

fn main() {
	mut cart := Cart{}
	item := lib.new_item('pen', 3)
	left := cart.add(item) or { 0 }
	println(describe(cart) + left.str())
	cheap := helper(cart.items, fn [left] (it lib.Item) bool {
		return it.price < left
	})
	for i, x in cheap {
		println('${i}: ${x.name}')
	}
	println(system.args.len)
	unused := 3
}

fn after(a int, b string) string {
	x := a + 1
	return b.repeat(x)
}

fn limit() {}
-- more.v --
module main

import lib

fn total(c Cart) int {
	y := lib.new_item('a', 1)
	return after(c.total, y.name).len
}
-- lib/lib.v --
module lib

pub struct Item {
pub:
	name  string
	price int
}

pub fn new_item(name string, price int) Item {
	return Item{name, price}
}

fn hidden() int {
	return 1
}
`

// typing is what gets written in the middle of functions.
var typing = []string{
	"", "", " ", "\n", ".", "(", ")", "()", "{ }", "}", "[", "]", "'", "''", ",", " := ", " or { }", "mut ", "?", "!", "&", "x", "y := 1\n", "\tprintln(nothing)\n", "\tzz := 1 + 'a'\n",
	"\tprintln(1, ))\n", "\tif x {\n\t}\n", "return", "// text ", "\n\tmut list := [1, 2]\n\tlist << 3\n", "\tfor i in 0 .. 3 {\n\t\tprintln(i)\n\t}\n", "\tstruct Inner {\n\t\ta int\n\t}\n\tin := Inner{}\n\tprintln(in.a)\n",
	"\nfn other() {}\n", "é", "\tlib.new_item(\n", "it.", "\tf := fn (a int) int {\n\t\treturn a\n\t}\n", "limit", "system.", "$if linux {\n\t}\n", "`", "/*", "'${", "\"${a}\"",
}

// TestEdits edits the bodies of functions, one after another. All that is told about the
// file must be what a server says that has just opened it.
func TestEdits(t *testing.T) {
	round, _ := strconv.Atoi(os.Getenv("STRESS"))
	dir := vtest.Write(t, shop)
	for _, name := range []string{"main.v", "more.v", "lib/lib.v"} {
		for seed := range 30 {
			t.Run(fmt.Sprint(name, " ", seed), func(t *testing.T) {
				t.Parallel()
				edits(t, cache.New(vtest.Config()), filepath.Join(dir, name), uint64(seed+30*round), 40, 200)
			})
		}
	}
	root := os.Getenv("VROOT")
	if root == "" {
		return
	}
	var files []string
	for _, dir := range []string{"vlib/os", "vlib/json2", "vlib/net", "vlib/strings", "vlib/flag", "vlib/v/parser", "vlib/v/checker", "vlib/time", "vlib/v/tests"} {
		filepath.WalkDir(filepath.Join(root, dir), func(p string, d fs.DirEntry, err error) error {
			if err == nil && !d.IsDir() && strings.HasSuffix(p, ".v") {
				files = append(files, project.Clean(p))
			}
			return nil
		})
	}
	step := max(1, len(files)/150)
	base := cache.New(project.Detect(root))
	var wg sync.WaitGroup
	work := make(chan int)
	for range runtime.GOMAXPROCS(0) {
		wg.Go(func() {
			for i := range work {
				edits(t, base, files[i], uint64(i+round*len(files)), 12, 12)
			}
		})
	}
	for i := round % step; i < len(files); i += step {
		work <- i
	}
	close(work)
	wg.Wait()
	t.Logf("%d files", len(files)/step)
}

func edits(t *testing.T, base *cache.Snapshot, path string, seed uint64, count, places int) {
	r := rand.New(rand.NewPCG(seed, 3))
	src := base.File(path).Text()
	bodies := func(f *cache.File) (out []syntax.Span) {
		for _, d := range syntax.Parse(f.Text()).Decls {
			if d, ok := d.(*syntax.FnDecl); ok && d.Body != nil && d.Body.RBrace > 0 {
				out = append(out, syntax.Span{P: d.Body.P + 1, E: d.Body.RBrace})
			}
		}
		return out
	}
	s := base.WithOpen(path, src, 1)
	if r.IntN(4) > 0 {
		ide.Diagnostics(s, path) // the editor asks for them before anybody types
	} else {
		s.File(path).Unit()
	}
	done := []string{}
	for range count {
		f := s.File(path)
		list := bodies(f)
		if len(list) == 0 {
			return
		}
		body := list[r.IntN(len(list))]
		from := int(body.P) + r.IntN(int(body.E-body.P)+1)
		if r.IntN(3) == 0 { // at the beginning of a line
			from = int(body.P) + strings.LastIndexByte(f.Text()[body.P:from], '\n') + 1
		}
		to := from
		if r.IntN(3) == 0 {
			to = min(int(body.E), from+r.IntN(25))
		}
		added := typing[r.IntN(len(typing))]
		now := f.Edited(from, to, added)
		done = append(done, fmt.Sprintf("%q in place of %q at %d", added, f.Text()[from:to], from))
		if len(done) > 8 {
			done = done[1:]
		}
		s = s.WithEdited(now, 2)
		text := f.Text()[:from] + added + f.Text()[to:]
		if s.File(path).Text() != text {
			t.Errorf("%s, seed %d: after %s the text is wrong", path, seed, strings.Join(done, "; "))
			return
		}
		if r.IntN(3) == 0 { // nobody asks anything between two keys
			continue
		}
		fresh := base.WithOpen(path, text, 2)
		if got, want := everything(s, path), everything(fresh, path); got != want {
			t.Errorf("%s, seed %d: after %s\n%s", path, seed, strings.Join(done, "; "), firstDifference(got, want))
			return
		}
		for range places {
			off := r.IntN(len(text) + 1)
			if r.IntN(2) == 0 { // near the edit
				off = max(0, min(len(text), from+r.IntN(80)-40))
			}
			if got, want := place(s, path, off), place(fresh, path, off); got != want {
				t.Errorf("%s, seed %d: after %s\nat %d, %q\n%s", path, seed, strings.Join(done, "; "), off, text[max(0, off-20):min(len(text), off+20)], firstDifference(got, want))
				return
			}
		}
		if r.IntN(4) == 0 && len(text) > 2*len(src)+200 {
			s = s.WithOpen(path, src, 1)
		}
	}
}

func firstDifference(got, want string) string {
	a, b := strings.Split(got, "\n"), strings.Split(want, "\n")
	for i := range min(len(a), len(b)) {
		if a[i] != b[i] {
			return " got " + a[i] + "\nwant " + b[i]
		}
	}
	if len(a) > len(b) {
		return " got also " + a[len(b)]
	}
	return "want also " + b[len(a)]
}

// everything tells what a snapshot knows about all of a file.
func everything(s *cache.Snapshot, path string) string {
	var b strings.Builder
	for _, d := range ide.Diagnostics(s, path) {
		fmt.Fprintf(&b, "problem %v %d %s %s\n", d.Span, d.Severity, d.Code, d.Msg)
	}
	for _, k := range ide.Tokens(s, path) {
		fmt.Fprintf(&b, "token %v\n", k)
	}
	var symbols func([]ide.Symbol)
	symbols = func(list []ide.Symbol) {
		for _, x := range list {
			fmt.Fprintf(&b, "symbol %s %q %d %v %v\n", x.Name, x.Detail, x.Kind, x.Span, x.NameSpan)
			symbols(x.Children)
		}
	}
	symbols(ide.Symbols(s.File(path)))
	for _, x := range ide.WorkspaceSymbols(context.Background(), s, []string{filepath.Dir(path)}, "") {
		fmt.Fprintf(&b, "in the project %+v\n", x)
	}
	return b.String()
}

// place tells what a snapshot knows about a place.
func place(s *cache.Snapshot, path string, off int) string {
	var b strings.Builder
	at := func(what string, list []ide.Location) {
		for _, l := range list {
			line, col := l.File.Lines().Position(l.Span.Pos())
			fmt.Fprintf(&b, "%s %s %v %d:%d\n", what, l.File.Path, l.Span, line, col)
		}
	}
	if h := ide.Hover(s, path, off); h != nil {
		fmt.Fprintf(&b, "hover %v %q %q\n", h.Span, h.Code, h.Doc)
	}
	at("definition", ide.Definition(s, path, off))
	at("type", ide.TypeDefinition(s, path, off))
	if h := ide.SignatureHelp(s, path, off); h != nil {
		fmt.Fprintf(&b, "signature %q %v %d %q\n", h.Label, h.Params, h.Active, h.Doc)
	}
	if off%8 == 0 { // it takes long
		for _, r := range ide.References(context.Background(), s, []string{filepath.Dir(path)}, path, off) {
			at(fmt.Sprint("reference ", r.Def), []ide.Location{r.Location})
		}
	}
	for _, h := range ide.Highlight(s, path, off) {
		at(fmt.Sprint("highlight ", h.Def), []ide.Location{h.Location})
	}
	if c := ide.Complete(s, path, off); c != nil {
		fmt.Fprintf(&b, "completion %v %v\n", c.Replace, c.Partial)
		for i := range c.Items {
			it := &c.Items[i]
			fmt.Fprintf(&b, "item %q %d %q %q %q %v %q\n", it.Label, it.Kind, it.Detail, it.Insert, it.Snippet, it.Edits, it.Doc())
		}
	}
	return b.String()
}

// TestBeforeAttribute completes before the attribute of a function that is apart, since it has
// been edited: that is not in the brackets yet.
func TestBeforeAttribute(t *testing.T) {
	const src = "module main\n\nstruct Point {}\n\n@[unsafe]\nfn f(p Point) {\n\tprintln(1)\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	base := cache.New(vtest.Config())
	s := base.WithOpen(path, src, 1)
	ide.Diagnostics(s, path)
	s = s.WithEdited(s.File(path).Edited(strings.Index(src, "1)"), strings.Index(src, "1)"), "1"), 2)
	fresh := base.WithOpen(path, s.File(path).Text(), 1)
	for off := strings.Index(src, "@["); src[off] != 'u'; off++ {
		if got, want := place(s, path, off), place(fresh, path, off); got != want {
			t.Errorf("at %q: %s", src[off:off+5], firstDifference(got, want))
		}
	}
}

// TestEditedHead asks about the type that a parameter writes, which other functions use too, after
// an edit in the body of its function.
func TestEditedHead(t *testing.T) {
	const src = "module main\n\nfn first(arg struct { foo string }) {\n\tprintln(arg.foo)\n}\n\nfn main() {\n\tfirst(struct { foo: 'a' })\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	base := cache.New(vtest.Config())
	s := base.WithOpen(path, src, 1)
	ide.Diagnostics(s, path)
	at := strings.Index(src, "\tprintln")
	s = s.WithEdited(s.File(path).Edited(at, at, "\n"), 2)
	text := s.File(path).Text()
	fresh := base.WithOpen(path, text, 1)
	for _, code := range []string{"foo string", "foo)", "foo: 'a'", "arg struct", "arg.foo"} {
		off := strings.Index(text, code) + 1
		if got, want := place(s, path, off), place(fresh, path, off); got != want {
			t.Errorf("%s: %s", code, firstDifference(got, want))
		}
	}
}

// TestEditsStayApart makes sure that the edits of TestEdits take the short way.
func TestEditsStayApart(t *testing.T) {
	dir := vtest.Write(t, shop)
	path := filepath.Join(dir, "main.v")
	s := cache.New(vtest.Config())
	s = s.WithOpen(path, s.File(path).Text(), 1)
	ide.Diagnostics(s, path)
	for _, place := range []string{"\tx := a + 1", "\tmut cart := Cart{}", "\tc.items << it", "\t\tint { 'number"} {
		for _, added := range []string{"\tzz := 1\n", "\tprintln(1, ))\n", "\tx.\n"} {
			f := s.File(path)
			at := strings.Index(f.Text(), place)
			next := s.WithEdited(f.Edited(at, at, added), 2)
			if next.Exact() == next {
				t.Errorf("%q before %q makes the whole file be parsed again", added, place)
			}
			s = next
		}
	}
	f := s.File(path)
	at := strings.Index(f.Text(), "\nfn after(") + 4
	if next := s.WithEdited(f.Edited(at, at, "x"), 2); next.Exact() != next {
		t.Error("the name of a function changes, and nothing else is parsed again")
	}
}
