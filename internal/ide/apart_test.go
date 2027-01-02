package ide_test

import (
	"context"
	"fmt"
	"io/fs"
	"maps"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// kinds has every kind of declaration and statement.
const kinds = `
-- kinds.v --
module main

import os
import strings { new_builder }
import lib as l

// Node is one of a list.
@[heap]
struct Node[T] {
mut:
	value T
	next  &Node[T] = unsafe { nil }
pub:
	name string = 'a${1 + 1}b' // how it is called
	call fn (int, string) !int = unsafe { nil }
}

@[flag]
enum Color as u8 {
	red
	green
	blue
}

interface Shape {
	area() f64
mut:
	grow(by int) Shape
}

type Any = Color | Node[int] | []string | int
type Handler = fn (mut n Node[int], c Color) ?string

const (
	one = 1
	two = one + 1
)

const names = ['x', 'y']!

$if linux {
	fn platform() string { return 'linux' }
} $else {
	fn platform() string {
		return 'other'
	}
}

fn C.malloc(size int) voidptr

@[inline]
@[deprecated: 'use two']
fn (n &Node[T]) get[T](i int) T {
	return n.value
}

fn (a Color) + (b Color) Color {
	return a
}

// set changes the value.
pub fn (mut n Node[int]) set(v int, others ...string) &Node[int] {
	n.value = v
	return n
}

fn oneline(a int) { println('x${a}') }

fn empty() {}

fn label[T](x T) string {
	return x.name
}

fn labels() {
	println(label(1) + label('a'))
}

fn more_labels() {
	println(label(1.5) + label(empty))
}

fn twice(a int) int {
	return a * two
}

fn twice(a string) string {
	return a.repeat(2)
}

fn pair() (int, string) {
	return 1, 'b'
}

fn fails(s string) !string {
	if s == '' {
		return error('empty')
	}
	return s
}

fn all_of_them(mut n Node[int], any Any, shared_ []int, m map[string][]int) ?int {
	defer {
		println('done')
	}
	mut list := []int{len: 3, init: index * 2}
	a, b := pair()
	mut x, y := 1, 'é𝄞 ${b}'
	for i in 0 .. 10 {
		if i == a {
			continue
		}
		list << i
	}
	for k, values in m {
		println('${k}: ${values.len:03d}')
		for v in values {
			x += v
		}
	}
	outer: for {
		for j := 0; j < 3; j++ {
			if j == 1 {
				break outer
			}
		}
	}
	for x < 5 {
		x++
	}
	text := match any {
		Color {
			c := any
			c.str()
		}
		Node[int] { any.name }
		[]string { any.join(',') }
		int { any.hex() }
	}
	if any is Node[int] {
		println(any.name)
	} else if any !is Color && x > 1 {
		println(text)
	}
	if found := os.getenv_opt('HOME') {
		println(found.to_upper())
	} else {
		println(err.msg())
	}
	content := os.read_file('a') or {
		eprintln(err.msg())
		return none
	}
	size := if content.len > 3 { content.len } else { 0 }
	add := fn [size, mut list] (p int, q ...int) int {
		list << p
		inner := p + size
		return inner
	}
	println(add(1, 2, 3).str())
	doubled := list.map(it * 2).filter(it > size)
	list.sort(a < b)
	unsafe {
		ptr := &list[0]
		*ptr = 3
	}
	lock n {
		n.value++
	}
	select {
		got := <-ch {
			println(got)
		}
		else {}
	}
	struct Local {
		field int
	}
	local := Local{
		field: doubled.len
	}
	item := l.new_item('pen', local.field)
	n.set(item.price, 'a', "b${item.name}").set(1)
	mut sb := new_builder(10)
	sb.write_string('x' + y)
	$if windows {
		println('w')
	} $else $if linux ? {
		println('l')
	}
	$for f in Node[int].fields {
		println(f.name)
	}
	assert x > 0, 'no'
	go oneline(x)
	t := spawn twice(x)
	t.wait()
	raw := r'a\' + c'b' + 'it''s'
	ch2 := chan int{cap: 1}
	ch2 <- 1
	z := fails('a')!
	w := fails(z) or { 'none' }
	r := ` + "`x`" + `
	big := 0xff_ff + 1.5e3
	arr := [1, 2, 3]!
	part := arr[1..2]
	kv := {
		'a': 1
		'b': part.len
	}
	goto end
	end:
	return kv['a'] or { x }
}
-- script.vsh --
import os

name := 'x'
fn helper_of_script(s string) string {
	return s + name
}
for f in os.args {
	println(helper_of_script(f))
}
last := name.len
-- main_test.v --
module main

import lib

fn test_total() {
	c := Cart{}
	assert total(c) == lib.new_item('a', 2).price
	assert limit == 10
}
-- lib/lib_test.v --
module lib

fn test_hidden() {
	x := hidden() + new_item('b', 1).price
	assert x == 2
}
`

// more is typed besides what typing has.
var more = []string{
	"\r\n", "\r", "\ufeff", "\xff", "}\n\nfn born() {\n", "}\n", "@[", "// vtest build: windows\n", "\t// more\n", "import os\n", "module other\n", "const three = 3\n",
	"fn ", "fn (", "pub fn wide(a int) {\n}\n", "\tlock x {\n\t}\n", "\tmatch any {\n\t\tColor { any. }\n\t}\n", "struct Late {\n\tx int\n}\n", "\tnew_item(", "\tdescribe(", "\ttwice(1, ", "\tn.", "\tCart{", "limit()", "after(1, 'b')",
	"type T = int\n", "𝄞", "\tx := y.map(it.", "r'", "&'a ", "#", "{", "(", "[", "\t$if windows {\n\t\tprintln(1)\n\t}\n", "\tshared z := Cart{}\n",
}

// calm is typed by who hardly makes mistakes.
var calm = []string{
	"", " ", "\n", "x", "y", ".", "()", "\tzz := 1\n", "\tprintln('a')\n", "\tif 1 == 2 {\n\t\treturn\n\t}\n", "\tfor i in 0 .. 3 {\n\t\tprintln(i)\n\t}\n", "\tdescribe(Cart{})\n", "\titem := lib.new_item('é', 2)\n",
	"\tafter(1, 'b')\n", "\ttwice(1)\n", "\t// limit\n", "limit", "\tlib.hidden()\n", "\tos.exists('a')\n", "\tl.new_item('b', 1)\n", "\r\n", "\n\n", "\tnothing.at_all()\n", "\tnet.", "\trand.\n", "\thttp.x\n", "\tmut c2 := Cart{}\n\tc2.add(lib.Item{})\n",
}

// TestApart edits several files at once, inside of functions and out of them, with
// several changes in one notification, undoes some and opens, closes and saves files in
// between. The answers must be those of a server that has just started.
func TestApart(t *testing.T) { apart(t, false) }

// TestEditsApart does the same for longer, along with TestEdits.
func TestEditsApart(t *testing.T) {
	if os.Getenv("STRESS") == "" {
		t.Skip("STRESS is not set")
	}
	apart(t, true)
}

func apart(t *testing.T, long bool) {
	var asked, short atomic.Int64
	t.Cleanup(func() { t.Logf("%d of %d times something was apart", short.Load(), asked.Load()) })
	first, seeds, count := uint64(0), 12, 25
	if long {
		round, _ := strconv.Atoi(os.Getenv("STRESS"))
		first, seeds, count = uint64(round)*1000+100, 250, 40
	}
	for seed := first; seed < first+uint64(seeds); seed++ {
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			t.Parallel()
			editSeveral(t, seed, count, &asked, &short)
		})
	}
}

// change is one of the edits that a file has had.
type change struct {
	at         int
	old, added string
}

func editSeveral(t *testing.T, seed uint64, count int, asked, short *atomic.Int64) {
	r := rand.New(rand.NewPCG(seed, 7))
	dir := vtest.Write(t, shop+strings.TrimPrefix(kinds, "\n"))
	names := []string{"main.v", "more.v", "kinds.v", "lib/lib.v", "script.vsh", "main_test.v", "lib/lib_test.v"}
	disk := map[string]string{}
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	write := func(name, src string) {
		disk[name] = src
		if err := os.WriteFile(at(name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	for _, name := range names {
		b, err := os.ReadFile(at(name))
		if err != nil {
			t.Fatal(err)
		}
		src := string(b)
		switch r.IntN(6) {
		case 0, 1:
			src = strings.ReplaceAll(src, "\n", "\r\n")
		case 2:
			src = "\ufeff" + src
		}
		write(name, src)
	}
	opened, undo := map[string]string{}, map[string][]change{}
	careful := r.IntN(2) == 0
	s := cache.New(vtest.Config())
	var done []string
	step := func(name string) (what string) {
		path := at(name)
		if _, ok := opened[name]; !ok {
			opened[name] = disk[name]
			s = s.WithOpen(path, disk[name], 1)
			return "open " + name
		}
		switch r.IntN(30) {
		case 0:
			delete(opened, name)
			delete(undo, name)
			s = s.WithClosed(path)
			return "close " + name
		case 1:
			write(name, opened[name])
			s = s.WithDiskChanges([]string{path})
			return "save " + name
		case 2:
			opened[name] = disk[name]
			delete(undo, name)
			s = s.WithOpen(path, disk[name], 1)
			return "revert " + name
		}
		f := s.File(path)
		for range 1 + max(0, r.IntN(6)-3) {
			text := opened[name]
			if r.IntN(3) > 0 { // to know where the edit is, as in a notification
				f.Lines()
			}
			c := change{}
			if list := undo[name]; len(list) > 0 && (r.IntN(3) == 0 || len(list) > 6) {
				last := list[len(list)-1]
				c = change{last.at, last.added, last.old}
				undo[name] = list[:len(list)-1]
			} else {
				from, to := somewhere(r, text)
				pieces := typing
				if careful && r.IntN(20) > 0 {
					from, to = inside(r, text)
					pieces = calm
				} else if r.IntN(3) == 0 {
					pieces = more
				}
				c = change{from, text[from:to], pieces[r.IntN(len(pieces))]}
				undo[name] = append(list, c)
			}
			f = f.Edited(c.at, c.at+len(c.old), c.added)
			opened[name] = text[:c.at] + c.added + text[c.at+len(c.old):]
			what += fmt.Sprintf(" %s: %q in place of %q at %d.", name, c.added, c.old, c.at)
		}
		s = s.WithEdited(f, 2)
		return what
	}
	fail := func(where, got, want string) {
		t.Fatalf("after %s\n%s\n%s", strings.Join(done[max(0, len(done)-12):], "\n"), where, firstDifference(got, want))
	}
	for range count {
		for range 1 + r.IntN(3) {
			if r.IntN(3) == 0 { // somebody still works with what there was
				go ide.Diagnostics(s, at(names[r.IntN(len(names))]))
			}
			done = append(done, step(names[r.IntN(len(names))]))
		}
		if r.IntN(4) == 0 {
			go s.Index([]string{dir}, func() bool { return true })
		}
		fresh := cache.New(vtest.Config())
		for _, name := range slices.Sorted(maps.Keys(opened)) {
			fresh = fresh.WithOpen(at(name), opened[name], 1)
			if got := s.File(at(name)).Text(); got != opened[name] {
				t.Fatalf("after %s\nthe text of %s is\n%q, want\n%q", strings.Join(done, "\n"), name, got, opened[name])
			}
		}
		// The first question can be any of them.
		r.Shuffle(len(names), func(i, j int) { names[i], names[j] = names[j], names[i] })
		for _, name := range names[:4] {
			text, ok := opened[name]
			if !ok {
				text = disk[name]
			}
			for range 6 {
				off, _ := somewhere(r, text)
				if got, want := place(s, at(name), off), place(fresh, at(name), off); got != want {
					fail(fmt.Sprintf("%s at %d, %q", name, off, text[max(0, off-20):min(len(text), off+20)]), got, want)
				}
			}
			if got, want := everything(s, at(name)), everything(fresh, at(name)); got != want {
				fail("all of "+name, got, want)
			}
			for range 2 {
				off := r.IntN(len(text) + 1)
				for off < len(text) && (text[off]|0x20 < 'a' || text[off]|0x20 > 'z') {
					off++
				}
				list := func(s *cache.Snapshot) string {
					var b strings.Builder
					for _, x := range ide.References(context.Background(), s, []string{dir}, at(name), off) {
						line, col := x.File.Lines().Position(x.Span.Pos())
						fmt.Fprintf(&b, "%s %v %d:%d %v\n", x.File.Path, x.Span, line, col, x.Def)
					}
					return b.String()
				}
				if got, want := list(s), list(fresh); got != want {
					fail(fmt.Sprintf("the uses of what is at %d of %s, %q", off, name, text[off:min(len(text), off+20)]), got, want)
				}
			}
			compareLines(t, s.File(at(name)), text)
		}
		for _, query := range []string{"", "limit", "it", "TW"} {
			got := fmt.Sprintf("%+v", ide.WorkspaceSymbols(context.Background(), s, []string{dir}, query))
			if want := fmt.Sprintf("%+v", ide.WorkspaceSymbols(context.Background(), fresh, []string{dir}, query)); got != want {
				fail(fmt.Sprintf("the symbols like %q", query), got, want)
			}
		}
		if asked.Add(1); s.Exact() != s {
			short.Add(1)
		}
	}
}

// somewhere returns a stretch of the text, which mostly is inside of a function.
func somewhere(r *rand.Rand, text string) (from, to int) {
	from = r.IntN(len(text) + 1)
	if r.IntN(4) > 0 {
		var bodies []syntax.Span
		for _, d := range syntax.Parse(text).Decls {
			if d, ok := d.(*syntax.FnDecl); ok && d.Body != nil {
				bodies = append(bodies, d.Body.Span)
			}
		}
		if len(bodies) > 0 {
			b := bodies[r.IntN(len(bodies))]
			switch r.IntN(12) {
			case 0: // around where it begins
				from = int(b.P) + r.IntN(3)
			case 1: // and where it ends
				from = int(b.E) - r.IntN(3)
			default:
				from = int(b.P) + 1 + r.IntN(max(1, int(b.E-b.P)-1))
			}
		}
	}
	switch from = max(0, min(from, len(text))); r.IntN(6) {
	case 0:
		return from, min(len(text), from+r.IntN(30))
	case 1: // the rest of the line
		return from, from + strings.IndexByte(text[from:]+"\n", '\n')
	}
	return from, from
}

// inside returns a stretch of a line of the body of a function, or the beginning of one.
func inside(r *rand.Rand, text string) (from, to int) {
	var bodies []syntax.Span
	for _, d := range syntax.Parse(text).Decls {
		if d, ok := d.(*syntax.FnDecl); ok && d.Body != nil && d.Body.RBrace > 0 {
			bodies = append(bodies, syntax.Span{P: d.Body.P + 1, E: d.Body.RBrace})
		}
	}
	if len(bodies) == 0 {
		return len(text), len(text)
	}
	b := bodies[r.IntN(len(bodies))]
	from = b.Pos() + r.IntN(b.End()-b.Pos()+1)
	if i := strings.LastIndexByte(text[b.Pos():from], '\n'); i >= 0 && r.IntN(4) > 0 {
		from = b.Pos() + i + 1
	}
	if to = from; r.IntN(6) == 0 {
		for to < b.End() && (text[to]|0x20 >= 'a' && text[to]|0x20 <= 'z' || text[to] == '\t') {
			to++
		}
	}
	return from, to
}

// compareLines makes sure that the places of a file are those that its text says.
func compareLines(t *testing.T, f *cache.File, text string) {
	t.Helper()
	if f == nil {
		return
	}
	got, want := f.Lines(), cache.NewFile("", text).Lines()
	cursor := got.Cursor()
	for off := range len(text) + 1 {
		line, col := want.Position(off)
		if l, c := got.Position(off); l != line || c != col {
			t.Fatalf("%s: %d is at %d:%d, want %d:%d", f.Path, off, l, c, line, col)
		}
		if l, c := cursor.Position(off); l != line || c != col {
			t.Fatalf("%s: %d is at %d:%d for a cursor, want %d:%d", f.Path, off, l, c, line, col)
		}
		if g, w := got.Offset(line, col), want.Offset(line, col); g != w {
			t.Fatalf("%s: %d:%d is at %d, want %d", f.Path, line, col, g, w)
		}
	}
}

// TestNearKinds asks about places of every kind of statement in functions that nobody has
// checked, and in the same that have been checked whole.
func TestNearKinds(t *testing.T) {
	dir := vtest.Write(t, shop+strings.TrimPrefix(kinds, "\n"))
	round, err := strconv.Atoi(os.Getenv("STRESS"))
	texts := 60
	if err == nil {
		texts = 1500
	}
	base := cache.New(vtest.Config())
	names := []string{"kinds.v", "main.v"}
	pieces := slices.Concat(typing, more, []string{
		"\tany.", "\tit.", "\trand.", "\thttp.", "\terr.", "\tx.", "\tlist.", "\tif x is ", "\tif any is Node[int] && any.", "\ttwice(", "\tn.set(1, ", "\tfor q in list {\n\t\tq.", "\tmatch any {\n\t\tint {\n\t\t\tany.",
		"\tlist.map(it.", "\tadd := fn (o Any) {\n\t\to.", "\tz := x or {\n\t\terr.", "\tif w := os.getenv_opt('a') {\n\t\tw.", " + x.", "?.", "!.", "\tnode := Node[int]{\n\t\t", "\tcolor := Color.", "\tif c == .", "\treturn ", "\t$if linux {\n\t\tx.",
	})
	cache.Parallel(texts, func(n int) {
		r := rand.New(rand.NewPCG(uint64(n+round*texts), 11))
		path := filepath.Join(dir, names[r.IntN(len(names))])
		text := base.File(path).Text()
		typed := ""
		if n > 1 {
			from, to := somewhere(r, text)
			typed = pieces[r.IntN(len(pieces))]
			text = text[:from] + typed + text[to:]
		}
		part, all := base.WithOpen(path, text, 1), base.WithOpen(path, text, 1)
		ide.Diagnostics(all, path)
		ask := func(s *cache.Snapshot, off int) string {
			var b strings.Builder
			if h := ide.SignatureHelp(s, path, off); h != nil {
				fmt.Fprintf(&b, "signature %q %v %d %q\n", h.Label, h.Params, h.Active, h.Doc)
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
		for off := r.IntN(3); off <= len(text); off += 1 + r.IntN(4) {
			if got, want := ask(part, off), ask(all, off); got != want {
				t.Errorf("text %d, with %q: at %d of %s, the end of\n%s\n%s", n+round*texts, typed, off, filepath.Base(path), text[max(0, off-400):off], firstDifference(got, want))
				return
			}
		}
	})
}

// TestNearCalls asks for the signature of the calls of real code, also when they are not
// finished.
func TestNearCalls(t *testing.T) {
	cfg := vtest.Config()
	dirs := []string{"vlib"}
	if root := os.Getenv("VROOT"); root != "" {
		cfg = project.Detect(root)
		dirs = []string{"vlib/os", "vlib/net/http", "vlib/v/parser", "vlib/v/checker", "vlib/v/tests", "vlib/x/json2", "vlib/arrays", "vlib/time", "examples"}
	}
	var files []string
	for _, d := range dirs {
		filepath.WalkDir(filepath.Join(cfg.VRoot, filepath.FromSlash(d)), func(p string, e fs.DirEntry, err error) error {
			if err == nil && !e.IsDir() && strings.HasSuffix(p, ".v") {
				files = append(files, project.Clean(p))
			}
			return nil
		})
	}
	round, _ := strconv.Atoi(os.Getenv("STRESS"))
	base := cache.New(cfg)
	var asked, found atomic.Int64
	count := min(len(files), 400)
	cache.Parallel(count, func(n int) {
		r := rand.New(rand.NewPCG(uint64(n+round*count), 13))
		path := files[(n*len(files)/count+round)%len(files)]
		text := base.File(path).Text()
		if from, to := inside(r, text); r.IntN(3) > 0 {
			typed := []string{"(", ")", ",", "foo(", "\tprintln(", "\tos.exists(", "\tx := fn (a int) {\n", "}", "{", "\n", "\tif x := f(", "\tmatch x {\n\t\ta { f("}[r.IntN(12)]
			text = text[:from] + typed + text[to:]
		}
		part, all := base.WithOpen(path, text, 1), base.WithOpen(path, text, 1)
		ide.Diagnostics(all, path)
		var places []int
		for off := range len(text) {
			if text[off] == '(' || text[off] == ',' {
				places = append(places, off+1)
			}
		}
		for range min(len(places), 40) {
			off := min(len(text), places[r.IntN(len(places))]+r.IntN(3))
			got, want := ide.SignatureHelp(part, path, off), ide.SignatureHelp(all, path, off)
			if asked.Add(1); want != nil {
				found.Add(1)
			}
			if a, b := fmt.Sprintf("%+v", got), fmt.Sprintf("%+v", want); a != b {
				t.Errorf("%s at %d, %q:\n got %s\nwant %s", path, off, text[max(0, off-60):off], a, b)
			}
		}
	})
	t.Logf("%d places, %d of them in calls", asked.Load(), found.Load())
}

// TestNearBrokenMatch completes after a branch of a match that something else follows.
func TestNearBrokenMatch(t *testing.T) {
	src := "module main\n\ntype Any = int | string\n\nfn f(any Any) {\n\tmatch any {\n\t\tint {\n\t\t}\n\tfor {\n\t}\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	off := strings.Index(src, "\n\tfor {")
	part, all := cache.New(vtest.Config()), cache.New(vtest.Config())
	ide.Diagnostics(all, path)
	detail := func(s *cache.Snapshot) string {
		for _, it := range ide.Complete(s, path, off).Items {
			if it.Label == "any" {
				return it.Detail
			}
		}
		return ""
	}
	if got, want := detail(part), detail(all); got != want {
		t.Errorf("`any` is a %q, and a %q once all of the function is checked", got, want)
	}
}

// TestApartAttribute completes at the very beginning of a function that was edited.
func TestApartAttribute(t *testing.T) {
	src := "module main\n\n@[inline]\nfn f() int {\n\treturn 1\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config()).WithOpen(path, src, 1)
	ide.Diagnostics(s, path)
	at := strings.Index(src, "return")
	s = s.WithEdited(s.File(path).Edited(at, at, "x := 1\n\t"), 2)
	if s.Exact() == s {
		t.Fatal("the whole file was parsed again")
	}
	off := strings.Index(src, "@") + 1
	if got, want := place(s, path, off), place(s.Exact(), path, off); got != want {
		t.Error(firstDifference(got, want))
	}
}

// TestApartModule edits a function of a file whose module has attributes, which are not next to it.
func TestApartModule(t *testing.T) {
	const src = "@[has_globals; strict_map_index]\n@[deprecated: 'the one that was written first of all of them']\nmodule main\n\nfn f() int {\n\tm := {\n\t\t'a': 1\n\t}\n\treturn m['a']\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config()).WithOpen(path, src, 1)
	ide.Diagnostics(s, path)
	at := strings.Index(src, "m := ")
	s = s.WithEdited(s.File(path).Edited(at, at, "_ = 1\n\t"), 2)
	if s.Exact() == s {
		t.Fatal("the whole file was parsed again")
	}
	got, want := ide.Diagnostics(s, path), ide.Diagnostics(s.Exact(), path)
	if len(want) != 2 || !slices.Equal(got, want) { // the other one is that nobody uses f
		t.Errorf("got %v, want %v", got, want)
	}
}

// TestApartReturn edits a function with a \r behind that ends no line.
func TestApartReturn(t *testing.T) {
	for _, src := range []string{"fn f() {\n\treturn\n}\r", "fn f() {\n\treturn\n}\r// é\n\nfn g() {}\n", "fn f() {\r\n\treturn\r\n}\r\n"} {
		path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
		s := cache.New(vtest.Config()).WithOpen(path, src, 1)
		ide.Diagnostics(s, path)
		at := strings.Index(src, "return")
		f := s.File(path).Edited(at, at, "x := 1\n\t")
		compareLines(t, f, src[:at]+"x := 1\n\t"+src[at:])
	}
}

// TestApartCalls edits the first of two functions that call a generic one with types that lack the
// same: those of the first call are told.
func TestApartCalls(t *testing.T) {
	const src = "fn name[T](x T) string {\n\treturn x.name\n}\n\nfn main() {\n\tprintln(name('a'))\n}\n\npub fn other() {\n\tprintln(name(1))\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config()).WithOpen(path, src, 1)
	ide.Diagnostics(s, path)
	at := strings.Index(src, "\tprintln")
	s = s.WithEdited(s.File(path).Edited(at, at, "\tprintln(1)\n"), 2)
	if s.Exact() == s {
		t.Fatal("the whole file was parsed again")
	}
	got, want := ide.Diagnostics(s, path), ide.Diagnostics(s.Exact(), path)
	if len(want) != 1 || !slices.Equal(got, want) {
		t.Errorf("got %v, want %v", got, want)
	}
}

// TestApartLocalTypes edits the type that a function declares, which it calls a generic one with.
func TestApartLocalTypes(t *testing.T) {
	const src = "fn show[T](x T) string {\n\treturn x.name\n}\n\nfn main() {\n\tstruct Loc {\n\t\tnme string\n\t}\n\n\tprintln(show(Loc{'a'}))\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src), "main.v")
	s := cache.New(vtest.Config()).WithOpen(path, src, 1)
	if got := ide.Diagnostics(s, path); len(got) != 1 {
		t.Fatalf("got %v, want one", got)
	}
	at := strings.Index(src, "nme")
	s = s.WithEdited(s.File(path).Edited(at, at+3, "name"), 2)
	if s.Exact() == s {
		t.Fatal("the whole file was parsed again")
	}
	if got := ide.Diagnostics(s, path); len(got) != 0 {
		t.Errorf("got %v, want none", got)
	}
	s = s.WithEdited(s.File(path).Edited(at, at+4, "nome"), 3)
	if got := ide.Diagnostics(s, path); len(got) != 1 {
		t.Errorf("got %v, want one", got)
	}
}

// TestApartMany edits more functions of a file than those that can be apart from it, while
// several ask about it at once.
func TestApartMany(t *testing.T) {
	var b strings.Builder
	b.WriteString("module main\n\nstruct Box {\n\tsize int\n}\n\n")
	for i := range 80 {
		fmt.Fprintf(&b, "// f%d is one of many.\nfn f%d(b Box) int {\n\treturn b.size\n}\n\n", i, i)
	}
	text := b.String()
	path := filepath.Join(vtest.Write(t, "-- main.v --\n"+text), "main.v")
	base := cache.New(vtest.Config())
	s := base.WithOpen(path, text, 1)
	ide.Diagnostics(s, path)
	r := rand.New(rand.NewPCG(1, 17))
	for n, i := range r.Perm(80) {
		at := strings.Index(text, fmt.Sprintf("fn f%d(", i))
		at += strings.Index(text[at:], "\treturn")
		added := fmt.Sprintf("\tx%d := f%d(b) + nothing\n", i, (i+7)%80)
		s = s.WithEdited(s.File(path).Edited(at, at, added), 2)
		text = text[:at] + added + text[at:]
		if n%9 != 8 {
			continue
		}
		fresh := base.WithOpen(path, text, 2)
		cache.Parallel(8, func(k int) {
			if k == 0 {
				if got, want := everything(s, path), everything(fresh, path); got != want {
					t.Errorf("after %d edits: %s", n+1, firstDifference(got, want))
				}
				return
			}
			off := (at + k*331) % len(text) &^ 7
			if got, want := place(s, path, off), place(fresh, path, off); got != want {
				t.Errorf("after %d edits, at %d: %s", n+1, off, firstDifference(got, want))
			}
		})
		compareLines(t, s.File(path), text)
	}
}

// TestApartFlags edits a function with a comment that gives the flags to build the file with.
func TestApartFlags(t *testing.T) {
	const line = "// vtest vflags: -d foo\n"
	const without = "module main\n\nfn test_a() {\n\tx := 1\n\t$if foo ? {\n\t\tnothing()\n\t}\n}\n"
	at := strings.Index(without, "\tx")
	with := without[:at] + line + without[at:]
	for _, src := range []string{with, without} {
		path := filepath.Join(vtest.Write(t, "-- main_test.v --\n"+src), "main_test.v")
		s := cache.New(vtest.Config()).WithOpen(path, src, 1)
		ide.Diagnostics(s, path)
		if src == with {
			s = s.WithEdited(s.File(path).Edited(at, at+len(line), ""), 2)
		} else {
			s = s.WithEdited(s.File(path).Edited(at, at, line), 2)
		}
		if got, want := everything(s, path), everything(cache.New(vtest.Config()).WithOpen(path, s.File(path).Text(), 1), path); got != want {
			t.Error(firstDifference(got, want))
		}
	}
}

// TestApartBuild edits a function above a comment that tells where the file is built.
func TestApartBuild(t *testing.T) {
	src := "module main\n\nfn f() {\n\treturn\n}\n\n" + strings.Repeat("\n", 1940) + "// one\n\n// vtest build: windows && linux\n\nfn g() {\n\tnothing()\n}\n"
	path := filepath.Join(vtest.Write(t, "-- main_test.v --\n"+src), "main_test.v")
	s := cache.New(vtest.Config()).WithOpen(path, src, 1)
	ide.Diagnostics(s, path)
	at := strings.Index(src, "return")
	s = s.WithEdited(s.File(path).Edited(at, at, strings.Repeat("g()\n\t", 20)), 2)
	if got, want := everything(s, path), everything(s.Exact(), path); got != want {
		t.Error(firstDifference(got, want))
	}
}
