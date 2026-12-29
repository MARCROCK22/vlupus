package main

import (
	"cmp"
	"context"
	"encoding/json"
	"fmt"
	"maps"
	"os"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// session opens every file in the program itself, as an editor does, and asks about every
// name. The answers must be those that the functions of internal/ide give for a snapshot
// that has just been made.
func init() { tracks["session"] = everyName }

const (
	// A few files are open at once, and then others. Each time the server begins anew with
	// what it knows of them.
	filesAtOnce = 48
	bytesAtOnce = 3 << 20
	// namesAtOnce is how many a goroutine asks about before it looks at the answers.
	namesAtOnce = 40
	// fewFiles is in how many a name can be for its references to be asked at every place.
	// Those of the others are asked where they are declared.
	fewFiles = 12
)

// timeFor is how long an answer can take. People take 0.1 seconds for instantly, which is
// what hovers and completions have to be, and lose the thread of what they do after 1 second.
// The answers about all of a file or of the project have that. For the references to a name
// that is in a great many files, up to 7000 of them, these are read and checked again each
// time, because their trees would take too much memory.
func timeFor(kind string) time.Duration {
	switch kind {
	case "textDocument/hover", "textDocument/definition", "textDocument/typeDefinition", "textDocument/documentHighlight", "textDocument/prepareRename", "textDocument/completion":
		return 100 * time.Millisecond
	case manyReferences:
		return 3 * time.Second
	}
	return time.Second
}

const manyReferences = "textDocument/references to a name of many files"

type asker struct {
	c     *corpus
	r     *report
	e     *editor
	base  *cache.Snapshot
	roots []string
	files sync.Map // in how many files a word is
	// great is held by who asks for the references to a name of many files, or finds them:
	// it takes a lot of memory, and nobody asks for several at once.
	great sync.Mutex
	slow  map[string][]slow
}

// slow is an answer that took long, asked again with nothing else going on.
type slow struct {
	place string
	took  time.Duration
}

func everyName(c *corpus, r *report) error {
	var units []unit
	for _, path := range c.all {
		parts := unit{path, 0, 1}.work()/20_000 + 1
		for i := range parts {
			units = append(units, unit{path, i, parts})
		}
	}
	units = share(c, units, unit.work)
	c.files = nil
	for _, u := range units {
		if u.part == 0 {
			c.files = append(c.files, u.path)
		}
	}
	base := make(chan *cache.Snapshot, 1)
	go func() { base <- newBase(c) }()
	program, err := build()
	if err != nil {
		return err
	}
	e, err := start(program, c, r)
	if err != nil {
		return err
	}
	s := &asker{c: c, r: r, e: e, base: <-base, roots: []string{c.root}, slow: map[string][]slow{}}
	fmt.Printf("%v: ready\n", time.Since(began).Round(time.Second))
	for len(units) > 0 {
		n, size := 0, 0
		for n < min(len(units), filesAtOnce) && size < bytesAtOnce {
			size += sizeOf(units[n].path)
			n++
		}
		if err := s.batch(units[:n]); err != nil {
			r.skip("files after the server stopped", len(units))
			break
		}
		now, _ := e.memory()
		fmt.Printf("%v: %d files, %d MB\n", time.Since(began).Round(time.Second), n, now)
		units = units[n:]
	}
	now, peak := e.memory()
	fmt.Printf("memory of the server: %d MB at the end, %d MB at most\n", now, peak)
	if err := s.growth(c.files[:min(len(c.files), filesAtOnce)]); err != nil {
		return nil
	}
	for _, kind := range slices.Sorted(maps.Keys(s.slow)) {
		for i, x := range s.slow[kind] {
			if i < 3 {
				fmt.Printf("slowest %s: %v at %s\n", kind, x.took.Round(time.Microsecond), x.place)
			}
		}
	}
	e.end()
	return nil
}

var began = time.Now()

// unit is a file, or a part of the names of one that is long: who asks about a name in a
// long file has to look at all of it.
type unit struct {
	path        string
	part, parts int
}

// work is about how many milliseconds a unit takes.
func (u unit) work() int {
	size := sizeOf(u.path)
	return (30 + size/1000*size/1000*65/1000) / u.parts
}

func sizeOf(path string) int {
	st, err := os.Stat(path)
	if err != nil {
		return 0
	}
	return int(st.Size()) + 500
}

// newBase returns a snapshot with nothing open, which knows what words each file has.
func newBase(c *corpus) *cache.Snapshot {
	base := cache.New(project.Detect("", c.root))
	base.Index([]string{c.root}, func() bool { return true })
	return base
}

// growth opens the same files again and again, and edits them. What the server takes for
// that has to be the same after a few times.
func (s *asker) growth(paths []string) error {
	const rounds = 16
	var took []int
	for range rounds {
		for _, path := range paths {
			src := s.base.File(path).Text()
			s.e.open(uriOf(path), src, 1)
			end := newPage(src).position(len(src))
			s.e.tell("textDocument/didChange", map[string]any{
				"textDocument":   map[string]any{"uri": uriOf(path), "version": 2},
				"contentChanges": []any{map[string]any{"range": lsp.Range{Start: end, End: end}, "text": "\n// more\n"}},
			})
		}
		for _, path := range paths {
			if _, err := s.e.problems(uriOf(path), 2); err != nil {
				return err
			}
		}
		for _, path := range paths {
			s.e.close(uriOf(path))
		}
		now, _ := s.e.memory()
		took = append(took, now)
	}
	before, after := slices.Max(took[:rounds/2]), slices.Max(took[rounds/2:])
	fmt.Printf("memory after opening the same files again: %d MB\n", took)
	if after > before*5/4+50 {
		s.r.bad("the memory grows", "", "from %d to %d MB", before, after)
	} else {
		s.r.ok("sessions whose memory does not grow", 1)
	}
	return nil
}

// batch opens some files, asks all about them and closes them.
func (s *asker) batch(units []unit) error {
	a := &expected{snap: s.base.Aside(), roots: s.roots, open: map[string]int32{}}
	var paths []string
	for _, u := range units {
		a.open[u.path] = 1
		paths = append(paths, u.path)
	}
	listed := a.snap.Sources(s.roots)
	for _, path := range paths {
		text := a.snap.File(path).Text()
		s.e.open(uriOf(path), text, 1)
		// What is in a folder testdata only counts while it is open. The others stay closed
		// here: what is known of a file cannot depend on that.
		if _, ok := slices.BinarySearch(listed, path); !ok {
			a.snap = a.snap.WithOpen(path, text, 1)
		}
	}
	for _, path := range paths {
		got, err := s.e.problems(uriOf(path), 1)
		if err != nil {
			return err
		}
		s.e.compare("diagnostics", s.c.rel(path), encode(got), attempt(func() any { return a.problems(path) }))
	}
	for _, u := range units {
		if u.part > 0 {
			continue
		}
		if err := s.whole(a, u.path); err != nil {
			return err
		}
	}
	type part struct {
		path  string
		names []syntax.Span
	}
	var parts []part
	for _, u := range units {
		list := names(a.snap.File(u.path).Unit().File)
		for list := range slices.Chunk(list[len(list)*u.part/u.parts:len(list)*(u.part+1)/u.parts], namesAtOnce) {
			parts = append(parts, part{u.path, list})
		}
	}
	failed := make(chan error, len(parts))
	cache.Parallel(len(parts), func(i int) {
		if len(failed) == 0 {
			if err := s.names(a, parts[i].path, parts[i].names); err != nil {
				failed <- err
			}
		}
	})
	if len(failed) > 0 {
		return <-failed
	}
	if err := s.again(); err != nil {
		return err
	}
	for _, path := range paths {
		want := a.problems(path)
		for _, p := range s.e.history(uriOf(path)) {
			if len(p.Diagnostics) != len(want) {
				s.r.bad("diagnostics that change by themselves", s.c.rel(path), "%d and then %d", len(p.Diagnostics), len(want))
			}
		}
		s.e.close(uriOf(path))
	}
	return nil
}

// again asks again, one by one, what took longest, because a machine that has a lot to do
// at once does not tell how long an answer takes.
func (s *asker) again() error {
	s.e.mu.Lock()
	all := s.e.slowest
	s.e.slowest = map[string][]*asked{}
	s.e.mu.Unlock()
	for kind, list := range all {
		for _, q := range list {
			took := q.took
			switch kind {
			case "textDocument/documentSymbol", "textDocument/semanticTokens/full", "initialize": // which the server keeps, and were alone
			default:
				took = time.Hour
				for i := 0; i < 3 && took > timeFor(kind)/2; i++ {
					q := s.e.ask(q.method, q.params)
					if err := s.e.wait(q); err != nil {
						return err
					}
					took = min(took, q.took)
				}
			}
			x := slow{q.place(s.c), took}
			if took > timeFor(kind) {
				s.r.bad("slow "+kind, x.place, "%v", took)
			}
			s.slow[kind] = append(s.slow[kind], x)
		}
		slices.SortFunc(s.slow[kind], func(a, b slow) int { return cmp.Compare(b.took, a.took) })
		s.slow[kind] = s.slow[kind][:min(len(s.slow[kind]), slowOnes)]
	}
	s.e.mu.Lock()
	s.e.slowest = map[string][]*asked{}
	s.e.mu.Unlock()
	return nil
}

// whole asks what is about all of a file, one thing after the other.
func (s *asker) whole(a *expected, path string) error {
	f := a.snap.File(path)
	page := a.page(f)
	uri := encode(uriOf(path))
	doc := fmt.Appendf(nil, `{"textDocument":{"uri":%s}}`, uri)
	all := page.span(syntax.Span{E: int32(len(f.Text()))})
	one := func(method string, params json.RawMessage, want func() any) error {
		q := s.e.ask(method, params)
		if err := s.e.wait(q); err != nil {
			return err
		}
		s.e.judge(q, want)
		return nil
	}
	inside := func(r lsp.Range, only string) json.RawMessage {
		return fmt.Appendf(nil, `{"textDocument":{"uri":%s},"range":%s,"context":{"diagnostics":[],"triggerKind":1%s}}`, uri, encode(r), only)
	}
	err := cmp.Or(
		one("textDocument/semanticTokens/full", doc, func() any { return a.tokens(path) }),
		one("textDocument/documentSymbol", doc, func() any { return a.symbols(path) }),
		one("textDocument/foldingRange", doc, func() any { return a.folds(path) }),
		one("textDocument/inlayHint", fmt.Appendf(nil, `{"textDocument":{"uri":%s},"range":%s}`, uri, encode(all)), func() any { return a.hints(path) }),
		one("textDocument/codeAction", inside(all, `,"only":["source.organizeImports"]`), func() any { return a.fixes(path, syntax.Span{}, true) }),
	)
	for _, d := range ide.Diagnostics(a.snap, path) {
		err = cmp.Or(err, one("textDocument/codeAction", inside(page.span(d.Span), ""), func() any { return a.fixes(path, d.Span, false) }))
	}
	return err
}

// names asks all about some names of a file.
func (s *asker) names(a *expected, path string, list []syntax.Span) error {
	f := a.snap.File(path)
	page := a.page(f)
	uri := encode(uriOf(path))
	type question struct {
		*asked
		want func(q *asked) any
	}
	var all []question
	var great []func() question
	for i, name := range list {
		// The cursor can be before a name, inside or after.
		off := name.Pos() + (name.End()-name.Pos())*(i%3)/2
		params := func(off int, more string) json.RawMessage {
			p := page.position(off)
			b := append(make([]byte, 0, len(uri)+120), `{"textDocument":{"uri":`...)
			b = append(append(b, uri...), `},"position":{"line":`...)
			b = append(strconv.AppendUint(b, uint64(p.Line), 10), `,"character":`...)
			b = append(strconv.AppendUint(b, uint64(p.Character), 10), '}')
			return append(append(b, more...), '}')
		}
		ask := func(method string, params json.RawMessage, want func(q *asked) any) {
			all = append(all, question{s.e.ask(method, params), want})
		}
		here := params(off, "")
		word := strings.TrimPrefix(name.Text(f.Text()), "@")
		o := object(a.snap, path, off)
		ask("textDocument/hover", here, func(*asked) any { return a.hover(path, off) })
		ask("textDocument/definition", here, func(q *asked) any {
			list := ide.Definition(a.snap, path, off)
			s.point(q, word, list, o)
			return a.locations(list)
		})
		ask("textDocument/typeDefinition", here, func(q *asked) any {
			list := ide.TypeDefinition(a.snap, path, off)
			s.point(q, "", list, o)
			return a.locations(list)
		})
		ask("textDocument/documentHighlight", here, func(*asked) any { return a.highlights(path, off) })
		ask("textDocument/prepareRename", here, func(q *asked) any { return a.renameable(q, path, off) })
		ask("textDocument/completion", params(name.End(), ""), func(q *asked) any { return a.completion(path, name.End(), listNumber(q.result)) })
		files := s.having(word)
		if !few(o, files, name) {
			s.r.skip("references to a name of many files, away from its declaration", 1)
			continue
		}
		place := params(off, `,"context":{"includeDeclaration":true}`)
		want := func(q *asked) any {
			find := func() any {
				var list []ide.Location
				for _, x := range ide.References(context.Background(), a.snap, s.roots, path, off) {
					list = append(list, x.Location)
				}
				s.point(q, word, list, o)
				return encode(a.locations(list))
			}
			if o == nil {
				return find()
			}
			// They are the same from every place that names the same thing.
			once, _ := a.uses.LoadOrStore(o, sync.OnceValue(find))
			return once.(func() any)()
		}
		if files > ide.Many {
			great = append(great, func() question { return question{s.e.askAs(manyReferences, "textDocument/references", place), want} })
		} else {
			ask("textDocument/references", place, want)
		}
	}
	look := func(q question) error {
		if err := s.e.wait(q.asked); err != nil {
			return err
		}
		s.e.judge(q.asked, func() any { return q.want(q.asked) })
		return nil
	}
	for _, q := range all {
		if err := look(q); err != nil {
			return err
		}
	}
	s.great.Lock()
	defer s.great.Unlock()
	for _, ask := range great {
		if err := look(ask()); err != nil {
			return err
		}
	}
	return nil
}

// object returns what a name stands for, nil if it is not known.
func object(s *cache.Snapshot, path string, off int) *sema.Object {
	in, at := s.Look(path, off)
	if in == nil {
		return nil
	}
	if u := in.UseAt(at); u != nil {
		return u.Obj
	}
	return nil
}

// having returns in how many files a word is.
func (s *asker) having(word string) int {
	n, ok := s.files.Load(word)
	if !ok {
		n = len(s.base.Naming(context.Background(), s.roots, nil, word))
		s.files.Store(word, n)
	}
	return n.(int)
}

// few reports whether to ask for the references to o at a place where its name is.
func few(o *sema.Object, files int, at syntax.Span) bool {
	if o == nil || o.Span == at || files <= fewFiles {
		return true
	}
	switch o.Kind {
	case sema.VarObj, sema.ParamObj, sema.TypeParamObj, sema.ModuleObj: // only its file has them
		return true
	}
	return false
}

// point checks that an answer points at whole names, and at the name that was asked about
// if there is one. A module is not where its name is.
func (s *asker) point(q *asked, word string, list []ide.Location, o *sema.Object) {
	for _, l := range list {
		src := l.File.Text()
		p, e := l.Span.Pos(), l.Span.End()
		if p < 0 || e < p || e > len(src) {
			s.r.bad("a place out of its file", q.place(s.c), "%s gives %v of %d", q.method, l.Span, len(src))
			continue
		}
		if o != nil && o.Kind == sema.ModuleObj {
			continue
		}
		if o != nil && o.Magic { // it, err and the like lead to what brings them
			s.r.skip("the text where it, err and the like lead, which the judge of names looks at", 1)
			continue
		}
		text := strings.TrimPrefix(src[p:e], "@")
		if word != "" && text != word {
			s.r.bad("another name", q.place(s.c), "%s of %s gives %s, which is %q", q.method, word, place(s.c, l.File.Path, l.File.Lines(), p), text)
		} else if text == "" || p > 0 && isWord(src[p-1]) || e < len(src) && isWord(src[e]) || strings.ContainsFunc(text, func(r rune) bool { return r < 0x80 && !isWord(byte(r)) }) {
			s.r.bad("not a name", q.place(s.c), "%s gives %s, which is %q", q.method, place(s.c, l.File.Path, l.File.Lines(), p), text)
		}
	}
}

func isWord(c byte) bool {
	return c == '_' || c >= '0' && c <= '9' || c|0x20 >= 'a' && c|0x20 <= 'z'
}

// names returns where the names of a file are: every word that is not one of the language,
// nor in a comment or in the text of a string.
func names(f *syntax.File) (out []syntax.Span) {
	hidden := make([]bool, len(f.Src))
	mark := func(p, e int, as bool) {
		for i := max(0, p); i < min(e, len(hidden)); i++ {
			hidden[i] = as
		}
	}
	for _, c := range f.Comments() {
		mark(int(c.Pos), int(c.End), true)
	}
	for _, d := range f.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.StringLit:
				mark(n.Pos(), n.End(), true)
				for _, p := range n.Parts {
					mark(p.Pos(), p.End(), false)
				}
			case *syntax.Lit:
				mark(n.Pos(), n.End(), n.Kind == syntax.Rune)
			case *syntax.HashStmt:
				mark(n.Pos(), n.End(), true)
			}
			return true
		})
	}
	words := map[string]bool{}
	for _, w := range syntax.Keywords() {
		words[w] = true
	}
	for i := 0; i < len(f.Src); i++ {
		if hidden[i] || !isWord(f.Src[i]) {
			continue
		}
		from := i
		for i < len(f.Src) && !hidden[i] && isWord(f.Src[i]) {
			i++
		}
		if c := f.Src[from]; c >= '0' && c <= '9' || words[f.Src[from:i]] {
			continue
		}
		out = append(out, syntax.Span{P: int32(from), E: int32(i)})
	}
	return out
}
