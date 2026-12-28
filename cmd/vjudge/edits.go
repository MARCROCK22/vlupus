package main

import (
	"fmt"
	"hash/fnv"
	"os"
	"slices"
	"strings"
	"sync"
	"time"
	"unicode/utf8"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// session-edits types a statement in every function of every file, letter by letter, and
// undoes it. session-breaks does worse things to a function of every file. After each
// change the server has to say what one does that opens that text for the first time.
func init() {
	tracks["session-edits"] = func(c *corpus, r *report) error {
		return typists(c, r, func(src string) int {
			n := strings.Count(src, "\nfn ") + strings.Count(src, "\npub fn ")
			return (1 + n/atOnce(n, src)) * (len(src) + 20_000) / 1000
		}, (*typist).everyFunction)
	}
	tracks["session-breaks"] = func(c *corpus, r *report) error {
		return typists(c, r, func(src string) int { return (len(src) + 20_000) / 1000 }, (*typist).breaks)
	}
}

// typist edits one file, or a part of a long one, in an editor with nothing else open.
type typist struct {
	unit
	e       *editor
	base    *cache.Snapshot // with nothing open
	uri     string
	text    string
	version int32
	first   *expected // about the text that the file was opened with
	was     string    // which is this
}

// change is a stretch of a text that becomes something else.
type change struct {
	from, to int
	text     string
}

// typists lets several of them do this part of the work, each with a server. How much a
// file is, by its text, decides whether it is for one.
func typists(c *corpus, r *report, size func(src string) int, work func(*typist) error) error {
	program, err := build()
	if err != nil {
		return err
	}
	const most = 1500
	sizes := make([]int, len(c.all))
	cache.Parallel(len(c.all), func(i int) {
		src, _ := os.ReadFile(c.all[i])
		sizes[i] = size(string(src))
	})
	var units []unit
	each := map[string]int{}
	for i, path := range c.all {
		parts := sizes[i]/most + 1
		each[path] = sizes[i] / parts
		for part := range parts {
			units = append(units, unit{path, part, parts})
		}
	}
	units = share(c, units, func(u unit) int { return each[u.path] })
	c.files = nil
	for _, u := range units {
		if u.part == 0 {
			c.files = append(c.files, u.path)
		}
	}
	jobs := make(chan unit)
	var wg sync.WaitGroup
	for range 3 {
		wg.Go(func() {
			var e *editor
			all := cache.New(project.Detect("", c.root))
			for u := range jobs {
				if e == nil {
					var err error
					if e, err = start(program, c, r); err != nil {
						r.bad("the server does not start", "", "%v", err)
						continue
					}
				}
				from := time.Now()
				t := &typist{unit: u, e: e, base: all, uri: uriOf(u.path)}
				err := t.begin()
				if err == nil {
					err = work(t)
				}
				if err != nil { // another server goes on with the other files
					e.cmd.Process.Kill()
					e = nil
					r.skip("files, or parts of long ones, after the server stopped", 1)
					continue
				}
				e.close(t.uri)
				if u.part == 0 {
					r.ok("files", 1)
				}
				if took := time.Since(from); took > 4*time.Second {
					fmt.Printf("%v for %s, part %d of %d, %d of work\n", took.Round(time.Second/10), c.rel(u.path), u.part+1, u.parts, each[u.path])
				}
			}
			if e != nil {
				now, peak := e.memory()
				fmt.Printf("memory of a server: %d MB at the end, %d MB at most\n", now, peak)
				e.end()
			}
		})
	}
	for _, u := range units {
		jobs <- u
	}
	close(jobs)
	wg.Wait()
	if b, _ := os.ReadFile("/proc/self/stat"); len(b) > 0 {
		f := strings.Fields(string(b))
		fmt.Printf("the judge worked for %s + %s hundredths of a second\n", f[13], f[14])
	}
	return nil
}

func hash(s string) int {
	h := fnv.New32a()
	h.Write([]byte(s))
	return int(h.Sum32() >> 1)
}

// begin opens the file. Many get the ends of line of Windows, a byte order mark or lose the
// end of the last line, because the code of V has none like that.
func (t *typist) begin() error {
	src := t.base.File(t.path).Text()
	switch hash(t.path) % 6 {
	case 0:
		src = strings.ReplaceAll(strings.ReplaceAll(src, "\r\n", "\n"), "\n", "\r\n")
	case 1:
		src = "\ufeff" + strings.TrimPrefix(src, "\ufeff")
	case 2:
		src = strings.TrimRight(src, "\r\n")
	}
	attempt(func() any { return t.base.Check(t.path) }) // which reads what it needs once
	t.text, t.was, t.version = src, src, 1
	t.e.after = ""
	t.e.open(t.uri, src, 1)
	t.first = t.now()
	return t.check(nil)
}

// now returns what a server says that begins with the present text.
func (t *typist) now() *expected {
	if t.first != nil && t.text == t.was {
		return t.first
	}
	return &expected{
		snap: t.base.WithOpen(t.path, t.text, t.version), roots: []string{t.e.c.root}, open: map[string]int32{t.path: t.version},
	}
}

// edit makes some changes at once, which come in order. The editor tells the last one first
// or, every other time, begins at the top, when each moves the places of the next ones.
func (t *typist) edit(changes ...change) {
	type m = map[string]any
	before := newPage(t.text)
	var b strings.Builder
	at := 0
	var starts []int // of each in the new text
	for _, c := range changes {
		b.WriteString(t.text[at:c.from])
		starts = append(starts, b.Len())
		b.WriteString(c.text)
		at = c.to
	}
	b.WriteString(t.text[at:])
	after := newPage(b.String())
	list := []m{}
	for i, c := range changes {
		where := before.span(syntax.Span{P: int32(c.from), E: int32(c.to)})
		if t.version%2 == 0 {
			// What is above is as in the new text already, and what goes away is not gone.
			start := after.position(starts[i])
			end := newPage(t.text[c.from:c.to]).position(c.to - c.from)
			if end.Line == 0 {
				end.Character += start.Character
			}
			end.Line += start.Line
			where = lsp.Range{Start: start, End: end}
		}
		list = append(list, m{"range": where, "text": c.text})
	}
	if t.version%2 != 0 {
		slices.Reverse(list)
	}
	t.text = after.src
	t.version++
	t.e.tell("textDocument/didChange", m{"textDocument": m{"uri": t.uri, "version": t.version}, "contentChanges": list})
}

// check looks at what the server says about the present text, and at some places of it.
func (t *typist) check(places []int) error {
	a := t.now()
	page := newPage(t.text)
	type question struct {
		*asked
		want func(*asked) any
	}
	var all []question
	at := func(method string, off int, want func(*asked) any) {
		p := encode(lsp.TextDocumentPositionParams{TextDocument: lsp.TextDocumentIdentifier{URI: t.uri}, Position: page.position(off)})
		all = append(all, question{t.e.ask("textDocument/"+method, p), want})
	}
	for _, off := range places {
		// No position is inside of a character, nor in the end of a line.
		for off > 0 && off < len(t.text) && (!utf8.RuneStart(t.text[off]) || t.text[off-1:off+1] == "\r\n") {
			off--
		}
		at("completion", off, func(q *asked) any { return a.completion(t.path, off, listNumber(q.result)) })
		at("hover", off, func(*asked) any { return a.hover(t.path, off) })
		at("signatureHelp", off, func(*asked) any { return a.signature(t.path, off) })
	}
	doc := encode(lsp.DocumentParams{TextDocument: lsp.TextDocumentIdentifier{URI: t.uri}})
	all = append(all,
		question{t.e.ask("textDocument/semanticTokens/full", doc), func(*asked) any { return a.tokens(t.path) }},
		question{t.e.ask("textDocument/documentSymbol", doc), func(*asked) any { return a.symbols(t.path) }},
	)
	t.e.flush()
	want := attempt(func() any { return a.problems(t.path) }) // and with it all of the file is checked
	got, err := t.e.problems(t.uri, t.version)
	if err != nil {
		return err
	}
	t.e.compare("diagnostics", t.e.c.rel(t.path), encode(got), want)
	t.e.r.ok("texts", 1)
	for _, q := range all {
		if err := t.e.wait(q.asked); err != nil {
			return err
		}
		t.e.judge(q.asked, func() any { return q.want(q.asked) })
	}
	return nil
}

// functions returns those with a body.
func functions(src string) (out []*syntax.FnDecl) {
	for _, d := range syntax.Parse(src).Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			d, ok := n.(*syntax.FnDecl)
			if ok && d.Body != nil && d.Body.RBrace > 0 {
				out = append(out, d)
			}
			return !ok
		})
	}
	return out
}

// statements are typed in functions. NAME is one that the function knows.
var statements = []string{
	"zz := NAME.len", "println(NAME)", "if NAME == 1 {\n}", "NAME.str()", "s9 := 'é𝕍 ${NAME}'", "for x9 in NAME {\nx9.a\n}", "zz := [NAME, NAME]", "NAME = NAME", "// NAME é", "return NAME", "os.join_path(NAME, 'a')", "mut m9 := map[string]int{}",
}

// typing is a statement that is being written.
type typing struct {
	at    int      // where, in the text as it was
	near  int      // a name that comes after it, or the end of the function
	keys  []string // what each key adds
	typed string
}

// typingIn chooses where to write in a function, and what.
func typingIn(src string, d *syntax.FnDecl, n int) *typing {
	open, end := int(d.Body.P)+1, int(d.Body.RBrace)
	t := &typing{at: open, near: end}
	if list := d.Body.Stmts; len(list) > 0 {
		s := list[n%len(list)]
		t.near = s.Pos()
		if i := strings.LastIndexByte(src[open:s.Pos()], '\n'); i >= 0 { // the end of the line above
			t.at = open + i
			if t.at > open && src[t.at-1] == '\r' {
				t.at--
			}
		}
	}
	names := []string{"os"}
	add := func(id *syntax.Ident) {
		if id != nil && id.Name != "" {
			names = append(names, id.Name)
		}
	}
	if d.Receiver != nil {
		add(d.Receiver.Name)
	}
	for _, p := range d.Params {
		add(p.Name)
	}
	for _, s := range d.Body.Stmts {
		if s, ok := s.(*syntax.DefineStmt); ok && s.Pos() < t.at {
			for _, v := range s.Vars {
				add(v.Name)
			}
		}
	}
	line := "\n\t"
	if strings.Contains(src, "\r\n") {
		line = "\r\n\t"
	}
	t.keys = []string{line}
	for _, c := range strings.ReplaceAll(statements[n%len(statements)], "NAME", names[(n/len(statements)+len(names)-1)%len(names)]) {
		if c == '\n' {
			t.keys = append(t.keys, line)
		} else {
			t.keys = append(t.keys, string(c))
		}
	}
	return t
}

// everyFunction types in all the functions of the file: first in one alone, and then in
// several at once, as with many cursors, because after each key the judge reads the whole
// file again. All of it is compared, so a fault in any of them shows.
func (t *typist) everyFunction() error {
	list := functions(t.text)
	if len(list) == 0 {
		t.e.r.skip("files without functions", 1)
		return nil
	}
	seed := hash(t.path)
	alone := seed % len(list)
	groups := [][]*syntax.FnDecl{{list[alone]}}
	list = slices.Delete(list, alone, alone+1)
	groups = slices.AppendSeq(groups, slices.Chunk(list, atOnce(len(list), t.text)))
	for i, group := range groups {
		if i%t.parts != t.part {
			continue
		}
		if err := t.typeIn(group, seed+i, (seed+i)%4 == 0); err != nil {
			return err
		}
	}
	return nil
}

// atOnce is in how many of the functions of a text to type at the same time.
func atOnce(functions int, src string) int { return min(max(8, functions*len(src)>>20), 40) }

func (t *typist) typeIn(list []*syntax.FnDecl, seed int, slowly bool) error {
	var all []*typing
	for i, d := range list {
		all = append(all, typingIn(t.text, d, seed+i))
	}
	if err := t.write(all, slowly); err != nil {
		return err
	}
	t.e.r.ok("functions that were edited", len(all))
	return nil
}

// write types the statements a key at a time, and undoes them, at once or as they came.
func (t *typist) write(all []*typing, slowly bool) error {
	// each lets one key change the texts, and tells the server.
	each := func(key func(w *typing) (del int, add string)) (bool, error) {
		var changes []change
		var places []int
		was, now := 0, 0 // how much what is above has grown
		for _, w := range all {
			del, add := key(w)
			end := w.at + was + len(w.typed)
			if del > 0 || add != "" {
				changes = append(changes, change{end - del, end, add})
			}
			was += len(w.typed)
			w.typed = w.typed[:len(w.typed)-del] + add
			places = append(places, w.at+now+len(w.typed), w.near+now+len(w.typed))
			now += len(w.typed)
		}
		if len(changes) == 0 {
			return false, nil
		}
		t.e.after = fmt.Sprintf("in version %d, after %q at %s and %d more", t.version+1, all[0].typed, place(t.e.c, t.path, cache.NewFile(t.path, t.was).Lines(), all[0].at), len(all)-1)
		t.edit(changes...)
		return true, t.check(places)
	}
	for n := 0; ; n++ {
		more, err := each(func(w *typing) (int, string) {
			if n < len(w.keys) {
				return 0, w.keys[n]
			}
			return 0, ""
		})
		if err != nil {
			return err
		} else if !more {
			break
		}
	}
	for {
		more, err := each(func(w *typing) (int, string) {
			if !slowly {
				return len(w.typed), ""
			}
			if strings.HasSuffix(w.typed, "\r\n") {
				return 2, ""
			}
			_, size := utf8.DecodeLastRuneInString(w.typed)
			return size, ""
		})
		if err != nil || !more {
			return err
		}
	}
}

// breaks does to a function of the file what people do when they move code around or are
// in the middle of something, and undoes each.
func (t *typist) breaks() error {
	list := functions(t.text)
	if len(list) == 0 {
		t.e.r.skip("files without functions", 1)
		return nil
	}
	n := hash(t.path)
	d := list[n%len(list)]
	src := t.text
	p, e := d.Pos(), d.End()
	open, end := int(d.Body.P), int(d.Body.RBrace)
	at := typingIn(src, d, n).at
	name := change{p, p, "x"}
	if d.Name != nil {
		name.from, name.to = d.Name.End(), d.Name.End()
	}
	kinds := []struct {
		what string
		change
	}{
		{"a function is cut", change{p, e, ""}},
		{"a function is pasted twice", change{e, e, "\n\n" + src[p:e]}},
		{"a function is pasted at the end", change{len(src), len(src), "\n" + src[p:e]}},
		{"another name", name},
		{"no opening brace", change{open, open + 1, ""}},
		{"no closing brace", change{end, end + 1, ""}},
		{"a closing brace", change{at, at, "\n}"}},
		{"an opening brace", change{at, at, "\nif {"}},
		{"a string without an end", change{at, at, "\n\tx := 'é"}},
		{"another string without an end", change{at, at, "\n\tx := \"${"}},
		{"a comment without an end", change{at, at, "\n/* 𝕍"}},
		{"the end of a comment", change{at, at, "\n*/"}},
		{"a parenthesis", change{at, at, "\n\tprintln(("}},
		{"a lone return", change{at, at, "\r"}},
		{"another function inside", change{at, at, "\n}\n\nfn born9() {\n"}},
		{"the rest of the file is gone", change{at, len(src), ""}},
		{"what is above is gone", change{0, at, ""}},
	}
	for _, d := range syntax.Parse(src).Decls {
		switch d.(type) {
		case *syntax.ModuleDecl, *syntax.ImportDecl:
			kinds = append(kinds, struct {
				what string
				change
			}{"no module or import", change{d.Pos(), d.End(), ""}})
		}
	}
	kinds = kinds[:min(len(kinds), 20)]
	near := func(off int) (places []int) { // names around a place, and some far from it
		for i, at := range []int{off, off - 60, off + 60, 0, len(t.text) / 2} {
			at = max(0, min(at, len(t.text)))
			for i > 0 && at < len(t.text) && !isWord(t.text[at]) {
				at++
			}
			places = append(places, at)
		}
		return places
	}
	for _, k := range kinds {
		t.e.after = fmt.Sprintf("in version %d, after %s in %s", t.version+1, k.what, place(t.e.c, t.path, cache.NewFile(t.path, src).Lines(), k.from))
		t.edit(k.change)
		if err := t.check(near(k.from + len(k.text))); err != nil {
			return err
		}
		t.edit(change{k.from, k.from + len(k.text), src[k.from:k.to]})
		if err := t.check(near(k.from)); err != nil {
			return err
		}
	}
	return nil
}
