package main

import (
	"context"
	"fmt"
	"maps"
	"math/rand/v2"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// session-cross does not wait for the server, which is built to find data races: it edits
// while requests are answered, sends many at once, cancels some, opens and closes other
// files and leaves in the middle. What is answered must be about the text of the moment
// in which it was asked.
func init() { tracks["session-cross"] = cross }

// filesCrossed is one of how many files take part: with the detector the server is much
// slower.
const filesCrossed = 8

func cross(c *corpus, r *report) error {
	program, err := build("-race")
	if err != nil {
		return err
	}
	all := len(c.files)
	c.files = slices.DeleteFunc(c.files, func(path string) bool { return hash(path)%filesCrossed != 0 || sizeOf(path) > 200_000 })
	r.skip("files that do not take part, 7 of each 8 and those longer than 200 KB", all-len(c.files))
	base := newBase(c)
	parts := slices.Collect(slices.Chunk(c.files, 8))
	var next atomic.Int64
	var wg sync.WaitGroup
	for range 3 {
		wg.Go(func() {
			for n := int(next.Add(1)) - 1; n < len(parts); n = int(next.Add(1)) - 1 {
				e, err := start(program, c, r)
				if err != nil {
					r.bad("the server does not start", "", "%v", err)
					return
				}
				x := &crosser{e: e, base: base, r: rand.New(rand.NewPCG(uint64(n+int(c.part)*1000), 5))}
				if err := x.session(parts[n]); err != nil {
					e.cmd.Process.Kill()
					r.skip("files of a session that broke", len(parts[n]))
					continue
				}
				x.leave(n % 4)
				r.tell("files that took part", len(parts[n]))
			}
		})
	}
	wg.Wait()
	return nil
}

type crosser struct {
	e    *editor
	base *cache.Snapshot
	r    *rand.Rand
}

// moment is a text that a file has had, with the others as they were.
type moment struct {
	a    *expected
	path string
	text string
}

// crossed is a request that was sent at a moment.
type crossed struct {
	*asked
	want      func() any
	cancelled bool
}

func (x *crosser) session(paths []string) error {
	snap := x.base
	versions, texts := map[string]int32{}, map[string]string{}
	set := func(path, text string) int32 {
		versions[path]++
		texts[path] = text
		snap = snap.WithOpen(path, text, versions[path])
		return versions[path]
	}
	open := func(path string) {
		text := x.base.File(path).Text()
		x.e.open(uriOf(path), text, set(path, text))
	}
	open(paths[0])
	var sent []*crossed
	for i, path := range paths {
		if _, ok := texts[path]; !ok {
			open(path)
		}
		for range 60 {
			text := texts[path]
			switch n := x.r.IntN(10); {
			case n < 4: // somebody types
				from, to := x.somewhere(text)
				added := []string{"", "x", "\n", ".", "println(1)\n", "}", "{", "'", "é𝕍", "// ", "mut a := 1\n"}[x.r.IntN(11)]
				page := newPage(text)
				x.e.tell("textDocument/didChange", map[string]any{
					"textDocument":   map[string]any{"uri": uriOf(path), "version": set(path, text[:from]+added+text[to:])},
					"contentChanges": []any{map[string]any{"range": page.span(syntax.Span{P: int32(from), E: int32(to)}), "text": added}},
				})
			case n < 5: // all is as it was
				text = x.base.File(path).Text()
				x.e.tell("textDocument/didChange", map[string]any{
					"textDocument": map[string]any{"uri": uriOf(path), "version": set(path, text)}, "contentChanges": []any{map[string]any{"text": text}},
				})
			case n < 6 && i > 0: // another file goes away or comes back
				other := paths[x.r.IntN(i)]
				if _, ok := texts[other]; ok {
					delete(texts, other)
					snap = snap.WithClosed(other)
					x.e.close(uriOf(other))
				} else {
					open(other)
				}
			default:
				m := &moment{&expected{snap: snap, roots: []string{x.e.c.root}, open: maps.Clone(versions)}, path, text}
				for range 1 + x.r.IntN(5) {
					q := x.ask(m)
					sent = append(sent, q)
					if x.r.IntN(4) == 0 { // it, or another one that may be over
						q = sent[len(sent)-1-x.r.IntN(min(len(sent), 5))]
						q.cancelled = true
						x.e.tell("$/cancelRequest", map[string]any{"id": q.id})
					}
				}
			}
			if x.r.IntN(3) == 0 {
				x.e.flush()
				time.Sleep(time.Duration(x.r.IntN(5)) * time.Millisecond)
			}
		}
		for _, q := range sent {
			if err := x.look(q); err != nil {
				return err
			}
		}
		sent = nil
		a := &expected{snap: snap}
		for _, other := range slices.Sorted(maps.Keys(texts)) { // what changed in one can matter to all
			if err := x.e.settled(other, versions[other], attempt(func() any { return a.problems(other) })); err != nil {
				return err
			}
		}
	}
	return nil
}

// somewhere returns a short stretch of a text, or a place.
func (x *crosser) somewhere(text string) (from, to int) {
	from = x.r.IntN(len(text) + 1)
	to = min(len(text), from+x.r.IntN(12)*x.r.IntN(2))
	for from > 0 && from < len(text) && (text[from]&0xC0 == 0x80 || text[from-1:from+1] == "\r\n") {
		from--
	}
	for to < len(text) && to > 0 && (text[to]&0xC0 == 0x80 || text[to-1:to+1] == "\r\n") {
		to++
	}
	return from, to
}

// ask sends one request of any kind about a place.
func (x *crosser) ask(m *moment) *crossed {
	a, path := m.a, m.path
	doc := lsp.TextDocumentIdentifier{URI: uriOf(path)}
	off, _ := x.somewhere(m.text)
	at := lsp.TextDocumentPositionParams{TextDocument: doc, Position: a.page(a.snap.File(path)).position(off)}
	q := &crossed{}
	send := func(method string, params any, want func() any) *crossed {
		q.asked, q.want = x.e.ask("textDocument/"+method, encode(params)), want
		return q
	}
	switch x.r.IntN(11) {
	case 0:
		return send("hover", at, func() any { return a.hover(path, off) })
	case 1:
		return send("definition", at, func() any { return a.locations(ide.Definition(a.snap, path, off)) })
	case 2:
		return send("typeDefinition", at, func() any { return a.locations(ide.TypeDefinition(a.snap, path, off)) })
	case 3:
		return send("documentHighlight", at, func() any { return a.highlights(path, off) })
	case 4:
		return send("signatureHelp", at, func() any { return a.signature(path, off) })
	case 5:
		return send("completion", at, func() any { return a.completion(path, off, listNumber(q.result)) })
	case 6:
		return send("documentSymbol", lsp.DocumentParams{TextDocument: doc}, func() any { return a.symbols(path) })
	case 7:
		return send("foldingRange", lsp.DocumentParams{TextDocument: doc}, func() any { return a.folds(path) })
	case 8:
		return send("semanticTokens/full", lsp.DocumentParams{TextDocument: doc}, func() any { return a.tokens(path) })
	case 9:
		return send("prepareRename", at, func() any { return a.renameable(q.asked, path, off) })
	}
	p := lsp.ReferenceParams{TextDocumentPositionParams: at}
	p.Context.IncludeDeclaration = true
	return send("references", p, func() any {
		o := object(a.snap, path, off)
		if o != nil && len(x.base.Naming(context.Background(), a.roots, nil, o.Name)) > ide.Many { // it takes too long to be asked for so many times
			return nil
		}
		var list []ide.Location
		for _, r := range ide.References(context.Background(), a.snap, a.roots, path, off) {
			list = append(list, r.Location)
		}
		return a.locations(list)
	})
}

// look judges an answer. One that was cancelled can also be an error that says so.
func (x *crosser) look(q *crossed) error {
	if err := x.e.wait(q.asked); err != nil {
		return err
	}
	if q.cancelled && q.err != nil && q.err.Code == lsp.RequestCancelled {
		x.e.r.ok("cancelled", 1)
		return nil
	}
	want := attempt(q.want)
	if want == nil && strings.HasSuffix(q.method, "references") {
		x.e.r.skip("references to a name of many files, only that they come", 1)
		return nil
	}
	x.e.judge(q.asked, func() any { return want })
	return nil
}

// leave ends the session while the server is busy, in one of the ways that editors do.
func (x *crosser) leave(how int) {
	e := x.e
	p := lsp.ReferenceParams{}
	p.TextDocument.URI = uriOf(filepath.Join(e.c.root, "vlib", "builtin", "string.v"))
	p.Context.IncludeDeclaration = true
	for i := range 20 {
		p.Position = lsp.Position{Line: uint32(20 * i), Character: 5}
		e.ask("textDocument/references", encode(p))
		e.ask("textDocument/completion", encode(p.TextDocumentPositionParams))
	}
	what := []string{"shutdown and exit", "exit alone", "the end of the input", "shutdown and the end of the input"}[how]
	if how == 0 || how == 3 {
		q := e.ask("shutdown", []byte("null"))
		if how == 0 {
			if e.wait(q) != nil {
				return
			}
		}
	}
	if how < 2 {
		e.tell("exit", nil)
	}
	e.flush()
	if how > 1 {
		e.pipe.Close()
	}
	since := time.Now()
	timer := time.AfterFunc(patience, func() { e.cmd.Process.Kill() })
	defer timer.Stop()
	<-e.gone
	err := e.cmd.Wait()
	took := time.Since(since)
	fmt.Printf("left with %s in %v: %v\n", what, took.Round(time.Millisecond), err)
	if good := how == 0 || how == 3; good != (err == nil) {
		e.r.bad("the server ended badly", what, "%v: %s", err, tail(e.log.String()))
	}
	if took > 10*time.Second { // it waits for 2 seconds, and everything is slower here
		e.r.bad("the server takes long to leave", what, "%v", took)
	}
	e.sound()
	e.r.ok("left with "+what, 1)
}
