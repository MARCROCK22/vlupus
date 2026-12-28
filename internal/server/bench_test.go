package server

import (
	"encoding/json"
	"fmt"
	"io"
	"log"
	"os"
	"path/filepath"
	"runtime"
	"runtime/pprof"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// realProject begins a session on a file of a real project: $PROJECT/$FILE, with the V in
// $VROOT. These benchmarks are for finding out where the time goes.
func realProject(b testing.TB) (c *client, name string) {
	dir, name, vroot := os.Getenv("PROJECT"), os.Getenv("FILE"), os.Getenv("VROOT")
	if dir == "" || name == "" || vroot == "" {
		b.Skip("PROJECT, FILE and VROOT are not set")
	}
	fromServer, toClient := io.Pipe()
	fromClient, toServer := io.Pipe()
	c = &client{
		t: b, dir: dir, conn: lsp.NewConn(fromServer, toServer), out: toServer, done: make(chan error, 1),
		answers: map[string]*lsp.Message{}, diags: map[string]lsp.PublishDiagnosticsParams{}, texts: map[string]string{},
	}
	c.cond = sync.NewCond(&c.mu)
	b.Setenv("VMODULES", filepath.Join(b.TempDir(), "no_modules"))
	s := New(lsp.NewConn(fromClient, toClient), log.New(io.Discard, "", 0), "test", Options{VRoot: vroot})
	go func() {
		err := s.Run()
		toClient.Close()
		c.done <- err
	}()
	go c.read()
	b.Cleanup(func() {
		toServer.Close()
		<-c.done
	})
	c.call("initialize", map[string]any{
		"rootUri": uriOf(dir), "capabilities": map[string]any{
			"textDocument": map[string]any{
				"completion":     map[string]any{"completionItem": map[string]any{"snippetSupport": true}},
				"documentSymbol": map[string]any{"hierarchicalDocumentSymbolSupport": true},
			},
		},
	}, nil)
	c.notify("initialized", map[string]any{})
	c.open(name)
	return c, name
}

// realSession is realProject once everything about the file is known.
func realSession(b *testing.B) (c *client, name string) {
	c, name = realProject(b)
	c.wait("the first diagnostics", func() bool { _, ok := c.diags[c.uri(name)]; return ok })
	return c, name
}

// question is a place of the file to ask about.
type question struct {
	Name string
	Pos  lsp.Position
}

// aWhile is enough for what the server does when there is nothing else to do.
const aWhile = 3 * time.Second

// end closes a session, so that the next one has the machine for itself.
func (c *client) end() {
	c.out.Close()
	c.done <- <-c.done // where the end of the test looks for it too
}

// questions reads those of bench/.
func questions(b testing.TB) (targets, refs []question) {
	var all struct{ Targets, Refs []question }
	if raw, err := os.ReadFile(os.Getenv("QUESTIONS")); err == nil {
		if err := json.Unmarshal(raw, &all); err != nil {
			b.Fatal(err)
		}
	}
	return all.Targets, all.Refs
}

// body finds a line in the body of a function, near the middle of a text.
func body(src string) lsp.Position {
	at := strings.Index(src[len(src)/2:], "\nfn ") + len(src)/2 + 1
	at += strings.Index(src[at:], "{\n") + 2
	line, _ := text.NewLines(src).Position(at)
	return lsp.Position{Line: line}
}

func (c *client) replace(name string, r lsp.Range, new string) {
	c.version++
	c.notify("textDocument/didChange", map[string]any{
		"textDocument":   map[string]any{"uri": c.uri(name), "version": c.version},
		"contentChanges": []any{map[string]any{"range": r, "text": new}},
	})
}

func BenchmarkSession(b *testing.B) {
	c, name := realSession(b)
	time.Sleep(aWhile)
	doc := map[string]any{"uri": c.uri(name)}
	at := body(c.texts[name])
	next := lsp.Position{Line: at.Line + 1}
	// typed writes a line, runs f and deletes the line again.
	typed := func(line string, f func(i int)) func(*testing.B) {
		return func(b *testing.B) {
			for i := range b.N {
				c.replace(name, lsp.Range{Start: at, End: at}, strings.ReplaceAll(line, "N", fmt.Sprint(i)))
				f(i)
				c.replace(name, lsp.Range{Start: at, End: next}, "")
			}
		}
	}
	ask := func(method string, params map[string]any) func(*testing.B) {
		return func(b *testing.B) {
			for b.Loop() {
				c.call(method, params, nil)
			}
		}
	}
	word := map[string]any{"textDocument": doc, "position": lsp.Position{Line: at.Line, Character: 4}}
	if targets, refs := questions(b); len(targets) > 0 {
		each := func(method string, list []question, after uint32) func(*testing.B) {
			return func(b *testing.B) {
				for b.Loop() {
					for _, q := range list {
						c.call(method, map[string]any{
							"textDocument": doc, "position": lsp.Position{Line: q.Pos.Line, Character: q.Pos.Character + after},
							"context": map[string]any{"includeDeclaration": true},
						}, nil)
					}
				}
				b.ReportMetric(float64(b.Elapsed().Microseconds())/float64(b.N*len(list)), "us/answer")
			}
		}
		b.Run("Hover", each("textDocument/hover", targets, 0))
		b.Run("Definition", each("textDocument/definition", targets, 0))
		b.Run("Offers", each("textDocument/completion", targets, 3)) // three letters are written
		b.Run("References", each("textDocument/references", refs, 0))
	}
	b.Run("EditHover", typed("\tzz_N := N\n", func(int) { c.call("textDocument/hover", word, nil) }))
	b.Run("EditComplete", typed("\tpri\n", func(int) { c.call("textDocument/completion", word, nil) }))
	b.Run("EditError", typed("\tzz_undefined_N\n", func(i int) {
		c.wait("the error", func() bool {
			d := c.diags[c.uri(name)].Diagnostics
			return len(d) > 0 && strings.Contains(fmt.Sprint(d), fmt.Sprintf("zz_undefined_%d`", i))
		})
	}))
	b.Run("Complete", func(b *testing.B) {
		c.replace(name, lsp.Range{Start: at, End: at}, "\tpri\n")
		ask("textDocument/completion", word)(b)
		c.replace(name, lsp.Range{Start: at, End: next}, "")
	})
	b.Run("DocumentSymbol", ask("textDocument/documentSymbol", map[string]any{"textDocument": doc}))
	b.Run("SemanticTokens", ask("textDocument/semanticTokens/full", map[string]any{"textDocument": doc}))
	b.Run("WorkspaceSymbol", ask("workspace/symbol", map[string]any{"query": "parse_expr"}))
}

// BenchmarkSymbols measures the symbols of a version of a file that nobody asked for yet.
func BenchmarkSymbols(b *testing.B) {
	src, err := os.ReadFile(filepath.Join(os.Getenv("PROJECT"), os.Getenv("FILE")))
	if err != nil {
		b.Skip("PROJECT and FILE are not set")
	}
	f := cache.NewFile("a.v", string(src))
	f.Unit()
	for b.Loop() {
		lines := text.NewLines(f.Text()).Cursor()
		list := ide.Symbols(f)
		b.SetBytes(int64(len(appendSymbols(make([]byte, 0, sizeOf(list)), &lines, list))))
	}
}

// BenchmarkOpen measures how long the first diagnostics of a session take.
func BenchmarkOpen(b *testing.B) {
	for b.Loop() {
		start := time.Now()
		c, _ := realSession(b)
		b.ReportMetric(float64(time.Since(start).Microseconds())/1000, "ms/open")
		c.end()
	}
}

// TestStages tells how much memory a session takes as it goes on, and how long the first
// answers about the whole project do. It leaves a profile of the heap of each stage.
func TestStages(t *testing.T) {
	c, name := realProject(t)
	_, refs := questions(t)
	if len(refs) == 0 {
		t.Skip("QUESTIONS is not set")
	}
	stage := func(what string, took ...time.Duration) {
		var m runtime.MemStats
		runtime.GC()
		runtime.ReadMemStats(&m)
		status, _ := os.ReadFile("/proc/self/status")
		_, peak, _ := strings.Cut(string(status), "VmHWM:")
		peak, _, _ = strings.Cut(peak, "\n")
		t.Logf("%-10s heap %.1f MB, %d objects, %d collections, peak %s, took %v", what, float64(m.HeapAlloc)/(1<<20), m.HeapObjects, m.NumGC, strings.TrimSpace(peak), took)
		f, err := os.Create(what + ".heap")
		if err != nil {
			t.Fatal(err)
		}
		defer f.Close()
		pprof.WriteHeapProfile(f)
	}
	ask := func(method string, params map[string]any) time.Duration {
		start := time.Now()
		c.call(method, params, nil)
		return time.Since(start).Round(time.Microsecond)
	}
	stage("open")
	time.Sleep(aWhile)
	stage("idle")
	var took []time.Duration
	for _, q := range refs {
		took = append(took, ask("textDocument/references", map[string]any{
			"textDocument": map[string]any{"uri": c.uri(name)}, "position": q.Pos, "context": map[string]any{"includeDeclaration": true},
		}))
	}
	stage("references", took...)
	took = nil
	for _, q := range refs {
		took = append(took, ask("workspace/symbol", map[string]any{"query": q.Name}))
	}
	stage("symbols", took...)
}

// BenchmarkFirst measures how long the first answer of a session takes.
func BenchmarkFirst(b *testing.B) {
	targets, _ := questions(b)
	if len(targets) == 0 {
		b.Skip("QUESTIONS is not set")
	}
	total := time.Duration(0)
	for range b.N {
		start := time.Now()
		c, name := realProject(b)
		c.call("textDocument/definition", map[string]any{"textDocument": map[string]any{"uri": c.uri(name)}, "position": targets[0].Pos}, nil)
		total += time.Since(start)
		c.wait("the first diagnostics", func() bool { _, ok := c.diags[c.uri(name)]; return ok })
		c.end()
	}
	b.ReportMetric(float64(total.Microseconds())/1000/float64(b.N), "ms/first")
}

// BenchmarkFresh measures the completions of a session in which nobody asked for any yet.
func BenchmarkFresh(b *testing.B) {
	targets, _ := questions(b)
	if len(targets) == 0 {
		b.Skip("QUESTIONS is not set")
	}
	total := time.Duration(0)
	for range b.N {
		c, name := realSession(b)
		time.Sleep(100 * time.Millisecond) // an editor does not ask at once either
		start := time.Now()
		for _, q := range targets {
			c.call("textDocument/completion", map[string]any{
				"textDocument": map[string]any{"uri": c.uri(name)}, "position": lsp.Position{Line: q.Pos.Line, Character: q.Pos.Character + 3},
			}, nil)
		}
		total += time.Since(start)
		c.end()
	}
	b.ReportMetric(float64(total.Microseconds())/float64(b.N*len(targets)), "us/answer")
}
