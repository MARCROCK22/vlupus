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

	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// realProject opens a session on a file of a real project: $PROJECT/$FILE, with the V in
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
	c.wait("the first diagnostics", func() bool { _, ok := c.diags[c.uri(name)]; return ok })
	return c, name
}

// body finds a line in the body of a function, near the middle of a text.
func body(src string) lsp.Position {
	at := strings.Index(src[len(src)/2:], "\nfn ") + len(src)/2 + 1
	at += strings.Index(src[at:], "{\n") + 2
	line, _ := text.NewLines(src).Position(at)
	return lsp.Position{Line: line}
}

// question is a place of the file to ask about.
type question struct {
	Name string
	Pos  lsp.Position
}

// questions has those of bench/, that $QUESTIONS names.
func questions(t testing.TB) (all struct{ Targets, Refs []question }, ok bool) {
	raw, err := os.ReadFile(os.Getenv("QUESTIONS"))
	if err != nil {
		return all, false
	}
	if err := json.Unmarshal(raw, &all); err != nil {
		t.Fatal(err)
	}
	return all, true
}

func (c *client) replace(name string, r lsp.Range, new string) {
	c.version++
	c.notify("textDocument/didChange", map[string]any{
		"textDocument":   map[string]any{"uri": c.uri(name), "version": c.version},
		"contentChanges": []any{map[string]any{"range": r, "text": new}},
	})
}

func BenchmarkSession(b *testing.B) {
	c, name := realProject(b)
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
	if all, ok := questions(b); ok {
		each := func(method string, list []question) func(*testing.B) {
			return func(b *testing.B) {
				for b.Loop() {
					for _, q := range list {
						c.call(method, map[string]any{
							"textDocument": doc, "position": q.Pos,
							"context": map[string]any{"includeDeclaration": true},
						}, nil)
					}
				}
				b.ReportMetric(float64(b.Elapsed().Microseconds())/float64(b.N*len(list)), "us/answer")
			}
		}
		b.Run("Hover", each("textDocument/hover", all.Targets))
		b.Run("Definition", each("textDocument/definition", all.Targets))
		b.Run("References", each("textDocument/references", all.Refs))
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

// BenchmarkOpen measures how long the first diagnostics of a session take.
func BenchmarkOpen(b *testing.B) {
	for range b.N {
		start := time.Now()
		realProject(b)
		b.ReportMetric(float64(time.Since(start).Microseconds())/1000, "ms/open")
	}
}

// TestStages tells how much memory a session takes as it goes on, and how long the first
// answers about the whole project do. It leaves a profile of the heap of each stage.
func TestStages(t *testing.T) {
	c, name := realProject(t)
	all, ok := questions(t)
	if !ok {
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
	time.Sleep(3 * time.Second) // for what is done when there is nothing else to do
	stage("idle")
	var took []time.Duration
	for _, q := range all.Refs {
		took = append(took, ask("textDocument/references", map[string]any{
			"textDocument": map[string]any{"uri": c.uri(name)}, "position": q.Pos, "context": map[string]any{"includeDeclaration": true},
		}))
	}
	stage("references", took...)
	took = nil
	for _, q := range all.Refs {
		took = append(took, ask("workspace/symbol", map[string]any{"query": q.Name}))
	}
	stage("symbols", took...)
}
