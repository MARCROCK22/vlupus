package server

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log"
	"strings"
	"testing"
	"time"

	"github.com/MARCROCK22/vlupus/internal/lsp"
)

// TestSlowAnswer checks that nothing waits for the answer to an earlier request, even
// if the server took it for a quick one.
func TestSlowAnswer(t *testing.T) {
	const method = "test/slow"
	defer delete(handlers, method)
	defer delete(quick, method)
	for _, how := range []string{"known to be slow", "found to be slow", "taken for quick"} {
		quick[method] = how != "known to be slow"
		handlers[method] = func(c *call, _ json.RawMessage) (any, error) {
			if how == "found to be slow" && c.slow() {
				return "unfinished", nil
			}
			<-c.ctx.Done()
			return "late", nil
		}
		t.Run(how, func(t *testing.T) {
			c := start(t, demo, nil)
			c.open("main.v")
			for i := range 5 {
				c.conn.Request(fmt.Sprintf("s%d", i), method, nil)
			}
			c.edit("main.v", "cfg.sizes << 3", "cfg.sizes << nope")
			c.problems("main.v", "28: undefined name `nope`")
			c.call("textDocument/hover", c.at("main.v", "area|_of(cfg"), nil)
			for i := range 5 {
				id := fmt.Sprintf("s%d", i)
				c.notify("$/cancelRequest", map[string]any{"id": id})
				var e *lsp.Error
				if err := c.answer(id, method, nil); !errors.As(err, &e) || e.Code != lsp.RequestCancelled {
					t.Errorf("%s ended with %v", id, err)
				}
			}
		})
	}
}

// TestWithin checks that what is looked for until a limit neither delays the answer, even if
// it does not notice that its time is over, nor ends the session if it fails.
func TestWithin(t *testing.T) {
	const method = "test/within"
	logged := &strings.Builder{}
	s := New(nil, log.New(logged, "", 0), "test", Options{})
	refused := errors.New("refused")
	goOn := make(chan struct{})
	for _, tt := range []struct {
		name  string
		limit time.Duration
		look  func(context.Context) (any, error)
		want  any
		err   error
	}{
		{"found", time.Hour, func(context.Context) (any, error) { return "found", nil }, "found", nil},
		{"refused", time.Hour, func(context.Context) (any, error) { return nil, refused }, nil, refused},
		{"goes on", time.Millisecond, func(context.Context) (any, error) { <-goOn; return "late", nil }, "early", nil},
		{"fails", time.Millisecond, func(context.Context) (any, error) { panic("a bug") }, "early", nil},
	} {
		c := &call{s: s, m: &lsp.Message{Method: method}, ctx: t.Context()}
		if got, err := c.within(tt.limit, "early", tt.look); got != tt.want || err != tt.err {
			t.Errorf("%s: got %v, %v", tt.name, got, err)
		}
	}
	close(goOn)
	s.wg.Wait()
	if !strings.Contains(logged.String(), "panic in "+method+": a bug") {
		t.Errorf("the log has %q", logged)
	}
}

// gate is an editor that reads only while it is open.
type gate chan struct{}

func (g gate) Write(b []byte) (int, error) {
	<-g
	return len(b), nil
}

// TestDeafEditor checks that the server reads on while the editor does not.
func TestDeafEditor(t *testing.T) {
	for _, method := range []string{"textDocument/hover", "textDocument/unheard"} {
		t.Run(method, func(t *testing.T) { deafEditor(t, method) })
	}
}

func deafEditor(t *testing.T, method string) {
	fromClient, toServer := io.Pipe()
	editor := lsp.NewConn(strings.NewReader(""), toServer)
	open := make(gate)
	s := New(lsp.NewConn(fromClient, open), log.New(io.Discard, "", 0), "test", Options{})
	done := make(chan error, 1)
	go func() { done <- s.Run() }()
	editor.Request("1", "initialize", map[string]any{})
	open <- struct{}{}
	sent := make(chan struct{})
	go func() {
		p := lsp.TextDocumentPositionParams{TextDocument: lsp.TextDocumentIdentifier{URI: "untitled:a"}}
		for i := range 5 { // what is written to a pipe has been read
			editor.Request(fmt.Sprint(i+2), method, p)
			editor.Notify("$/cancelRequest", map[string]any{"id": "0"})
		}
		close(sent)
	}()
	select {
	case <-sent:
	case <-time.After(patience):
		t.Fatal("the server stopped reading")
	}
	close(open)
	toServer.Close()
	if err := <-done; err != ErrNoShutdown {
		t.Errorf("the session ended with %v", err)
	}
}

// TestTurn checks that the clock takes the turn from a slow answer, and that it stops
// when there is nothing to watch.
func TestTurn(t *testing.T) {
	// Who reads finds that the editor has left.
	s := New(lsp.NewConn(strings.NewReader(""), io.Discard), log.New(io.Discard, "", 0), "test", Options{})
	for range 3 {
		n := s.begin()
		select {
		case <-s.ended:
		case <-time.After(patience):
			t.Fatal("nobody took the turn")
		}
		if s.end(n) {
			t.Fatal("two goroutines have the turn")
		}
		for end := time.Now().Add(patience); s.turn.ticking.Load(); time.Sleep(tick) {
			if time.Now().After(end) {
				t.Fatal("the clock goes on for nothing")
			}
		}
	}
}
