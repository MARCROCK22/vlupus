package main

import (
	"encoding/json"
	"fmt"
	"io"
	"log"
	"net/url"
	"path/filepath"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/server"
)

// session is an editor with the server.
type session struct {
	conn    *lsp.Conn
	mu      sync.Mutex
	last    int
	waiting map[string]chan *lsp.Message
}

// newSession opens a folder.
func newSession(root string, options map[string]any) (*session, error) {
	fromServer, toClient := io.Pipe()
	fromClient, toServer := io.Pipe()
	s := &session{conn: lsp.NewConn(fromServer, toServer), waiting: map[string]chan *lsp.Message{}}
	go server.New(lsp.NewConn(fromClient, toClient), log.Default(), "judge", server.Options{VRoot: root}).Run()
	go s.read()
	err := s.ask("initialize", map[string]any{
		"rootUri": uriOf(root), "initializationOptions": options, "capabilities": map[string]any{
			"textDocument": map[string]any{"documentSymbol": map[string]any{"hierarchicalDocumentSymbolSupport": true}},
		},
	}, nil)
	if err == nil {
		err = s.conn.Notify("initialized", map[string]any{})
	}
	return s, err
}

func (s *session) read() {
	for {
		m, err := s.conn.Read()
		if err != nil {
			panic(err)
		}
		if m.IsRequest() {
			go s.conn.Reply(m.ID, nil, nil)
		} else if m.Method == "" {
			s.mu.Lock()
			answer := s.waiting[string(m.ID)]
			delete(s.waiting, string(m.ID))
			s.mu.Unlock()
			answer <- m
		}
	}
}

// ask sends a request and waits for the result.
func (s *session) ask(method string, params, result any) error {
	answer := make(chan *lsp.Message, 1)
	s.mu.Lock()
	s.last++
	id := fmt.Sprint(s.last)
	s.waiting[`"`+id+`"`] = answer
	s.mu.Unlock()
	if err := s.conn.Request(id, method, params); err != nil {
		return err
	}
	m := <-answer
	if m.Error != nil {
		return m.Error
	}
	if result == nil {
		return nil
	}
	return json.Unmarshal(m.Result, result)
}

// about asks something about a whole file.
func (s *session) about(method, path string, result any) error {
	return s.ask(method, lsp.DocumentParams{TextDocument: lsp.TextDocumentIdentifier{URI: uriOf(path)}}, result)
}

func uriOf(path string) string {
	return (&url.URL{Scheme: "file", Path: filepath.ToSlash(path)}).String()
}
