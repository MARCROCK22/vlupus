package main

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"time"
)

type obj = map[string]any

var trace io.Writer // of the problems, to look into them

type Pos struct {
	Line int `json:"line"`
	Char int `json:"character"`
}
type Range struct{ Start, End Pos }
type Diag struct {
	Range    Range
	Severity int
	Message  string
}
type reply struct {
	at     time.Time
	result json.RawMessage
	err    string
}

type client struct {
	cmd   *exec.Cmd
	in    io.WriteCloser
	job   *job
	start time.Time

	mu    sync.Mutex
	id    int
	wait  map[int]chan reply
	diags map[string][]Diag
	when  map[string]time.Time
	bump  chan struct{}
	dead  chan struct{}
	vers  map[string]int
	text  map[string]string
	full  bool // the server wants the whole text after every change
}

func uriOf(path string) string {
	p := filepath.ToSlash(path)
	if p[0] == '/' {
		return "file://" + (&url.URL{Path: p}).EscapedPath()
	}
	if plainURI {
		return "file:///" + p
	}
	return "file:///" + strings.ToLower(p[:1]) + "%3A" + (&url.URL{Path: p[2:]}).EscapedPath() // as VS Code
}

func pathOf(uri string) string {
	u, err := url.Parse(uri)
	if err != nil {
		return uri
	}
	return key(u.Path)
}

// key spells a path in one way, to compare it.
func key(path string) string {
	return strings.ToLower(strings.TrimPrefix(filepath.ToSlash(path), "/"))
}

func start(command []string, dir string, env []string, stderr io.Writer) (*client, error) {
	c := &client{wait: map[int]chan reply{}, diags: map[string][]Diag{}, when: map[string]time.Time{}, bump: make(chan struct{}, 1), dead: make(chan struct{}), vers: map[string]int{}, text: map[string]string{}}
	c.cmd = exec.Command(command[0], command[1:]...)
	c.cmd.Dir, c.cmd.Env, c.cmd.Stderr = dir, env, stderr
	prepare(c.cmd)
	c.in, _ = c.cmd.StdinPipe()
	out, _ := c.cmd.StdoutPipe()
	c.start = now()
	if err := c.cmd.Start(); err != nil {
		return nil, err
	}
	c.job = newJob(c.cmd.Process.Pid)
	go c.read(bufio.NewReaderSize(out, 1<<20))
	return c, nil
}

func (c *client) read(r *bufio.Reader) {
	defer close(c.dead)
	for {
		size := 0
		for {
			line, err := r.ReadString('\n')
			if err != nil {
				return
			}
			line = strings.TrimSpace(line)
			if line == "" {
				if size == 0 {
					continue
				}
				break
			}
			if k, v, ok := strings.Cut(line, ":"); ok && strings.EqualFold(k, "content-length") {
				size, _ = strconv.Atoi(strings.TrimSpace(v))
			}
		}
		body := make([]byte, size)
		if _, err := io.ReadFull(r, body); err != nil {
			return
		}
		got := now()
		var m struct {
			ID     json.RawMessage
			Method string
			Params json.RawMessage
			Result json.RawMessage
			Error  *struct{ Message string }
		}
		if json.Unmarshal(body, &m) != nil {
			continue
		}
		switch {
		case m.Method == "" && len(m.ID) > 0:
			id, _ := strconv.Atoi(strings.Trim(string(m.ID), `"`))
			rep := reply{at: got, result: m.Result}
			if m.Error != nil {
				rep.err = m.Error.Message
			}
			c.mu.Lock()
			ch := c.wait[id]
			delete(c.wait, id)
			c.mu.Unlock()
			if ch != nil {
				ch <- rep
			}
		case m.Method == "textDocument/publishDiagnostics":
			var p struct {
				URI         string
				Diagnostics []Diag
			}
			json.Unmarshal(m.Params, &p)
			c.mu.Lock()
			k := pathOf(p.URI)
			c.diags[k], c.when[k] = p.Diagnostics, got
			if trace != nil {
				fmt.Fprintf(trace, "%v %s %s\n", got.Sub(c.start), filepath.Base(k), m.Params)
			}
			c.mu.Unlock()
			select {
			case c.bump <- struct{}{}:
			default:
			}
		case len(m.ID) > 0: // a request of the server
			var result any
			if m.Method == "workspace/configuration" {
				var p struct{ Items []any }
				json.Unmarshal(m.Params, &p)
				result = make([]any, len(p.Items))
			}
			c.send(obj{"jsonrpc": "2.0", "id": m.ID, "result": result})
		}
	}
}

func (c *client) send(v any) {
	b, _ := json.Marshal(v)
	c.mu.Lock()
	defer c.mu.Unlock()
	fmt.Fprintf(c.in, "Content-Length: %d\r\n\r\n%s", len(b), b)
}

func (c *client) notify(method string, params any) {
	c.send(obj{"jsonrpc": "2.0", "method": method, "params": params})
}

var errDead = errors.New("the server is gone")

// ask returns the answer and how long it took since from.
func (c *client) ask(from time.Time, limit time.Duration, method string, params any) (json.RawMessage, time.Duration, error) {
	ch := make(chan reply, 1)
	c.mu.Lock()
	c.id++
	id := c.id
	c.wait[id] = ch
	c.mu.Unlock()
	if from.IsZero() {
		from = now()
	}
	c.send(obj{"jsonrpc": "2.0", "id": id, "method": method, "params": params})
	select {
	case r := <-ch:
		if r.err != "" {
			return nil, r.at.Sub(from), errors.New(r.err)
		}
		return r.result, r.at.Sub(from), nil
	case <-c.dead:
		return nil, 0, errDead
	case <-time.After(limit):
		c.notify("$/cancelRequest", obj{"id": id})
		return nil, limit, errors.New("timeout")
	}
}

func (c *client) alive() bool {
	select {
	case <-c.dead:
		return false
	default:
		return true
	}
}

func (c *client) initialize(root string) (time.Duration, json.RawMessage, error) {
	kinds := func(a ...string) obj { return obj{"valueSet": a} }
	nums := make([]int, 26)
	for i := range nums {
		nums[i] = i + 1
	}
	res, d, err := c.ask(c.start, 60*time.Second, "initialize", obj{
		"processId": os.Getpid(), "clientInfo": obj{"name": "Visual Studio Code", "version": "1.151.1"},
		"rootPath": root, "rootUri": uriOf(root), "workspaceFolders": []any{obj{"uri": uriOf(root), "name": filepath.Base(root)}},
		"capabilities": obj{
			"workspace": obj{
				"applyEdit": true, "configuration": true, "workspaceFolders": true,
				"didChangeWatchedFiles": obj{"dynamicRegistration": true, "relativePatternSupport": true},
				"symbol":                obj{"symbolKind": obj{"valueSet": nums}}, "workspaceEdit": obj{"documentChanges": true},
			},
			"window": obj{"workDoneProgress": true, "showMessage": obj{}},
			"textDocument": obj{
				"synchronization":    obj{"dynamicRegistration": true, "didSave": true},
				"publishDiagnostics": obj{"relatedInformation": true, "versionSupport": true, "codeDescriptionSupport": true, "dataSupport": true},
				"completion": obj{"contextSupport": true, "completionItem": obj{"snippetSupport": true, "labelDetailsSupport": true, "documentationFormat": []string{"markdown", "plaintext"},
					"resolveSupport": obj{"properties": []string{"documentation", "detail", "additionalTextEdits"}}}, "completionItemKind": obj{"valueSet": nums[:25]}},
				"hover": obj{"contentFormat": []string{"markdown", "plaintext"}}, "definition": obj{"linkSupport": true}, "references": obj{},
				"documentSymbol": obj{"hierarchicalDocumentSymbolSupport": true, "symbolKind": obj{"valueSet": nums}},
				"codeAction":     obj{"codeActionLiteralSupport": obj{"codeActionKind": kinds("quickfix", "refactor", "source")}},
				"semanticTokens": obj{"requests": obj{"full": true, "range": true}, "tokenTypes": []string{"namespace", "type", "struct", "function", "variable", "property", "parameter", "keyword"}, "tokenModifiers": []string{}, "formats": []string{"relative"}},
				"inlayHint":      obj{},
			},
			"general": obj{"positionEncodings": []string{"utf-16"}},
		},
	})
	if err == nil {
		var k struct {
			Capabilities struct{ TextDocumentSync json.RawMessage }
		}
		json.Unmarshal(res, &k)
		var kind int
		var opt struct{ Change int }
		if json.Unmarshal(k.Capabilities.TextDocumentSync, &kind) != nil {
			json.Unmarshal(k.Capabilities.TextDocumentSync, &opt)
			kind = opt.Change
		}
		c.full = kind == 1
		c.notify("initialized", obj{})
	}
	return d, res, err
}

func (c *client) open(path, text string) {
	c.vers[path], c.text[path] = 1, text
	c.notify("textDocument/didOpen", obj{"textDocument": obj{"uri": uriOf(path), "languageId": "v", "version": 1, "text": text}})
}

func (c *client) change(path string, from, to Pos, text string) time.Time {
	c.vers[path]++
	old := c.text[path]
	c.text[path] = old[:offset(old, from)] + text + old[offset(old, to):]
	edit := obj{"range": obj{"start": from, "end": to}, "text": text}
	if c.full {
		edit = obj{"text": c.text[path]}
	}
	t := now()
	c.notify("textDocument/didChange", obj{"textDocument": obj{"uri": uriOf(path), "version": c.vers[path]}, "contentChanges": []any{edit}})
	return t
}

// diag waits until ok accepts the problems of a file published after t.
func (c *client) diag(path string, t time.Time, limit time.Duration, ok func([]Diag) bool) (time.Duration, bool) {
	k := pathOf(uriOf(path))
	end := time.After(limit)
	for {
		c.mu.Lock()
		list, at := c.diags[k], c.when[k]
		c.mu.Unlock()
		if at.After(t) && ok(list) {
			return at.Sub(t), true
		}
		select {
		case <-c.bump:
		case <-c.dead:
			return 0, false
		case <-end:
			return limit, false
		}
	}
}

// settle waits until the server has nothing to do.
func (c *client) settle(limit time.Duration) time.Duration {
	begin := now()
	last, _ := c.job.cpu()
	quiet := 0
	for since(begin) < limit && c.alive() {
		time.Sleep(250 * time.Millisecond)
		cur, _ := c.job.cpu()
		if cur-last < 8*time.Millisecond {
			quiet++
		} else {
			quiet = 0
		}
		last = cur
		if quiet == 4 {
			return since(begin) - time.Second
		}
	}
	return limit
}

func at(path string, p Pos) obj {
	return obj{"textDocument": obj{"uri": uriOf(path)}, "position": p}
}

func offset(s string, p Pos) int {
	o := 0
	for ; p.Line > 0; p.Line-- {
		o += strings.IndexByte(s[o:], '\n') + 1
	}
	return o + p.Char
}
