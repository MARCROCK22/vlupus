package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/lsp"
)

// editor is a session with the program itself, over its standard input and output.
type editor struct {
	c    *corpus
	r    *report
	cmd  *exec.Cmd
	log  lockedBuffer
	gone chan struct{} // closed when the program has nothing more to say

	writing sync.Mutex
	in      *bufio.Writer // which wait and problems flush
	pipe    io.Closer     // where it goes

	mu      sync.Mutex
	cond    sync.Cond
	last    int // the last request that was sent
	asked   map[int]*asked
	shown   map[string][]lsp.PublishDiagnosticsParams // by URI, since it was opened
	newest  int                                       // the last request of those answered
	heard   time.Time                                 // when the last answer came
	slowest map[string][]*asked                       // by kind

	after string // what was done to the text, for the report
}

// asked is a request.
type asked struct {
	id     int
	kind   string // the method, or more than that if it is about how long it takes
	method string
	params json.RawMessage
	sent   time.Time
	took   time.Duration
	result json.RawMessage // not checked to be JSON yet
	err    *lsp.Error
	done   chan struct{}
}

type lockedBuffer struct {
	mu sync.Mutex
	b  bytes.Buffer
}

func (l *lockedBuffer) Write(p []byte) (int, error) {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.b.Write(p)
}

func (l *lockedBuffer) String() string {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.b.String()
}

// patience is how long an answer can take before it counts as missing.
const patience = 2 * time.Minute

// build makes the program out of the code of this repository, which is the working
// folder, and returns where it is.
func build(flags ...string) (string, error) {
	dir, err := os.MkdirTemp("", "vjudge")
	if err != nil {
		return "", err
	}
	// Nothing that is installed in this computer has a say.
	if err := os.Setenv("VMODULES", filepath.Join(dir, "no_modules")); err != nil {
		return "", err
	}
	path := filepath.Join(dir, "vlupus")
	out, err := exec.Command("go", slices.Concat([]string{"build", "-o", path}, flags, []string{"."})...).CombinedOutput()
	if err != nil {
		return "", fmt.Errorf("go build: %w\n%s", err, out)
	}
	return path, nil
}

// start begins a session on the folder of the corpus.
func start(program string, c *corpus, r *report) (*editor, error) {
	e := &editor{
		c: c, r: r, cmd: exec.Command(program), gone: make(chan struct{}), asked: map[int]*asked{},
		shown: map[string][]lsp.PublishDiagnosticsParams{}, slowest: map[string][]*asked{},
	}
	e.cond.L = &e.mu
	e.cmd.Stderr = &e.log
	in, err := e.cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	out, err := e.cmd.StdoutPipe()
	if err != nil {
		return nil, err
	}
	e.in, e.pipe = bufio.NewWriterSize(in, 1<<18), in
	if err := e.cmd.Start(); err != nil {
		return nil, err
	}
	go e.read(bufio.NewReaderSize(out, 1<<20))
	type m = map[string]any
	first := e.ask("initialize", encode(m{
		"processId": os.Getpid(), "rootUri": uriOf(c.root), "workspaceFolders": []m{{"uri": uriOf(c.root), "name": "v"}},
		"initializationOptions": m{"inlayHints": true},
		"capabilities": m{
			"workspace": m{
				"didChangeWatchedFiles": m{"dynamicRegistration": true, "relativePatternSupport": true},
				"workspaceEdit":         m{"documentChanges": true},
			},
			"textDocument": m{
				"completion":     m{"completionItem": m{"snippetSupport": true}},
				"documentSymbol": m{"hierarchicalDocumentSymbolSupport": true},
				"codeAction":     m{"codeActionLiteralSupport": m{"codeActionKind": m{"valueSet": []string{"quickfix"}}}},
				"hover":          m{"contentFormat": []string{"markdown"}},
			},
		},
	}))
	if err := e.wait(first); err != nil {
		return nil, err
	}
	e.tell("initialized", m{})
	return e, nil
}

// encode returns the JSON of v, without the escapes that only HTML needs.
func encode(v any) json.RawMessage {
	var b bytes.Buffer
	enc := json.NewEncoder(&b)
	enc.SetEscapeHTML(false)
	if err := enc.Encode(v); err != nil {
		panic(err)
	}
	return bytes.TrimSuffix(b.Bytes(), []byte("\n"))
}

func uriOf(path string) string {
	return (&url.URL{Scheme: "file", Path: filepath.ToSlash(path)}).String()
}

// write is called with writing locked. What cannot be written shows as an answer that is
// missing.
func (e *editor) write(body []byte) {
	fmt.Fprintf(e.in, "Content-Length: %d\r\n\r\n", len(body))
	e.in.Write(body)
}

func (e *editor) flush() {
	e.writing.Lock()
	defer e.writing.Unlock()
	e.in.Flush()
}

func (e *editor) tell(method string, params any) {
	body := fmt.Appendf(nil, `{"jsonrpc":"2.0","method":%q,"params":%s}`, method, encode(params))
	e.writing.Lock()
	defer e.writing.Unlock()
	e.write(body)
}

func (e *editor) ask(method string, params json.RawMessage) *asked {
	return e.askAs(method, method, params)
}

func (e *editor) askAs(kind, method string, params json.RawMessage) *asked {
	q := &asked{kind: kind, method: method, params: params, done: make(chan struct{})}
	e.writing.Lock()
	defer e.writing.Unlock()
	e.mu.Lock()
	e.last++
	q.id = e.last
	e.asked[q.id] = q
	q.sent = time.Now()
	e.mu.Unlock()
	e.write(fmt.Appendf(nil, `{"jsonrpc":"2.0","id":%d,"method":%q,"params":%s}`, q.id, method, params))
	return q
}

// place tells what a request is about.
func (q *asked) place(c *corpus) string {
	var p lsp.TextDocumentPositionParams
	json.Unmarshal(q.params, &p)
	return at(c, p.TextDocument.URI, p.Position)
}

// at is place for what the protocol calls a place.
func at(c *corpus, uri string, p lsp.Position) string {
	u, err := url.Parse(uri)
	if err != nil {
		return uri
	}
	return fmt.Sprintf("%s:%d:%d", c.rel(filepath.FromSlash(u.Path)), p.Line+1, p.Character+1)
}

// errMissing says that there is nothing else to ask, because the program is not there.
var errMissing = errors.New("the server does not answer")

// wait returns when a request has its answer, or an error if it never comes.
func (e *editor) wait(q *asked) error {
	select {
	case <-q.done:
		return nil
	default:
	}
	e.flush()
	select {
	case <-q.done:
		return nil
	case <-e.gone:
		e.r.bad("the server died", q.place(e.c), "asked %s %.300s: %s", q.method, q.params, tail(e.log.String()))
	case <-time.After(patience):
		e.r.bad("no answer", q.place(e.c), "asked %s %.300s", q.method, q.params)
	}
	return errMissing
}

func tail(s string) string { return s[max(0, len(s)-3000):] }

func (e *editor) read(out *bufio.Reader) {
	defer close(e.gone)
	for {
		body, err := message(out)
		if err != nil {
			if !errors.Is(err, io.EOF) {
				e.r.bad("what the server writes is not the protocol", "", "%v", err)
			}
			e.mu.Lock()
			e.cond.Broadcast()
			e.mu.Unlock()
			return
		}
		now := time.Now()
		var m lsp.Message
		if id, result, ok := answer(body); ok {
			e.answered(id, now, result, nil)
		} else if err := json.Unmarshal(body, &m); err != nil {
			e.r.bad("not JSON", "", "%v in %.300s", err, body)
		} else if m.Method == "" {
			id, _ := strconv.Atoi(string(m.ID))
			e.answered(id, now, m.Result, m.Error)
		} else {
			e.told(&m)
		}
	}
}

// message reads the next one.
func message(r *bufio.Reader) ([]byte, error) {
	line, err := r.ReadString('\n')
	if err != nil {
		return nil, err
	}
	size, ok := strings.CutPrefix(strings.TrimSuffix(line, "\r\n"), "Content-Length: ")
	n, err := strconv.Atoi(size)
	if end, _ := r.ReadString('\n'); !ok || err != nil || end != "\r\n" {
		return nil, fmt.Errorf("bad header %q", line)
	}
	body := make([]byte, n)
	_, err = io.ReadFull(r, body)
	return body, err
}

// answer takes apart a message such as {"jsonrpc":"2.0","id":1,"result":...}, which is
// how almost all come. What the result is has to be looked at by who asked.
func answer(body []byte) (id int, result json.RawMessage, ok bool) {
	rest, ok := bytes.CutPrefix(body, []byte(`{"jsonrpc":"2.0","id":`))
	if !ok {
		return 0, nil, false
	}
	number, result, ok := bytes.Cut(rest[:min(len(rest), 40)], []byte(`,"result":`))
	if !ok || !bytes.HasSuffix(rest, []byte("}")) {
		return 0, nil, false
	}
	id, err := strconv.Atoi(string(number))
	return id, rest[len(number)+len(`,"result":`) : len(rest)-1], err == nil
}

func (e *editor) answered(id int, now time.Time, result json.RawMessage, err *lsp.Error) {
	e.mu.Lock()
	defer e.mu.Unlock()
	q := e.asked[id]
	if q == nil {
		e.r.bad("an answer to nothing", "", "to %d: %.300s", id, result)
		return
	}
	delete(e.asked, id)
	q.result, q.err = result, err
	// While the server is with a request the next ones wait in the pipe, so it began when
	// the one before was answered. One that is not in order has been worked on aside.
	from := q.sent
	if id > e.newest {
		e.newest = id
		if e.heard.After(from) {
			from = e.heard
		}
	}
	e.heard = now
	q.took = now.Sub(from)
	if list := e.slowest[q.kind]; err == nil && (len(list) < slowOnes || list[slowOnes-1].took < q.took || q.took > limit(q.kind)) {
		list = append(list, q)
		slices.SortFunc(list, func(a, b *asked) int { return int(b.took - a.took) })
		n := min(len(list), slowOnes)
		for n < len(list) && list[n].took > limit(q.kind) {
			n++
		}
		e.slowest[q.kind] = list[:n]
	}
	close(q.done)
}

// slowOnes is how many of the slowest answers of each kind are kept, besides all those that
// took too long.
const slowOnes = 5

// told deals with what the server says by itself.
func (e *editor) told(m *lsp.Message) {
	switch m.Method {
	case "textDocument/publishDiagnostics":
		var p lsp.PublishDiagnosticsParams
		d := json.NewDecoder(bytes.NewReader(m.Params))
		d.DisallowUnknownFields()
		if err := d.Decode(&p); err != nil || p.Diagnostics == nil {
			e.r.bad("bad diagnostics", p.URI, "%v in %.300s", err, m.Params)
		}
		e.mu.Lock()
		e.shown[p.URI] = append(e.shown[p.URI], p)
		e.cond.Broadcast()
		e.mu.Unlock()
	case "client/registerCapability":
		go func() { // so that this goroutine always reads
			e.writing.Lock()
			defer e.writing.Unlock()
			e.write(fmt.Appendf(nil, `{"jsonrpc":"2.0","id":%s,"result":null}`, m.ID))
			e.in.Flush()
		}()
	default:
		e.r.bad("an unexpected message", "", "%s %.300s", m.Method, m.Params)
	}
}

// open tells the server that a file is open, and forgets what it said of it before.
func (e *editor) open(uri, src string, version int32) {
	e.mu.Lock()
	delete(e.shown, uri)
	e.mu.Unlock()
	e.tell("textDocument/didOpen", map[string]any{"textDocument": map[string]any{"uri": uri, "languageId": "v", "version": version, "text": src}})
}

func (e *editor) close(uri string) {
	e.tell("textDocument/didClose", map[string]any{"textDocument": map[string]any{"uri": uri}})
}

// problems waits for the diagnostics of a version of a file and returns them.
func (e *editor) problems(uri string, version int32) ([]lsp.Diagnostic, error) {
	e.flush()
	timer := time.AfterFunc(patience, e.cond.Broadcast)
	defer timer.Stop()
	end := time.Now().Add(patience)
	e.mu.Lock()
	defer e.mu.Unlock()
	for {
		for _, p := range slices.Backward(e.shown[uri]) {
			if p.Version != nil && *p.Version == version {
				return p.Diagnostics, nil
			}
		}
		select {
		case <-e.gone:
			e.r.bad("the server died", uri, "%s", tail(e.log.String()))
			return nil, errMissing
		default:
		}
		if time.Now().After(end) {
			e.r.bad("no diagnostics", uri, "of version %d", version)
			return nil, errMissing
		}
		e.cond.Wait()
	}
}

// history returns all the diagnostics that a file has had since it was opened.
func (e *editor) history(uri string) []lsp.PublishDiagnosticsParams {
	e.mu.Lock()
	defer e.mu.Unlock()
	return slices.Clone(e.shown[uri])
}

// compare looks at an answer, which should be the JSON of want.
func (e *editor) compare(what, place string, raw json.RawMessage, want any) bool {
	d := same(raw, want)
	if d == "" {
		e.right(what, raw)
		return true
	}
	e.r.bad(what, place, "%s %s", d, e.after)
	return false
}

// settled waits until the diagnostics of a version of a file are what they should be, when
// other files may change them. The server only sends them again if they are others.
func (e *editor) settled(path string, version int32, want any) error {
	uri := uriOf(path)
	if _, err := e.problems(uri, version); err != nil {
		return err
	}
	last := ""
	for end := time.Now().Add(10 * time.Second); time.Now().Before(end); time.Sleep(time.Millisecond) {
		list := e.history(uri)
		now := encode(list[len(list)-1].Diagnostics)
		if last = same(now, want); last == "" {
			e.right("diagnostics", now)
			return nil
		}
	}
	e.r.bad("diagnostics", e.c.rel(path), "%s %s", last, e.after)
	return nil
}

// attempt returns what f does, or an error if it fails.
func attempt(f func() any) (v any) {
	defer func() {
		if r := recover(); r != nil {
			v = fmt.Errorf("the judge failed: %v\n%s", r, debug.Stack())
		}
	}()
	return f()
}

// judge is compare for the answer to a question. An error has to be the one that f returns.
func (e *editor) judge(q *asked, f func() any) bool {
	want := attempt(f)
	what := q.method[strings.IndexByte(q.method, '/')+1:]
	if err, ok := want.(error); ok {
		if q.err == nil || q.err.Message != err.Error() {
			e.r.bad(what, q.place(e.c), "got %.200s %v, want the error %v %s", q.result, q.err, err, e.after)
			return false
		}
		e.r.ok(what+", refused with a reason", 1)
		return true
	}
	if q.err != nil {
		e.r.bad(what+": an error", q.place(e.c), "%s %s", q.err.Message, e.after)
		return false
	}
	if d := same(q.result, want); d != "" {
		e.r.bad(what, q.place(e.c), "%s %s", d, e.after)
		return false
	}
	e.right(what, q.result)
	return true
}

// right counts a right answer, by itself if there was nothing to say.
func (e *editor) right(what string, raw json.RawMessage) {
	if text := string(raw); text == "null" || text == "[]" {
		what += ", nothing to say"
	}
	e.r.ok(what, 1)
}

// memory returns what the program takes now and the most that it took, in MB.
func (e *editor) memory() (now, peak int) {
	b, _ := os.ReadFile(fmt.Sprintf("/proc/%d/status", e.cmd.Process.Pid))
	for line := range strings.Lines(string(b)) {
		if f := strings.Fields(line); len(f) > 1 {
			switch n, _ := strconv.Atoi(f[1]); f[0] {
			case "VmRSS:":
				now = n >> 10
			case "VmHWM:":
				peak = n >> 10
			}
		}
	}
	return now, peak
}

// end says goodbye and makes sure that the program leaves in good order.
func (e *editor) end() {
	if e.wait(e.ask("shutdown", json.RawMessage("null"))) != nil {
		e.cmd.Process.Kill()
	}
	e.tell("exit", nil)
	e.flush()
	timer := time.AfterFunc(patience, func() { e.cmd.Process.Kill() })
	defer timer.Stop()
	<-e.gone
	if err := e.cmd.Wait(); err != nil {
		e.r.bad("the server ended badly", "", "%v: %s", err, tail(e.log.String()))
	}
	e.sound()
	fmt.Printf("the server worked for %v\n", (e.cmd.ProcessState.UserTime() + e.cmd.ProcessState.SystemTime()).Round(time.Second))
	e.r.ok("sessions that ended well", 1)
}

// sound makes sure that the log of the program has nothing about failures.
func (e *editor) sound() {
	log := e.log.String()
	for _, what := range []string{"panic", "DATA RACE", "fatal error"} {
		if i := strings.Index(log, what); i >= 0 {
			e.r.bad("the server failed inside", what, "%s", log[i:min(len(log), i+4000)])
		}
	}
}
