package server

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log"
	"maps"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/text"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// client is an editor in a session with a server.
type client struct {
	t    testing.TB
	dir  string
	conn *lsp.Conn
	out  io.Closer
	done chan error

	mu       sync.Mutex
	cond     *sync.Cond
	id       int
	answers  map[string]*lsp.Message
	diags    map[string]lsp.PublishDiagnosticsParams
	messages []string
	texts    map[string]string // the open files
	version  int32
}

const patience = 10 * time.Second

// start opens a session on the files of an archive.
func start(t testing.TB, archive string, options map[string]any) *client {
	t.Helper()
	return startWith(t, archive, options, map[string]any{})
}

// startWith is start for an editor that can do more in its workspace.
func startWith(t testing.TB, archive string, options, workspace map[string]any) *client {
	t.Helper()
	return connect(t, vtest.Write(t, archive), options, workspace)
}

// connect opens a session on a directory.
func connect(t testing.TB, dir string, options, workspace map[string]any) *client {
	t.Helper()
	fromServer, toClient := io.Pipe()
	fromClient, toServer := io.Pipe()
	c := &client{
		t: t, dir: dir, conn: lsp.NewConn(fromServer, toServer), out: toServer, done: make(chan error, 1),
		answers: map[string]*lsp.Message{}, diags: map[string]lsp.PublishDiagnosticsParams{}, texts: map[string]string{},
	}
	c.cond = sync.NewCond(&c.mu)
	var logged strings.Builder
	t.Setenv("VMODULES", filepath.Join(c.dir, "no_modules"))
	s := New(lsp.NewConn(fromClient, toClient), log.New(&logged, "", 0), "test", Options{VRoot: vtest.Config().VRoot})
	go func() {
		err := s.Run()
		toClient.Close()
		c.done <- err
	}()
	go c.read()
	t.Cleanup(func() {
		toServer.Close()
		select {
		case <-c.done:
		case <-time.After(patience):
			t.Error("the server did not stop")
			return
		}
		if text := logged.String(); strings.Contains(text, "panic") {
			t.Errorf("the server logged:\n%s", text)
		}
	})
	workspace["didChangeWatchedFiles"] = map[string]any{"dynamicRegistration": true}
	params := map[string]any{
		"rootUri": uriOf(c.dir), "initializationOptions": options,
		"capabilities": map[string]any{
			"workspace": workspace,
			"textDocument": map[string]any{
				"completion":     map[string]any{"completionItem": map[string]any{"snippetSupport": options["snippets"] != false}}, // only the tests have it
				"documentSymbol": map[string]any{"hierarchicalDocumentSymbolSupport": true},
				"codeAction":     map[string]any{"codeActionLiteralSupport": map[string]any{"codeActionKind": map[string]any{"valueSet": []string{"quickfix"}}}},
			},
		},
	}
	c.call("initialize", params, nil)
	c.notify("initialized", map[string]any{})
	return c
}

func (c *client) read() {
	for {
		m, err := c.conn.Read()
		c.mu.Lock()
		if err != nil {
			c.answers = nil
			c.cond.Broadcast()
			c.mu.Unlock()
			return
		}
		switch m.Method {
		case "":
			c.answers[string(m.ID)] = m
		case "textDocument/publishDiagnostics":
			var p lsp.PublishDiagnosticsParams
			json.Unmarshal(m.Params, &p)
			c.diags[p.URI] = p
		case "window/showMessage":
			var p lsp.ShowMessageParams
			json.Unmarshal(m.Params, &p)
			c.messages = append(c.messages, p.Message)
		}
		c.cond.Broadcast()
		c.mu.Unlock()
	}
}

// wait blocks until f, called with the lock held, returns true.
func (c *client) wait(what string, f func() bool) {
	c.t.Helper()
	timer := time.AfterFunc(patience, func() { c.cond.Broadcast() })
	defer timer.Stop()
	end := time.Now().Add(patience)
	c.mu.Lock()
	defer c.mu.Unlock()
	for !f() {
		if c.answers == nil || time.Now().After(end) {
			c.t.Fatalf("waited in vain for %s", what)
		}
		c.cond.Wait()
	}
}

func (c *client) notify(method string, params any) {
	if err := c.conn.Notify(method, params); err != nil {
		c.t.Fatalf("%s: %v", method, err)
	}
}

// try sends a request and returns its error.
func (c *client) try(method string, params, result any) error {
	c.t.Helper()
	c.mu.Lock()
	c.id++
	id := fmt.Sprint(c.id)
	c.mu.Unlock()
	if err := c.conn.Request(id, method, params); err != nil {
		c.t.Fatalf("%s: %v", method, err)
	}
	return c.answer(id, method, result)
}

func (c *client) answer(id, method string, result any) error {
	c.t.Helper()
	var m *lsp.Message
	c.wait("the answer to "+method, func() bool { m = c.answers[`"`+id+`"`]; return m != nil })
	if m.Error != nil {
		return m.Error
	}
	if result != nil {
		if err := json.Unmarshal(m.Result, result); err != nil {
			c.t.Fatalf("%s: %v in %s", method, err, m.Result)
		}
	}
	return nil
}

func (c *client) call(method string, params, result any) {
	c.t.Helper()
	if err := c.try(method, params, result); err != nil {
		c.t.Fatalf("%s: %v", method, err)
	}
}

func (c *client) uri(name string) string {
	return uriOf(filepath.Join(c.dir, filepath.FromSlash(name)))
}

// open opens a file of the project with the contents it has on disk.
func (c *client) open(name string) {
	c.t.Helper()
	b, err := os.ReadFile(filepath.Join(c.dir, filepath.FromSlash(name)))
	if err != nil {
		c.t.Fatal(err)
	}
	c.openAs(name, string(b))
}

func (c *client) openAs(name, src string) {
	c.version++
	c.texts[name] = src
	c.notify("textDocument/didOpen", map[string]any{
		"textDocument": map[string]any{"uri": c.uri(name), "languageId": "v", "version": c.version, "text": src},
	})
}

// edit replaces the only appearance of old in an open file, sending just the
// change.
func (c *client) edit(name, old, new string) {
	c.t.Helper()
	src := c.texts[name]
	if strings.Count(src, old) != 1 {
		c.t.Fatalf("%q appears %d times in %s", old, strings.Count(src, old), name)
	}
	at := strings.Index(src, old)
	c.version++
	c.notify("textDocument/didChange", map[string]any{
		"textDocument":   map[string]any{"uri": c.uri(name), "version": c.version},
		"contentChanges": []any{map[string]any{"range": lsp.Range{Start: position(src, at), End: position(src, at+len(old))}, "text": new}},
	})
	c.texts[name] = src[:at] + new + src[at+len(old):]
}

func position(src string, off int) (p lsp.Position) {
	p.Line, p.Character = text.NewLines(src).Position(off)
	return p
}

// at returns the parameters of a request about a place: the text of mark in an
// open file, with the cursor where the | is.
func (c *client) at(name, mark string) map[string]any {
	c.t.Helper()
	before, after, ok := strings.Cut(mark, "|")
	if !ok {
		c.t.Fatalf("%q has no |", mark)
	}
	src := c.texts[name]
	if n := strings.Count(src, before+after); n != 1 {
		c.t.Fatalf("%q appears %d times in %s", before+after, n, name)
	}
	return map[string]any{
		"textDocument": map[string]any{"uri": c.uri(name)},
		"position":     position(src, strings.Index(src, before+after)+len(before)),
	}
}

func with(p map[string]any, key string, value any) map[string]any {
	p[key] = value
	return p
}

// show writes a location as name:line:text, with the text it covers.
func (c *client) show(uri string, r lsp.Range) string {
	c.t.Helper()
	path, ok := pathOf(uri)
	if !ok {
		return uri
	}
	rel, err := filepath.Rel(c.dir, path)
	if err != nil || strings.HasPrefix(rel, "..") {
		rel = filepath.Base(path)
	}
	rel = filepath.ToSlash(rel)
	src, open := c.texts[rel]
	if !open {
		b, _ := os.ReadFile(path)
		src = string(b)
	}
	l := text.NewLines(src)
	return fmt.Sprintf("%s:%d:%s", rel, r.Start.Line+1, src[l.Offset(r.Start.Line, r.Start.Character):l.Offset(r.End.Line, r.End.Character)])
}

func (c *client) locations(method string, params map[string]any) []string {
	c.t.Helper()
	var list []lsp.Location
	c.call(method, params, &list)
	out := []string{}
	for _, l := range list {
		out = append(out, c.show(l.URI, l.Range))
	}
	slices.Sort(out)
	return out
}

// problems waits until the diagnostics of the last version of a file are as wanted.
func (c *client) problems(name string, want ...string) {
	c.t.Helper()
	var got []string
	ok := false
	defer func() {
		if !ok {
			c.t.Logf("last diagnostics of %s: %q", name, got)
		}
	}()
	c.wait(fmt.Sprintf("diagnostics %q in %s", want, name), func() bool {
		p, there := c.diags[c.uri(name)]
		got = got[:0]
		for _, d := range p.Diagnostics {
			if d.Severity != int(sema.Notice) { // these do not matter for most tests
				got = append(got, fmt.Sprintf("%d: %s", d.Range.Start.Line+1, d.Message))
			}
		}
		ok = there && slices.Equal(got, want)
		return ok
	})
}

func (c *client) equal(what string, got, want any) {
	c.t.Helper()
	a, _ := json.Marshal(got)
	b, _ := json.Marshal(want)
	if string(a) != string(b) {
		c.t.Errorf("%s:\n got %s\nwant %s", what, a, b)
	}
}

const demo = `
-- v.mod --
Module {
	name: 'demo'
}
-- main.v --
module main

import shapes
import os

// Config says what to draw.
struct Config {
	name string
mut:
	sizes []int
}

// area_of adds up everything.
fn area_of(c Config, scale int) !int {
	mut total := 0
	for size in c.sizes {
		sq := shapes.Square{size: size}
		total += sq.area() * scale
	}
	if total == 0 {
		return error('nothing in ${c.name}')
	}
	return total
}

fn main() {
	mut cfg := Config{name: 'é𝕍', sizes: [1, 2]}
	cfg.sizes << 3
	total := area_of(cfg, 2) or { panic(err.msg()) }
	println('${total} ${cfg.name.to_upper()}')
	kind := shapes.Kind.round
	println(kind == .flat)
	println(os.args.len.str())
}
-- shapes/shapes.v --
module shapes

pub enum Kind {
	flat
	round
}

// Shape can be measured.
pub interface Shape {
	area() int
}

pub struct Square {
	secret int
pub:
	size int
}

// area is size by size.
pub fn (s Square) area() int {
	return s.size * s.size
}

pub fn biggest(pieces []Shape) int {
	mut max := 0
	for s in pieces {
		if s.area() > max {
			max = s.area()
		}
	}
	return max
}
-- shapes/shapes_test.v --
module shapes

fn test_area() {
	assert Square{size: 2}.area() == 4
}
`

func TestLifecycle(t *testing.T) {
	c := start(t, demo, nil)
	var e *lsp.Error
	if err := c.try("initialize", map[string]any{}, nil); !errors.As(err, &e) || e.Code != lsp.InvalidRequest {
		t.Errorf("a second initialize gave %v", err)
	}
	if err := c.try("textDocument/unheard", map[string]any{}, nil); !errors.As(err, &e) || e.Code != lsp.MethodNotFound {
		t.Errorf("an unknown method gave %v", err)
	}
	if err := c.try("textDocument/hover", []int{1}, nil); !errors.As(err, &e) || e.Code != lsp.InvalidParams {
		t.Errorf("bad parameters gave %v", err)
	}
	// Documents that are not files, or do not exist, have no answers.
	for _, uri := range []string{"untitled:Untitled-1", "git:/a/b.v?x", c.uri("missing.v"), "", "file:///"} {
		p := map[string]any{"textDocument": map[string]any{"uri": uri}, "position": lsp.Position{}}
		for method := range handlers {
			if method != "completionItem/resolve" && method != "workspace/symbol" {
				if err := c.try(method, p, nil); err != nil {
					t.Errorf("%s on %q: %v", method, uri, err)
				}
			}
		}
	}
	c.call("shutdown", nil, nil)
	if err := c.try("textDocument/hover", map[string]any{}, nil); !errors.As(err, &e) || e.Code != lsp.InvalidRequest {
		t.Errorf("a request after shutdown gave %v", err)
	}
	c.notify("exit", nil)
	select {
	case err := <-c.done:
		if err != nil {
			t.Errorf("the session ended with %v", err)
		}
		c.done <- err
	case <-time.After(patience):
		t.Error("the server did not stop")
	}
}

// TestNotes expects what is no error to be told as what it is, also when it depends on what
// changes inside of a function of another file.
func TestNotes(t *testing.T) {
	c := start(t, `-- main.v --
module main

fn main() {
	used()
}
-- other.v --
module main

@[deprecated]
fn used() {
}
`, nil)
	c.open("main.v")
	c.open("other.v")
	expect := func(name string, want ...string) {
		t.Helper()
		c.wait(fmt.Sprintf("%q in %s", want, name), func() bool {
			p, there := c.diags[c.uri(name)]
			var got []string
			for _, d := range p.Diagnostics {
				got = append(got, fmt.Sprintf("%d %s %d %v", d.Range.Start.Line+1, d.Code, d.Severity, d.Tags))
			}
			return there && slices.Equal(got, want)
		})
	}
	expect("main.v", "4 deprecated 2 [2]")
	expect("other.v")
	for range 2 {
		c.edit("main.v", "used()", "println(1)")
		expect("main.v")
		expect("other.v", "4 unused-function 3 [1]")
		c.edit("main.v", "println(1)", "used()")
		expect("main.v", "4 deprecated 2 [2]")
		expect("other.v")
	}
}

func TestDiagnostics(t *testing.T) {
	c := start(t, demo, nil)
	c.open("main.v")
	c.problems("main.v")
	c.edit("main.v", "total := area_of(cfg, 2)", "total := area_of(cfg)")
	c.problems("main.v", "29: `area_of` expects 2 arguments, got 1")
	c.edit("main.v", "area_of(cfg)", "area_of(cfg, 2)")
	c.problems("main.v")

	// An unsaved change in another module shows here at once.
	c.open("shapes/shapes.v")
	c.edit("shapes/shapes.v", "area() int {", "area(unit string) int {")
	c.problems("main.v", "18: `sq.area` expects 1 argument, got 0")
	c.edit("shapes/shapes.v", "area(unit string) int {", "area() int {")
	c.problems("main.v")

	// So does one on disk, once the editor tells.
	c.notify("textDocument/didClose", map[string]any{"textDocument": map[string]any{"uri": c.uri("shapes/shapes.v")}})
	path := filepath.Join(c.dir, "shapes", "shapes.v")
	b, _ := os.ReadFile(path)
	os.WriteFile(path, []byte(strings.Replace(string(b), "\tround", "\tcurved", 1)), 0o644)
	c.notify("workspace/didChangeWatchedFiles", map[string]any{"changes": []any{map[string]any{"uri": c.uri("shapes/shapes.v"), "type": 2}}})
	c.problems("main.v", "31: enum `shapes.Kind` has no value `round`")
	os.WriteFile(path, b, 0o644)
	c.notify("workspace/didChangeWatchedFiles", map[string]any{"changes": []any{map[string]any{"uri": c.uri("shapes/shapes.v"), "type": 2}}})
	c.problems("main.v")

	// Syntax errors silence what they may have caused.
	c.edit("main.v", "cfg.sizes << 3", "cfg.sizes << (")
	c.wait("a syntax error", func() bool {
		p := c.diags[c.uri("main.v")]
		return len(p.Diagnostics) > 0 && p.Diagnostics[0].Code == "syntax"
	})

	// Closing clears.
	c.notify("textDocument/didClose", map[string]any{"textDocument": map[string]any{"uri": c.uri("main.v")}})
	c.problems("main.v")
}

func TestEdits(t *testing.T) {
	c := start(t, "-- v.mod --\nModule {}\n-- a.v --\n", nil)
	src := "module main\r\n\r\nfn main() {\r\n\ta := '𝕍é'\r\n\tprintln(a)\r\n}\r\n"
	c.openAs("a.v", src)
	c.problems("a.v")
	// Several changes in one message apply one after another.
	c.version++
	c.notify("textDocument/didChange", map[string]any{
		"textDocument": map[string]any{"uri": c.uri("a.v"), "version": c.version},
		"contentChanges": []any{
			map[string]any{"range": lsp.Range{Start: lsp.Position{Line: 3, Character: 11}, End: lsp.Position{Line: 3, Character: 11}}, "text": "\r\n\tb := 1"},
			map[string]any{"range": lsp.Range{Start: lsp.Position{Line: 5, Character: 9}, End: lsp.Position{Line: 5, Character: 10}}, "text": "b + c"},
		},
	})
	c.problems("a.v", "4: unused variable `a`", "6: undefined name `c`")
	// Positions past the end mean the end.
	c.version++
	c.notify("textDocument/didChange", map[string]any{
		"textDocument":   map[string]any{"uri": c.uri("a.v"), "version": c.version},
		"contentChanges": []any{map[string]any{"range": lsp.Range{Start: lsp.Position{}, End: lsp.Position{Line: 99, Character: 99}}, "text": "fn main() {}\n"}},
	})
	c.problems("a.v")
	c.version++
	c.notify("textDocument/didChange", map[string]any{
		"textDocument":   map[string]any{"uri": c.uri("a.v"), "version": c.version},
		"contentChanges": []any{map[string]any{"text": "fn main() { x }\n"}},
	})
	c.problems("a.v", "1: undefined name `x`")
}

func TestHover(t *testing.T) {
	c := start(t, demo, nil)
	c.open("main.v")
	for mark, want := range map[string]string{
		"sq.ar|ea()":              "```v\nmodule shapes\n\npub fn (s Square) area() int\n```\n\narea is size by size.",
		"tot|al := area_of":       "```v\ntotal int\n```",
		"for si|ze in":            "```v\nsize int\n```",
		"cfg.sizes <|< 3":         "",
		"= Conf|ig{":              "",
		"cfg.name.to_up|per()":    "fn (s string) to_upper() string",
		"'${tot|al} ":             "total int",
		"pan|ic(err":              "fn panic(s string)",
		"println(ki|nd ==":        "kind shapes.Kind",
		"'nothing in ${c.na|me}'": "name string",
	} {
		var h *lsp.Hover
		c.call("textDocument/hover", c.at("main.v", mark), &h)
		switch {
		case h == nil && want != "":
			t.Errorf("%s: no hover, want %q", mark, want)
		case h != nil && !strings.Contains(h.Contents.Value, want):
			t.Errorf("%s: got %q, want %q", mark, h.Contents.Value, want)
		}
	}
}

// TestHoverBuiltins checks the types of what the compiler computes. V 0.5.3 says that
// they are these.
func TestHoverBuiltins(t *testing.T) {
	c := start(t, `
-- main.v --
struct Point {
	x int
	y int
}

fn main() {
	size := sizeof(Point)
	double := sizeof(int) * 2
	is_ref := isreftype(Point)
	println('${size} ${double} ${is_ref}')
}
`, nil)
	c.open("main.v")
	for mark, want := range map[string]string{
		"si|ze := ":   "```v\nsize u32\n```",
		"dou|ble := ": "```v\ndouble u32\n```",
		"is_|ref := ": "```v\nis_ref bool\n```",
	} {
		var h lsp.Hover
		c.call("textDocument/hover", c.at("main.v", mark), &h)
		if h.Contents.Value != want {
			t.Errorf("%s: got %q, want %q", mark, h.Contents.Value, want)
		}
	}
	c.problems("main.v")
}

func TestNavigation(t *testing.T) {
	c := start(t, demo, nil)
	c.open("main.v")
	c.open("shapes/shapes.v")
	c.equal("definition of a method", c.locations("textDocument/definition", c.at("main.v", "sq.ar|ea()")), []string{"shapes/shapes.v:20:area"})
	c.equal("definition of a function of V", c.locations("textDocument/definition", c.at("main.v", "to_up|per")), []string{"string.v:30:to_upper"})
	c.equal("definition of a field", c.locations("textDocument/definition", c.at("main.v", "in c.si|zes")), []string{"main.v:10:sizes"})
	c.equal("definition of an enum value", c.locations("textDocument/definition", c.at("main.v", "== .fl|at")), []string{"shapes/shapes.v:4:flat"})
	c.equal("definition after a name", c.locations("textDocument/definition", c.at("main.v", "== .flat|)")), []string{"shapes/shapes.v:4:flat"})
	c.equal("type of a variable", c.locations("textDocument/typeDefinition", c.at("main.v", "println(ki|nd")), []string{"shapes/shapes.v:3:Kind"})

	all := map[string]any{"includeDeclaration": true}
	uses := map[string]any{"includeDeclaration": false}
	c.equal("references to a field", c.locations("textDocument/references", with(c.at("shapes/shapes.v", "return s.si|ze"), "context", all)),
		[]string{"main.v:17:size", "shapes/shapes.v:16:size", "shapes/shapes.v:21:size", "shapes/shapes.v:21:size", "shapes/shapes_test.v:4:size"})
	c.equal("uses of a method", c.locations("textDocument/references", with(c.at("shapes/shapes.v", "(s Square) ar|ea"), "context", uses)),
		[]string{"main.v:18:area", "shapes/shapes_test.v:4:area"})
	c.equal("references to a variable", c.locations("textDocument/references", with(c.at("main.v", "tot|al := area_of"), "context", all)),
		[]string{"main.v:29:total", "main.v:30:total"})

	var marks []lsp.DocumentHighlight
	c.call("textDocument/documentHighlight", c.at("main.v", "mut tot|al"), &marks)
	if len(marks) != 4 {
		t.Errorf("%d highlights, want 4", len(marks))
	}
}

func (c *client) complete(name, mark string) (labels []string, items map[string]lsp.CompletionItem) {
	c.t.Helper()
	var raw json.RawMessage
	c.call("textDocument/completion", c.at(name, mark), &raw)
	var list *lsp.CompletionList
	if err := json.Unmarshal(raw, &list); err != nil {
		c.t.Fatal(err)
	}
	items = map[string]lsp.CompletionItem{}
	if list != nil {
		// The server writes this answer by hand. It must be what encoding it gives.
		var b bytes.Buffer
		enc := json.NewEncoder(&b)
		enc.SetEscapeHTML(false)
		if err := enc.Encode(list); err != nil {
			c.t.Fatal(err)
		}
		if err := json.Compact(&b, raw); err != nil {
			c.t.Fatal(err)
		}
		again, written, _ := strings.Cut(b.String(), "\n")
		if written != again {
			c.t.Errorf("%s: wrote\n%s\nwant\n%s", mark, written, again)
		}
		for _, it := range list.Items {
			labels = append(labels, it.Label)
			items[it.Label] = it
		}
	}
	return labels, items
}

func TestCompletion(t *testing.T) {
	c := start(t, demo, nil)
	c.open("main.v")
	base := c.texts["main.v"]
	const spot = "\tcfg.sizes << 3\n"
	type list = []string
	tests := []struct {
		typed  string // replaces the line cfg.sizes << 3, with the cursor at |
		has    list
		hasNot list
		only   list
	}{
		{typed: "cfg.|", only: list{"free", "name", "print!", "sizes", "str", "var!"}},
		{typed: "cfg.si|", only: list{"sizes"}},
		{typed: "cfg.name.|", has: list{"to_upper", "len", "split"}, hasNot: list{"secret", "is_lit"}},
		{typed: "cfg.sizes.|", has: list{"filter", "len", "clone"}, hasNot: list{"join"}},
		{typed: "shapes.|", only: list{"Kind", "Shape", "Square", "biggest"}},
		{typed: "shapes.Kind.|", has: list{"flat", "round"}},
		{typed: "mut k := shapes.Kind.flat\nk = .|", only: list{"flat", "round"}},
		{typed: "shapes.Square{|}", has: list{"size", "cfg"}}, // the values can come without names
		{typed: "x := shapes.Square{size: cf|}", has: list{"cfg"}, hasNot: list{"size"}},
		{typed: "Config{name: '', |}", only: list{"sizes"}},
		{typed: "ar|", has: list{"area_of"}},
		{typed: "area_of(c|", has: list{"cfg"}},
		{typed: "sha|", has: list{"shapes"}},
		{typed: "if c|", has: list{"cfg", "continue"}},
		{typed: "x := '|'"},
		{typed: "x := 'a ${cfg.|}'", only: list{"free", "name", "sizes", "str"}},
		{typed: "// cf|"},
		{typed: "x := 12|"},
		{typed: "mut fresh|"},
		{typed: "x := ?C|", has: list{"Config"}},
		{typed: "cfg\n\t\t.name\n\t\t.to_|", has: list{"to_upper"}},
		{typed: "[1, 2].map(it.h|)", has: list{"hex"}},
		{typed: "os.read_file('') or { err.| }", has: list{"msg", "code"}},
		{typed: "nothing.|"},
		{typed: "http.fetch(|)", has: list{"cfg"}},
	}
	for _, tt := range tests {
		before, after, _ := strings.Cut(tt.typed, "|")
		c.edit("main.v", spot, "\t"+before+after+"\n")
		mark := before + "|" + after
		labels, _ := c.complete("main.v", mark+"\n")
		if tt.only != nil {
			slices.Sort(labels)
			c.equal(tt.typed, labels, tt.only)
		}
		if tt.has == nil && tt.only == nil && len(labels) > 0 {
			t.Errorf("%s: got %q, want nothing", tt.typed, labels)
		}
		for _, l := range tt.has {
			if !slices.Contains(labels, l) {
				t.Errorf("%s: no %q in %q", tt.typed, l, labels)
			}
		}
		for _, l := range tt.hasNot {
			if slices.Contains(labels, l) {
				t.Errorf("%s: %q should not be there", tt.typed, l)
			}
		}
		c.edit("main.v", "\t"+before+after+"\n", spot)
	}
	c.equal("text after the edits", c.texts["main.v"], base)
}

func TestCompletionItems(t *testing.T) {
	c := start(t, demo, nil)
	c.open("main.v")
	c.edit("main.v", "\tcfg.sizes << 3\n", "\thttp.fe\n")

	// A module that is not imported yet arrives with its import.
	_, items := c.complete("main.v", "http.fe|\n")
	it, ok := items["fetch"]
	if !ok {
		t.Fatalf("no http.fetch in %v", items)
	}
	c.equal("import", it.AdditionalTextEdits, []lsp.TextEdit{{Range: lsp.Range{Start: lsp.Position{Line: 4}, End: lsp.Position{Line: 4}}, NewText: "import net.http\n"}})
	c.equal("inserted text", it.TextEdit.NewText, "fetch($1)$0")
	c.equal("replaced text", c.show(c.uri("main.v"), it.TextEdit.Range), "main.v:28:fe")

	// Its documentation comes when asked for, even if there has been another list since:
	// two requests at once can be over in any order.
	c.complete("main.v", "http.fe|\n")
	var full lsp.CompletionItem
	c.call("completionItem/resolve", it, &full)
	if full.Documentation == nil || !strings.Contains(full.Documentation.Value, "sends an HTTP request") {
		t.Errorf("documentation: %v", full.Documentation)
	}

	// The fields of an options struct are offered as arguments.
	c.edit("main.v", "\thttp.fe\n", "\thttp.fetch(u)\n")
	c.edit("main.v", "import os\n", "import os\nimport net.http\n")
	_, items = c.complete("main.v", "http.fetch(u|)")
	c.equal("option", items["url"].TextEdit, &lsp.TextEdit{Range: items["url"].TextEdit.Range, NewText: "url: "})

	// Paths of imports.
	c.edit("main.v", "import net.http\n", "import net.h\n")
	labels, _ := c.complete("main.v", "import net.h|\n")
	c.equal("import net.h", labels, []string{"http"})
	c.edit("main.v", "import net.h\n", "import sh\n")
	labels, _ = c.complete("main.v", "import sh|\n")
	c.equal("import sh", labels, []string{"shapes"})
	c.edit("main.v", "import sh\n", "import net.http { Me }\n")
	labels, _ = c.complete("main.v", "import net.http { Me| }")
	c.equal("import symbols", labels, []string{"Method"})
}

// TestCompletionOfOptions accepts the name of an option of a call, as people do, in an editor
// with snippets and in another without them.
func TestCompletionOfOptions(t *testing.T) {
	const project = `
-- v.mod --
Module {}
-- discord/discord.v --
module discord

pub struct AllowedMentions {
pub:
	users []string
}
-- app/app.v --
module app

import discord

pub struct Context {}

@[params]
pub struct Reply {
pub:
	content          string
	ephemeral        bool
	allowed_mentions ?discord.AllowedMentions
}

pub fn (c Context) write(r Reply) ! {}
-- main.v --
module main

import app

fn run(ctx app.Context) ! {
	ctx.write(
		content: 'hi',
		ephemeral: true,
		allow
	)!
}
`
	for _, snippets := range []bool{true, false} {
		c := start(t, project, map[string]any{"snippets": snippets})
		c.open("main.v")
		_, items := c.complete("main.v", "\tallow|\n")
		it, want := items["allowed_mentions"], "allowed_mentions: discord.AllowedMentions{$1}$0"
		if !snippets {
			want = "allowed_mentions: discord.AllowedMentions{}"
		}
		if it.TextEdit == nil {
			t.Fatalf("no allowed_mentions in %v", items)
		}
		c.equal("inserted text", it.TextEdit.NewText, want)
		c.equal("is a snippet", it.InsertTextFormat == 2, snippets)
		c.equal("import", it.AdditionalTextEdits, []lsp.TextEdit{{Range: lsp.Range{Start: lsp.Position{Line: 3}, End: lsp.Position{Line: 3}}, NewText: "import discord\n"}})
	}
}

// TestPlaceholders completes calls with a place for each argument, if the editor asks for them.
func TestPlaceholders(t *testing.T) {
	const project = `
-- main.v --
struct Point {}

@[params]
struct Look {
	thin bool
}

fn draw(mut p Point, at map[string]int, look Look) {}

fn draw_all(points ...Point) {}

fn draw_nothing() {}

fn main() {
	dra
}
`
	for option, want := range map[bool]map[string]string{
		false: {"draw": "draw($1)$0", "draw_all": "draw_all($1)$0", "draw_nothing": "draw_nothing()"},
		true:  {"draw": "draw(mut ${1:p Point}, ${2:at map[string]int})$0", "draw_all": "draw_all(${1:points ...Point})$0", "draw_nothing": "draw_nothing()"},
	} {
		c := start(t, project, map[string]any{"snippets": true, "placeholders": option})
		c.open("main.v")
		_, items := c.complete("main.v", "\tdra|\n")
		for name, text := range want {
			if it := items[name]; it.TextEdit == nil || it.TextEdit.NewText != text {
				t.Errorf("with the option %v, %s writes %+v; want %s", option, name, it.TextEdit, text)
			}
		}
	}
}

func TestSignature(t *testing.T) {
	c := start(t, demo, nil)
	c.open("main.v")
	c.edit("main.v", "\tcfg.sizes << 3\n", "\tcfg.sizes << 3\n\tarea_of(Config{name: 'a, b'}, \n")
	for mark, active := range map[string]int{"\tarea_of(|Config": 0, "\tarea_of(Con|fig": 0, "'a, b'}, |\n": 1} {
		var h *lsp.SignatureHelp
		c.call("textDocument/signatureHelp", c.at("main.v", mark), &h)
		if h == nil || len(h.Signatures) != 1 {
			t.Errorf("%q: no signature", mark)
			continue
		}
		s := h.Signatures[0]
		c.equal(mark, []any{s.Label, h.ActiveParameter}, []any{"fn area_of(c Config, scale int) !int", active})
		var params []string
		for _, p := range s.Parameters {
			params = append(params, s.Label[p.Label[0]:p.Label[1]])
		}
		c.equal("parameters", params, []string{"c Config", "scale int"})
	}
}

// apply returns the open files after a rename.
func (c *client) rename(name, mark, to string) (map[string]string, error) {
	c.t.Helper()
	var e lsp.WorkspaceEdit
	if err := c.try("textDocument/rename", with(c.at(name, mark), "newName", to), &e); err != nil {
		return nil, err
	}
	return c.after(&e), nil
}

// after returns the files that an edit changes, as they are then.
func (c *client) after(e *lsp.WorkspaceEdit) map[string]string {
	all := maps.Clone(e.Changes)
	for _, d := range e.DocumentChanges {
		if all == nil {
			all = map[string][]lsp.TextEdit{}
		}
		all[d.TextDocument.URI] = d.Edits
	}
	out := map[string]string{}
	for uri, edits := range all {
		path, _ := pathOf(uri)
		rel, _ := filepath.Rel(c.dir, path)
		rel = filepath.ToSlash(rel)
		src, open := c.texts[rel]
		if !open {
			b, _ := os.ReadFile(path)
			src = string(b)
		}
		l := text.NewLines(src)
		slices.SortFunc(edits, func(a, b lsp.TextEdit) int {
			return l.Offset(b.Range.Start.Line, b.Range.Start.Character) - l.Offset(a.Range.Start.Line, a.Range.Start.Character)
		})
		for _, e := range edits {
			src = src[:l.Offset(e.Range.Start.Line, e.Range.Start.Character)] + e.NewText + src[l.Offset(e.Range.End.Line, e.Range.End.Character):]
		}
		out[rel] = src
	}
	return out
}

func TestCodeActions(t *testing.T) {
	const archive = `
-- v.mod --
Module { name: 'app' }
-- main.v --
module main

import os
import tools

fn main() {
	list := [1]
	tools.add(list)
	println(rand.int())
}
-- tools/tools.v --
module tools

pub fn add(list []int) {
	list << 1
}
`
	for _, versions := range []bool{false, true} {
		c := startWith(t, archive, nil, map[string]any{"workspaceEdit": map[string]any{"documentChanges": versions}})
		c.open("main.v")
		c.open("tools/tools.v")
		c.edit("main.v", "println(rand.int())", "println(rand.int() + 1)")
		c.problems("main.v", "3: module `os` is imported but never used", "9: undefined name `rand`")
		ask := func(name, mark string, context map[string]any) (list []lsp.CodeAction) {
			p := c.at(name, mark)
			p["range"] = lsp.Range{Start: p["position"].(lsp.Position), End: p["position"].(lsp.Position)}
			delete(p, "position")
			c.call("textDocument/codeAction", with(p, "context", context), &list)
			return list
		}
		titles := func(list []lsp.CodeAction) (out []string) {
			for _, a := range list {
				out = append(out, a.Kind+": "+a.Title)
			}
			return out
		}

		got := ask("main.v", "println(ra|nd", map[string]any{"triggerKind": 2})
		c.equal("at the cursor", titles(got), []string{"quickfix: Import `rand`"})
		src := c.texts["main.v"]
		c.equal("edit", c.after(got[0].Edit), map[string]string{"main.v": strings.Replace(src, "import tools\n", "import tools\nimport rand\n", 1)})
		c.mu.Lock()
		told := c.diags[c.uri("main.v")].Diagnostics
		c.mu.Unlock()
		c.equal("what it solves", got[0].Diagnostics, told[1:])
		if !got[0].IsPreferred {
			t.Error("the only import there can be is not preferred")
		}
		if d := got[0].Edit.DocumentChanges; versions && (len(d) != 1 || d[0].TextDocument.Version == nil || *d[0].TextDocument.Version != c.version) || !versions && d != nil {
			t.Errorf("got the changes %+v", d)
		}

		c.equal("nothing wrong", titles(ask("main.v", "fn ma|in", map[string]any{"triggerKind": 2})), []string(nil))
		c.equal("of another kind", titles(ask("main.v", "println(ra|nd", map[string]any{"only": []string{"refactor"}})), []string(nil))
		got = ask("main.v", "fn ma|in", map[string]any{"only": []string{"source"}})
		c.equal("source", titles(got), []string{"source.organizeImports: Organize imports"})
		c.equal("organized", c.after(got[0].Edit), map[string]string{"main.v": strings.NewReplacer("import os\n", "", "import tools\n", "import tools\nimport rand\n").Replace(src)})

		got = ask("tools/tools.v", "li|st << 1", map[string]any{"triggerKind": 1})
		c.equal("several files", titles(got), []string{"quickfix: Declare `list` with `mut` (and 2 more changes)"})
		c.equal("their edits", c.after(got[0].Edit), map[string]string{
			"main.v":        strings.NewReplacer("list :=", "mut list :=", "add(list)", "add(mut list)").Replace(src),
			"tools/tools.v": strings.Replace(c.texts["tools/tools.v"], "add(list", "add(mut list", 1),
		})
	}
}

// TestFill gives the options of a call that are missing.
func TestFill(t *testing.T) {
	const project = `
-- main.v --
@[params]
struct Look {
	thin bool
	size int
}

fn draw(look Look) {}

fn main() {
	size := 2
	draw(thin: true)
}
`
	c := start(t, project, nil)
	c.open("main.v")
	for _, only := range [][]string{nil, {"refactor"}, {"refactor.rewrite"}, {"quickfix"}} {
		p := c.at("main.v", "tr|ue")
		p["range"] = lsp.Range{Start: p["position"].(lsp.Position), End: p["position"].(lsp.Position)}
		delete(p, "position")
		var list []lsp.CodeAction
		c.call("textDocument/codeAction", with(p, "context", map[string]any{"only": only, "triggerKind": 2}), &list)
		if len(only) > 0 && only[0] == "quickfix" {
			c.equal("of another kind", len(list), 0)
			continue
		}
		if len(list) != 1 {
			t.Fatalf("got %v", list)
		}
		c.equal("title and kind", list[0].Title+", "+list[0].Kind, "Fill Look, refactor.rewrite")
		c.equal("edit", c.after(list[0].Edit), map[string]string{"main.v": strings.Replace(c.texts["main.v"], "thin: true", "thin: true, size: size", 1)})
	}
}

func TestRename(t *testing.T) {
	c := start(t, demo, nil)
	c.open("main.v")
	c.open("shapes/shapes.v")
	b, _ := os.ReadFile(filepath.Join(c.dir, "shapes", "shapes_test.v"))
	tests := []struct {
		file, mark, to string
		want           map[string][]string // pairs of old and new text by file
	}{
		{"shapes/shapes.v", "return s.si|ze", "side", map[string][]string{
			"main.v":               {"Square{size: size}", "Square{side: size}"},
			"shapes/shapes.v":      {"\tsize int", "\tside int", "s.size * s.size", "s.side * s.side"},
			"shapes/shapes_test.v": {"size: 2", "side: 2"},
		}},
		{"main.v", "tot|al := area_of", "sum", map[string][]string{
			"main.v": {"total := area_of", "sum := area_of", "'${total} ", "'${sum} "},
		}},
		{"main.v", "Kind.ro|und", "curved", map[string][]string{
			"main.v": {"Kind.round", "Kind.curved"}, "shapes/shapes.v": {"\tround", "\tcurved"},
		}},
	}
	for _, tt := range tests {
		got, err := c.rename(tt.file, tt.mark, tt.to)
		if err != nil {
			t.Errorf("%s: %v", tt.mark, err)
			continue
		}
		want := map[string]string{}
		for name, pairs := range tt.want {
			src, open := c.texts[name]
			if !open {
				src = string(b)
			}
			want[name] = strings.NewReplacer(pairs...).Replace(src)
		}
		c.equal(tt.mark, got, want)
	}
	for _, tt := range [][3]string{
		{"mut tot|al", "size", "already exists"},
		{"mut tot|al", "fn", "word of the language"},
		{"mut tot|al", "1a", "not a valid name"},
		{"struct Con|fig", "config", "capital letter"},
		{"cfg.name.to_up|per", "upper", "outside of this project"},
		{"import sha|pes", "forms", "directory"},
		{"fn ma|in()", "start", "meaning of its own"},
		{"cfg.sizes <|< 3", "x", "no known name"},
	} {
		if _, err := c.rename("main.v", tt[0], tt[1]); err == nil || !strings.Contains(err.Error(), tt[2]) {
			t.Errorf("%s to %s: got %v, want %q", tt[0], tt[1], err, tt[2])
		}
	}
	var r lsp.PrepareRenameResult
	c.call("textDocument/prepareRename", c.at("main.v", "area_|of(cfg"), &r)
	c.equal("placeholder", []string{r.Placeholder, c.show(c.uri("main.v"), r.Range)}, []string{"area_of", "main.v:29:area_of"})
}

// TestInterfaces checks that a method keeps its name in the interfaces it serves and
// in the other types that implement them.
func TestInterfaces(t *testing.T) {
	c := start(t, `
-- v.mod --
Module {}
-- plug/plug.v --
module plug

pub interface Plugin {
	setup() !
	stop(reason string)
}
-- main.v --
module main

import plug

struct Clock {}

fn (c Clock) setup() ! {}

fn (c Clock) stop(reason string) {}

struct Base {}

fn (b Base) stop(reason string) {}

struct Timer {
	Base
}

fn (t Timer) setup() ! {}

struct Engine {}

fn (e Engine) stop() {}

struct Fault {}

fn (f Fault) msg() string {
	return ''
}

fn (f Fault) code() int {
	return 1
}

fn run(p plug.Plugin) {
	p.stop('')
}

fn call[T](x T) {
	x.stop('')
}

fn main() {
	run(Clock{})
	run(Timer{})
	call(Clock{})
	Engine{}.stop()
	println(Fault{}.msg())
}
`, nil)
	c.open("main.v")
	c.open("plug/plug.v")
	c.problems("main.v")
	src := c.texts["main.v"]
	got, err := c.rename("main.v", "(c Clock) st|op", "halt")
	if err != nil {
		t.Fatal(err)
	}
	c.equal("rename", got, map[string]string{
		"main.v":      strings.NewReplacer("Clock) stop", "Clock) halt", "Base) stop", "Base) halt", "p.stop", "p.halt").Replace(src),
		"plug/plug.v": strings.Replace(c.texts["plug/plug.v"], "stop", "halt", 1),
	})
	c.wait("a warning about the generic function", func() bool {
		return slices.ContainsFunc(c.messages, func(m string) bool { return strings.Contains(m, "1 place") && strings.Contains(m, "main.v:40") })
	})
	if got, err = c.rename("main.v", "(e Engine) st|op", "halt"); err != nil || strings.Count(got["main.v"], "halt") != 2 {
		t.Errorf("Engine stands on its own, but got %v, %v", got, err)
	}
	if _, err = c.rename("main.v", "(f Fault) ms|g", "text"); err == nil || !strings.Contains(err.Error(), "builtin.IError") {
		t.Errorf("a method that errors need gave %v", err)
	}
	for mark, want := range map[string][]string{
		"p plug.Plu|gin":     {"main.v:5:Clock", "main.v:15:Timer"},
		"struct Clo|ck":      {"plug/plug.v:3:Plugin"},
		"struct Eng|ine":     {},
		"struct Fau|lt":      {"builtin.v:4:IError"},
		"\tp.st|op":          {"main.v:13:stop", "main.v:9:stop"},
		"(t Timer) se|tup()": {"plug/plug.v:4:setup"},
	} {
		slices.Sort(want)
		c.equal("implementations at "+mark, c.locations("textDocument/implementation", c.at("main.v", mark)), want)
	}
}

// TestAttributes covers attributes that structs declare, and the code that reads
// them at compile time.
func TestAttributes(t *testing.T) {
	c := start(t, `
-- v.mod --
Module {}
-- bot/bot.v --
module bot

// Declare gives a command its name.
@[attribute]
pub struct Declare {
pub:
	name        string
	description string
}

@[attribute]
pub struct Label {
pub:
	text string
}

pub struct Client {}

pub fn add[T](x T) {
	$for a in T.attributes {
		$if a is Declare {
			println(a.name)
		}
	}
	$if x is string {
		println(x.len)
	}
}
-- main.v --
module main

import bot

@[bot.Declare(name: 'ping', description: 'Says pong')]
struct Ping {
	text string @[bot.Label: 'Text'; required]
}

@[inline]
fn main() {
	bot.add(Ping{text: 'a'})
}
`, nil)
	c.open("main.v")
	c.open("bot/bot.v")
	c.problems("main.v")
	c.problems("bot/bot.v")
	c.equal("definition of an attribute", c.locations("textDocument/definition", c.at("main.v", "bot.Decl|are")), []string{"bot/bot.v:5:Declare"})
	c.equal("definition of its field", c.locations("textDocument/definition", c.at("main.v", "descr|iption:")), []string{"bot/bot.v:8:description"})
	c.equal("definition in a compile-time branch", c.locations("textDocument/definition", c.at("bot/bot.v", "println(a.na|me)")), []string{"bot/bot.v:7:name"})
	c.equal("references to a field", c.locations("textDocument/references", with(c.at("bot/bot.v", "\tna|me "), "context", map[string]any{"includeDeclaration": true})),
		[]string{"bot/bot.v:22:name", "bot/bot.v:7:name", "main.v:5:name"})
	var h *lsp.Hover
	c.call("textDocument/hover", c.at("bot/bot.v", "println(x.le|n)"), &h)
	if h == nil || !strings.Contains(h.Contents.Value, "len int") {
		t.Errorf("hover on a narrowed parameter: %v", h)
	}
	for _, tt := range []struct {
		old, typed string
		want       []string
	}{
		{"@[inline]", "@[inl|]", []string{"ignore_overflow", "inline", "noinline"}},
		{"@[inline]", "@[bo|]", []string{"bot", "cbor", "cbor_rename_all"}},
		{"@[inline]", "@[bot.|]", []string{"Declare", "Label"}},
		{"@[inline]", "@[bot.Declare(|)]", []string{"description", "name"}},
		{"@[inline]", "@[bot.Declare(name: '', |)]", []string{"description"}},
		{"@[inline]", "@[bot.De|", []string{"Declare"}},
		{"@[inline]", "@[deprecated: 'inl|']", nil},
	} {
		text := strings.Replace(tt.typed, "|", "", 1)
		c.edit("main.v", tt.old, text)
		labels, _ := c.complete("main.v", tt.typed+"\nfn main")
		slices.Sort(labels)
		c.equal(tt.typed, labels, tt.want)
		c.edit("main.v", text+"\nfn main", tt.old+"\nfn main")
	}
}

func TestSymbols(t *testing.T) {
	c := start(t, demo, map[string]any{"inlayHints": true})
	c.open("main.v")
	var list []lsp.DocumentSymbol
	c.call("textDocument/documentSymbol", c.at("main.v", "|module main"), &list)
	var names []string
	for _, s := range list {
		names = append(names, s.Name)
		for _, m := range s.Children {
			names = append(names, s.Name+"."+m.Name)
		}
	}
	c.equal("symbols", names, []string{"Config", "Config.name", "Config.sizes", "area_of", "main"})

	var found []lsp.SymbolInformation
	c.call("workspace/symbol", map[string]any{"query": "squ"}, &found)
	if len(found) == 0 || found[0].Name != "Square" || c.show(found[0].Location.URI, found[0].Location.Range) != "shapes/shapes.v:13:Square" {
		t.Errorf("workspace symbols: %v", found)
	}

	var hints []lsp.InlayHint
	whole := map[string]any{"textDocument": map[string]any{"uri": c.uri("main.v")}, "range": lsp.Range{End: lsp.Position{Line: 99}}}
	c.call("textDocument/inlayHint", whole, &hints)
	if len(hints) == 0 {
		t.Error("no inlay hints")
	}
	var tokens lsp.SemanticTokens
	c.call("textDocument/semanticTokens/full", whole, &tokens)
	if len(tokens.Data) == 0 || len(tokens.Data)%5 != 0 {
		t.Errorf("%d numbers of semantic tokens", len(tokens.Data))
	}
	var folds []lsp.FoldingRange
	c.call("textDocument/foldingRange", whole, &folds)
	if len(folds) < 3 {
		t.Errorf("folding ranges: %v", folds)
	}
}

// TestCancel sends requests and takes them back at once. Each must be answered,
// whatever the outcome.
func TestCancel(t *testing.T) {
	c := start(t, demo, nil)
	c.open("main.v")
	for i := range 50 {
		id := fmt.Sprintf("c%d", i)
		c.conn.Request(id, "workspace/symbol", map[string]any{"query": "a"})
		c.notify("$/cancelRequest", map[string]any{"id": id})
	}
	for i := range 50 {
		err := c.answer(fmt.Sprintf("c%d", i), "workspace/symbol", nil)
		var e *lsp.Error
		if err != nil && (!errors.As(err, &e) || e.Code != lsp.RequestCancelled) {
			t.Fatal(err)
		}
	}
}

// TestTyping edits and asks at the same time, as an editor does.
func TestTyping(t *testing.T) {
	c := start(t, demo, nil)
	c.open("main.v")
	c.open("shapes/shapes.v")
	n := 0
	for i := range 60 {
		old, new := "cfg.sizes << 3", "cfg.sizes << 3 + 1"
		if i%2 == 1 {
			old, new = new, old
		}
		c.edit("main.v", old, new)
		for _, m := range []string{"hover", "completion", "references", "documentSymbol", "semanticTokens/full", "rename"} {
			p := with(c.at("main.v", "tot|al := area_of"), "newName", "sum")
			c.conn.Request(fmt.Sprintf("t%d", n), "textDocument/"+m, with(p, "context", map[string]any{}))
			n++
		}
	}
	for i := range n {
		err := c.answer(fmt.Sprintf("t%d", i), "a request", nil)
		var e *lsp.Error
		if err != nil && (!errors.As(err, &e) || e.Code != lsp.ContentModified) { // a rename overtaken by an edit
			t.Fatal(err)
		}
	}
	c.edit("main.v", "cfg.sizes << 3", "cfg.sizes << nope")
	c.problems("main.v", "28: undefined name `nope`")
}

func TestURIs(t *testing.T) {
	for uri, want := range map[string]string{
		"file:///c%3A/a%20b/%C3%B1.v":     "C:/a b/ñ.v",
		"file:///C:/a%23b.v":              "C:/a#b.v",
		"file://wsl%24/Ubuntu/home/a.v":   "//wsl$/Ubuntu/home/a.v",
		"file://wsl.localhost/Ubuntu/a.v": "//wsl.localhost/Ubuntu/a.v",
		"untitled:Untitled-1":             "",
		"file://":                         "",
		"file:///a%zz":                    "",
	} {
		if runtime.GOOS != "windows" && strings.Contains(want, ":") {
			continue
		}
		got, ok := pathOf(uri)
		if ok != (want != "") || ok && filepath.ToSlash(got) != want && filepath.ToSlash(got) != want[1:] {
			t.Errorf("%s: got %q, want %q", uri, got, want)
		}
	}
}

// TestCapitals opens a file by a name that differs from that on the disk by its
// capitals. It is the same file, and the editor must hear of it by its own name.
func TestCapitals(t *testing.T) {
	if runtime.GOOS != "windows" && runtime.GOOS != "darwin" {
		t.Skip("those are two files here")
	}
	c := start(t, demo, nil)
	c.open("main.v")
	b, err := os.ReadFile(filepath.Join(c.dir, "shapes", "shapes.v"))
	if err != nil {
		t.Fatal(err)
	}
	c.openAs("shapes/Shapes.v", string(b))
	var edit lsp.WorkspaceEdit
	c.call("textDocument/rename", with(c.at("shapes/Shapes.v", "return s.si|ze"), "newName", "side"), &edit)
	if len(edit.Changes[c.uri("shapes/Shapes.v")]) != 3 || len(edit.Changes[c.uri("shapes/shapes.v")]) > 0 {
		t.Errorf("changes: %v", edit.Changes)
	}
}

// TestManifest opens v.mod, which some editors send although it is not V code.
func TestManifest(t *testing.T) {
	c := start(t, demo, nil)
	c.openAs("v.mod", "Module {\n\tname: 'demo'\n\tversion: 1.2.3.4 )\n}\n") // no V
	c.open("main.v")
	c.edit("main.v", "import shapes", "import nothing") // publishes main.v before v.mod
	c.edit("main.v", "import nothing", "import shapes")
	c.problems("main.v")
	c.notify("textDocument/didClose", map[string]any{"textDocument": map[string]any{"uri": c.uri("main.v")}})
	c.open("shapes/shapes.v")
	c.problems("shapes/shapes.v")
	var folds []lsp.FoldingRange
	c.call("textDocument/foldingRange", c.at("v.mod", "na|me"), &folds)
	c.mu.Lock()
	defer c.mu.Unlock()
	if d := c.diags[c.uri("v.mod")].Diagnostics; len(d) > 0 || len(folds) > 0 {
		t.Errorf("it was taken for V: %v %v", d, folds)
	}
}

// TestSubdirs has a module whose files are in several folders.
func TestSubdirs(t *testing.T) {
	c := start(t, `
-- v.mod --
Module {
	name: 'site'
	subdirs: ['repo']
}
-- main.v --
module main

fn main() {
	println(open_repo('x').name)
}

fn own() int {
	return 1
}
-- repo/repo.v --
module main

struct Repo {
	name string
}

fn open_repo(name string) Repo {
	return Repo{
		name: name
	}
}
-- repo/deep/deep_test.v --
module main

fn test_repo() {
	assert open_repo('y').name == 'y' && own() == 1
}
`, nil)
	files := []string{"main.v", "repo/repo.v", "repo/deep/deep_test.v"}
	for _, f := range append(files, "v.mod") {
		c.open(f)
	}
	for _, f := range files {
		c.problems(f)
	}
	c.equal("definition", c.locations("textDocument/definition", c.at("main.v", "open|_repo")), []string{"repo/repo.v:7:open_repo"})
	c.equal("references", c.locations("textDocument/references", with(c.at("main.v", "open|_repo"), "context", map[string]any{"includeDeclaration": true})),
		[]string{"main.v:4:open_repo", "repo/deep/deep_test.v:4:open_repo", "repo/repo.v:7:open_repo"})
	changed, err := c.rename("repo/repo.v", "\tna|me string\n", "title")
	if err != nil || !strings.Contains(changed["main.v"], "('x').title") || !strings.Contains(changed["repo/deep/deep_test.v"], "('y').title") {
		t.Errorf("rename: %v, %v", changed, err)
	}

	c.edit("repo/repo.v", "fn open_repo", "fn get_repo")
	c.problems("main.v", "4: undefined name `open_repo`")
	c.problems("repo/deep/deep_test.v", "4: undefined name `open_repo`")
	c.edit("repo/repo.v", "fn get_repo", "fn open_repo")
	c.problems("main.v")

	c.edit("v.mod", "['repo']", "[]")
	c.problems("main.v", "4: undefined name `open_repo`")
	c.problems("repo/repo.v")
	c.edit("v.mod", "[]", "['repo']")
	for _, f := range files {
		c.problems(f)
	}

	// A folder that appears belongs to the module too.
	added := filepath.Join(c.dir, "repo", "late", "late.v")
	c.edit("main.v", "return 1", "return late()")
	c.problems("main.v", "8: undefined name `late`")
	os.MkdirAll(filepath.Dir(added), 0o755)
	os.WriteFile(added, []byte("module main\n\nfn late() int {\n\treturn 2\n}\n"), 0o644)
	c.notify("workspace/didChangeWatchedFiles", map[string]any{"changes": []any{map[string]any{"uri": c.uri("repo/late/late.v"), "type": 1}}})
	c.problems("main.v")
}

// TestLinkedModule works on a module that `v link` installed.
func TestLinkedModule(t *testing.T) {
	c := start(t, `
-- lib/v.mod --
Module { name: 'lib' }
-- lib/lib.v --
module lib

pub fn one() int {
	return 1
}
-- app/v.mod --
Module { name: 'app' }
-- app/main.v --
module main

import mylib

fn main() {
	println(mylib.one())
}
`, nil)
	modules := filepath.Join(c.dir, "no_modules") // the $VMODULES of start
	os.MkdirAll(modules, 0o755)
	if err := os.Symlink(filepath.Join(c.dir, "lib"), filepath.Join(modules, "mylib")); err != nil {
		t.Skip(err)
	}
	c.open("app/main.v")
	c.problems("app/main.v")
	c.open("lib/lib.v")
	c.equal("definition", c.locations("textDocument/definition", c.at("app/main.v", "mylib.o|ne")), []string{"lib/lib.v:3:one"})
	c.edit("lib/lib.v", "fn one", "fn two") // not saved
	c.problems("app/main.v", "6: module `mylib` has no `one`")
}
