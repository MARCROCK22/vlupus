package main

import (
	"encoding/json"
	"fmt"
	"io"
	"log"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"sync"
	"unicode/utf8"

	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/server"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// formats checks that the edits of the server turn each file into what `v fmt` prints.
func init() { tracks["actions-format"] = formats }

// client is an editor that asks a server for one thing at a time.
type client struct {
	conn    *lsp.Conn
	last    int
	answers chan *lsp.Message
}

func newClient(vroot string) *client {
	fromServer, toClient := io.Pipe()
	fromClient, toServer := io.Pipe()
	s := server.New(lsp.NewConn(fromClient, toClient), log.New(io.Discard, "", 0), "judge", server.Options{VRoot: vroot})
	go s.Run()
	c := &client{conn: lsp.NewConn(fromServer, toServer), answers: make(chan *lsp.Message, 1)}
	go func() { // what the server says by itself does not matter, but it has to be read
		defer close(c.answers)
		for {
			m, err := c.conn.Read()
			if err != nil {
				return
			}
			if m.Method == "" {
				c.answers <- m
			}
		}
	}()
	c.ask("initialize", map[string]any{"capabilities": map[string]any{}}, nil)
	c.conn.Notify("initialized", map[string]any{})
	return c
}

func (c *client) ask(method string, params, to any) error {
	c.last++
	id := fmt.Sprint(c.last)
	if err := c.conn.Request(id, method, params); err != nil {
		return err
	}
	m, ok := <-c.answers
	switch {
	case !ok:
		return io.ErrUnexpectedEOF
	case m.Error != nil:
		return m.Error
	case to == nil:
		return nil
	}
	return json.Unmarshal(m.Result, to)
}

// format asks for the edits of a file that has some text, and makes them.
func (c *client) format(path, text string) (string, []lsp.TextEdit, error) {
	doc := map[string]any{"uri": "file://" + path, "languageId": "v", "version": 1, "text": text}
	c.conn.Notify("textDocument/didOpen", map[string]any{"textDocument": doc})
	var edits []lsp.TextEdit
	err := c.ask("textDocument/formatting", map[string]any{"textDocument": doc, "options": map[string]any{"tabSize": 4}}, &edits)
	c.conn.Notify("textDocument/didClose", map[string]any{"textDocument": doc})
	if err != nil {
		return "", nil, err
	}
	var b strings.Builder
	at := 0
	for _, e := range edits { // they are in order, and there is only one
		from, to := offset(text, e.Range.Start), offset(text, e.Range.End)
		if from < at || to < from {
			return "", nil, fmt.Errorf("bad edit %v", e.Range)
		}
		b.WriteString(text[at:from])
		b.WriteString(e.NewText)
		at = to
	}
	return b.String() + text[at:], edits, nil
}

// offset finds a position as the protocol defines it: lines end with \n, \r\n or \r, and
// columns count UTF-16 units. It is -1 if there is no such place.
func offset(text string, p lsp.Position) int {
	at := 0
	for range p.Line {
		i := strings.IndexAny(text[at:], "\r\n")
		if i < 0 {
			return -1
		}
		if at += i + 1; text[at-1] == '\r' && strings.HasPrefix(text[at:], "\n") {
			at++
		}
	}
	for units := 0; units < int(p.Character); units++ {
		r, size := utf8.DecodeRuneInString(text[at:])
		if size == 0 || r == '\n' || r == '\r' {
			return -1
		}
		if r > 0xffff {
			units++
		}
		at += size
	}
	return at
}

func formats(c *corpus, r *report) error {
	v, err := newCompiler(c.root)
	if err != nil {
		return err
	}
	// The formatter is of code that nobody changes: V builds it again if a file of it does.
	tool := compiler{root: c.root, longest: usual}
	build := exec.Command(filepath.Join(c.root, "v"), "-o", tool.formatter(), "cmd/tools/vfmt.v")
	build.Dir = c.root
	if out, err := build.CombinedOutput(); err != nil {
		return fmt.Errorf("the formatter of V cannot be built: %s", out)
	}
	sample := filepath.Join(c.root, "vlib", "os", "os.c.v")
	if out, err := exec.Command(filepath.Join(c.root, "v"), "fmt", sample).Output(); err != nil {
		return err
	} else if text, complaint := tool.format(sample); text != string(out) || text == "" {
		return fmt.Errorf("the formatter of V does not say the same by itself: %s", complaint)
	}
	clients := make(chan *client, runtime.GOMAXPROCS(0))
	for range cap(clients) {
		clients <- newClient(c.root)
	}
	var alone sync.RWMutex
	c.each(func(path string) {
		cl := <-clients
		defer func() { clients <- cl }()
		b, err := os.ReadFile(path)
		if err != nil {
			r.bad("unreadable", c.rel(path), "%v", err)
			return
		}
		src := string(b)
		if syntax.Parse(src).Generated { // V reads the files next to it too
			alone.Lock()
			defer alone.Unlock()
		} else {
			alone.RLock()
			defer alone.RUnlock()
		}
		at := len(src) * 2 / 3
		for at > 0 && !utf8.RuneStart(src[at]) {
			at--
		}
		for what, text := range map[string]string{"as it is": src, "untidy": untidy(src, " ", "\n"), "flat with \\r\\n": untidy(src, "", "\r\n"), "cut": src[:at]} {
			formatOne(c, r, v, tool, cl, path, src, what, text)
		}
	})
	return nil
}

// formatOne compares what the server does to a text that is not saved with what V prints for
// a file that has it.
func formatOne(c *corpus, r *report, v, tool compiler, cl *client, path, src, what, text string) {
	in := v.in(c, path)
	write := func(text string) {
		if err := os.WriteFile(in, []byte(text), 0o644); err != nil {
			panic(err)
		}
	}
	if text != src {
		write(text)
	}
	want, complaint := tool.format(in)
	if text != src {
		write(src)
	}
	if strings.Contains(text, "\r\n") {
		want = strings.ReplaceAll(strings.ReplaceAll(want, "\r\n", "\n"), "\n", "\r\n")
	}
	got, edits, err := cl.format(in, text)
	if err == nil && got != want && len(edits) > 0 {
		// Two programs of V that start in the same instant write in the same file.
		if got, edits, err = cl.format(in, text); err == nil && got == want {
			r.ok("format, "+what+": the second time", 1)
			return
		}
	}
	accepted := func() bool {
		write(text)
		defer write(src)
		return tool.parses(in)
	}
	where := c.rel(path)
	switch e, _ := err.(*lsp.Error); {
	case err != nil && (e == nil || e.Code != lsp.RequestFailed):
		r.bad("format, "+what+": the server fails", where, "%v", err)
	case err != nil && complaint == "":
		r.bad("format, "+what+": V formats what the server says it cannot", where, "%v", err)
	case complaint != "" && (err != nil || len(edits) == 0):
		r.ok("format, "+what+": no edits, V cannot either", 1)
		if what == "as it is" {
			line, _, _ := strings.Cut(strings.TrimSpace(strings.TrimPrefix(complaint, in)), "\n")
			r.miss("V cannot format it", where, "%s", line)
		}
	case complaint != "":
		r.bad("format, "+what+": edits for what V refuses", where, "%s", complaint)
	case got == want && got == text:
		r.ok("format, "+what+": nothing to change", 1)
	case got == want:
		r.ok("format, "+what, 1)
	case len(edits) == 0 && !accepted():
		r.ok("format, "+what+": no edits, V loses some of what it does not understand", 1)
	case len(edits) == 0:
		why := "no reason"
		if errs := syntax.Parse(text).Errors(); len(errs) > 0 {
			line := text[strings.LastIndexByte(text[:errs[0].Pos], '\n')+1:]
			line, _, _ = strings.Cut(line, "\n")
			why = fmt.Sprintf("%s in %.200q", errs[0].Msg, line)
			if len(strings.Fields(lineComment.ReplaceAllString(text[errs[0].End:], ""))) < 2 {
				why = "at the end of the text, " + why
			}
		}
		r.bad("format, "+what+": no edits", where, "%s", why)
	default:
		r.bad("format, "+what, where, "%s", difference(got, want))
	}
}

var lineComment = regexp.MustCompile(`//.*`)

// parses reports whether V understands a file.
func (v compiler) parses(path string) bool {
	return exec.Command(filepath.Join(v.root, "v"), "-check-syntax", path).Run() == nil
}

func (v compiler) formatter() string { return filepath.Join(v.root, "cmd", "tools", "vfmt") }

// format returns what `v fmt` prints for a file, or what it complains about. It starts by
// itself the program that V starts for each file, which leaves the text in another file.
func (v compiler) format(path string) (out, complaint string) {
	cmd := exec.Command(v.formatter(), "fmt", "-worker", path)
	cmd.Dir = filepath.Dir(path)
	cmd.Env = append(os.Environ(), "VEXE="+filepath.Join(v.root, "v"))
	said, err := cmd.CombinedOutput()
	_, file, ok := strings.Cut(string(said), "FORMATTED_FILE: ")
	if err != nil || !ok {
		return "", strings.TrimSpace(string(said) + fmt.Sprint(err))
	}
	file = strings.TrimRight(file, "\r\n")
	defer os.Remove(file)
	text, err := os.ReadFile(file)
	if err != nil {
		return "", err.Error()
	}
	return string(text), ""
}

// untidy returns a text with something else for the tabs at the beginning of the lines, with
// spaces at the end of some and letters that take two units in others.
func untidy(text, tabs, end string) string {
	lines := strings.Split(strings.ReplaceAll(text, "\r\n", "\n"), "\n")
	for i, l := range lines {
		switch rest := strings.TrimLeft(l, "\t"); rest {
		case "":
			continue
		case l:
		default:
			l = tabs + rest
		}
		switch i % 7 {
		case 2:
			l = "  " + l + " "
		case 5:
			if strings.HasSuffix(l, "{") || strings.HasSuffix(l, "}") || strings.HasSuffix(l, ")") {
				l += " // é𝄞 ñ"
			}
		}
		lines[i] = l
	}
	return strings.Join(lines, end)
}

// difference shows the first line where two texts are not the same.
func difference(got, want string) string {
	a, b := strings.SplitAfter(got, "\n"), strings.SplitAfter(want, "\n")
	for i := range min(len(a), len(b)) {
		if a[i] != b[i] {
			return fmt.Sprintf("line %d is %.200q, V has %.200q", i+1, a[i], b[i])
		}
	}
	return fmt.Sprintf("%d lines, V has %d", len(a), len(b))
}
