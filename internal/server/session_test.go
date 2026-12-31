package server

import (
	"encoding/json"
	"fmt"
	"maps"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
)

// TestFoldersOfLibrary closes the folder that a file is in, which then is of an installed
// module, and only its syntax matters.
func TestFoldersOfLibrary(t *testing.T) {
	c := start(t, demo+"-- no_modules/other/other.v --\nmodule other\n\nfn other() {\n\tprintln(nope)\n}\n", nil)
	c.open("main.v")
	c.problems("main.v")
	c.open("no_modules/other/other.v")
	c.problems("no_modules/other/other.v", "4: undefined name `nope`")
	c.notify("workspace/didChangeWorkspaceFolders", map[string]any{"event": map[string]any{
		"added": []any{map[string]any{"uri": c.uri("shapes")}}, "removed": []any{map[string]any{"uri": c.uri("")}},
	}})
	c.edit("main.v", "cfg.sizes << 3", "cfg.sizes << 4")
	c.problems("no_modules/other/other.v")
}

// TestToldAgain does things to a file whose text stays the same while the server is busy with
// another one. An editor can forget the problems of what it closes, and take no notice of
// those of an old version, so it has to be told them again.
func TestToldAgain(t *testing.T) {
	for what, do := range map[string]func(c *client){
		"closed and opened": func(c *client) {
			c.notify("textDocument/didClose", map[string]any{"textDocument": map[string]any{"uri": c.uri("main.v")}})
			c.openAs("main.v", c.texts["main.v"])
		},
		"another version": func(c *client) { c.edit("main.v", "nope", "nope") },
	} {
		t.Run(what, func(t *testing.T) {
			c := start(t, demo, nil)
			c.open("shapes/shapes.v")
			c.open("main.v")
			c.edit("main.v", "cfg.sizes << 3", "cfg.sizes << nope")
			c.problems("shapes/shapes.v")
			c.problems("main.v", "28: undefined name `nope`")
			c.mu.Lock() // nothing is read, and the server cannot write what it finds
			for i := range 3 {
				c.edit("shapes/shapes.v", fmt.Sprintf("mut max := %d", i), fmt.Sprintf("mut max := %d", i+1))
				time.Sleep(50 * time.Millisecond)
			}
			do(c)
			version := c.version
			c.edit("shapes/shapes.v", "mut max := 3", "mut max := 4")
			c.mu.Unlock()
			c.wait("the diagnostics of the last version", func() bool {
				p := c.diags[c.uri("main.v")]
				return p.Version != nil && *p.Version == version && len(p.Diagnostics) == 1
			})
		})
	}
}

// TestInstancesAfterEdits changes the functions that call a generic one, and that one, and expects
// what is wrong with the types that it gets now.
func TestInstancesAfterEdits(t *testing.T) {
	c := start(t, `-- main.v --
struct User {
	name string
}

fn name[T](x T) string {
	return x.name
}

fn through[T](x T) string {
	return name(x)
}

fn main() {
	println(name(User{}))
	println(through(User{}))
}

fn other() {
	println(1)
}
`, nil)
	c.open("main.v")
	c.problems("main.v")
	const lacks = "6: `int` has no field or method `name`, when `T` is `int`"
	c.edit("main.v", "through(User{})", "through(1)")
	c.problems("main.v", lacks)
	c.edit("main.v", "println(1)", "println(through(2))")
	c.problems("main.v", lacks)
	c.edit("main.v", "return name(x)", "return ''")
	c.problems("main.v")
	c.edit("main.v", "return ''", "return x.str()")
	c.problems("main.v")
	c.edit("main.v", "return x.str()", "return x.nope")
	c.problems("main.v", "10: `int` has no field or method `nope`, when `T` is `int`")
	c.edit("main.v", "return x.nope", "return name(x)")
	c.problems("main.v", lacks)
	c.edit("main.v", "return x.name", "return x.nope")
	c.problems("main.v", "6: `User` has no field or method `nope`, when `T` is `User`")
	c.edit("main.v", "return x.nope", "return '${x}'")
	c.problems("main.v")
	c.edit("main.v", "return '${x}'", "return x.name")
	c.edit("main.v", "through(1)", "through(User{})")
	c.problems("main.v", lacks)
	c.edit("main.v", "println(through(2))", "")
	c.problems("main.v")
}

// session is an editor that does things at random.
type session struct {
	*client
	r    *rand.Rand
	disk map[string]string
	want map[string]string // the symbols that each request has to get
}

var sessionFiles = []string{"main.v", "shapes/shapes.v", "shapes/more.v", "extra/extra.v"}

var sessionPieces = []string{
	"", "\n", " ", "x", "é𝕍", "\r\n", "\tprintln('é𝕍')\n", "\ta := 1\n\tprintln(a)\n", "/* 𝕍 */", "\nfn other() int { return 1 }\n", "\n}\n", "'", "import extra\n",
	"module other\n", "\nstruct Added {\n\ta int\n}\n", "shapes.", "// é\n", "cfg.", "\nconst added = 2\n", "{", "(",
}

func (s *session) pick(list []string) string { return list[s.r.IntN(len(list))] }

func (s *session) change(name string, changes ...any) {
	s.version++
	s.notify("textDocument/didChange", map[string]any{"textDocument": map[string]any{"uri": s.uri(name), "version": s.version}, "contentChanges": changes})
}

func (s *session) told(names ...string) {
	var list []any
	for _, name := range names {
		list = append(list, map[string]any{"uri": s.uri(name), "type": 2})
	}
	s.notify("workspace/didChangeWatchedFiles", map[string]any{"changes": list})
}

func (s *session) write(name, src string) {
	path := filepath.Join(s.dir, filepath.FromSlash(name))
	os.MkdirAll(filepath.Dir(path), 0o755)
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		s.t.Fatal(err)
	}
	s.disk[name] = src
}

// edits returns some changes to a text, and what it is then.
func (s *session) edits(src string) (changes []any, now string) {
	for range 1 + s.r.IntN(3) {
		from := s.r.IntN(len(src) + 1)
		for from > 0 && from < len(src) && src[from]&0xC0 == 0x80 {
			from--
		}
		to := min(len(src), from+s.r.IntN(12)*s.r.IntN(2))
		for to < len(src) && src[to]&0xC0 == 0x80 {
			to++
		}
		if from > 0 && from < len(src) && src[from] == '\n' && src[from-1] == '\r' { // no position is there
			from--
		}
		if to > 0 && to < len(src) && src[to] == '\n' && src[to-1] == '\r' {
			to++
		}
		added := s.pick(sessionPieces)
		changes = append(changes, map[string]any{"range": lsp.Range{Start: position(src, from), End: position(src, to)}, "text": added})
		src = src[:from] + added + src[to:]
	}
	return changes, src
}

func (s *session) step() {
	name := s.pick(sessionFiles)
	src, open := s.texts[name]
	disk, there := s.disk[name]
	switch n := s.r.IntN(20); {
	case n < 9 && open:
		var changes []any
		changes, s.texts[name] = s.edits(src)
		s.change(name, changes...)
	case n < 11 && open:
		s.texts[name] = disk
		s.change(name, map[string]any{"text": disk})
	case n == 11 && open: // it is saved
		s.write(name, src)
		s.notify("textDocument/didSave", map[string]any{"textDocument": map[string]any{"uri": s.uri(name)}})
		s.told(name)
	case n == 12 && open:
		delete(s.texts, name)
		s.notify("textDocument/didClose", map[string]any{"textDocument": map[string]any{"uri": s.uri(name)}})
	case n < 15 && !open && there:
		s.openAs(name, disk)
	case n == 15: // another program writes it
		_, changed := s.edits(disk)
		s.write(name, changed)
		s.told(name)
	case n == 16 && there && name != "main.v":
		os.Remove(filepath.Join(s.dir, filepath.FromSlash(name)))
		delete(s.disk, name)
		s.told(name)
	case n > 16 && open:
		s.ask(name, src)
	}
	if s.r.IntN(4) == 0 {
		time.Sleep(time.Duration(s.r.IntN(40)) * time.Millisecond)
	}
}

// ask sends requests that nobody waits for.
func (s *session) ask(name, src string) {
	doc := map[string]any{"uri": s.uri(name)}
	at := position(src, s.r.IntN(len(src)+1))
	for _, method := range []string{"documentSymbol", "completion", "hover", "semanticTokens/full", "references"} {
		s.id++
		id := fmt.Sprint(s.id)
		s.conn.Request(id, "textDocument/"+method, map[string]any{"textDocument": doc, "position": at, "context": map[string]any{"includeDeclaration": true}})
		if s.r.IntN(5) == 0 {
			s.notify("$/cancelRequest", map[string]any{"id": id})
		} else if method == "documentSymbol" {
			f := cache.NewFile(name, src)
			lines := f.Lines().Cursor()
			s.want[id] = string(appendSymbols(nil, &lines, ide.Symbols(f)))
		} else {
			s.want[id] = ""
		}
	}
}

// shown lists what the editor shows as wrong in every file.
func (c *client) shown() map[string]string {
	c.mu.Lock()
	defer c.mu.Unlock()
	out := map[string]string{}
	for uri, p := range c.diags {
		if b, _ := json.Marshal(p.Diagnostics); len(p.Diagnostics) > 0 {
			out[strings.TrimPrefix(uri, uriOf(c.dir)+"/")] = string(b)
		}
	}
	return out
}

// check compares the session with another that begins with the same files.
func (s *session) check(what string) {
	t := s.t
	t.Helper()
	for id, want := range s.want {
		var got json.RawMessage
		if err := s.answer(id, "a request of "+what, &got); err != nil {
			t.Fatalf("%s: %v", what, err)
		}
		if want != "" && string(got) != want {
			t.Fatalf("%s: the symbols are\n%s\nwant\n%s", what, got, want)
		}
	}
	clear(s.want)
	fresh := connect(t, s.dir, nil, map[string]any{})
	names := slices.Sorted(maps.Keys(s.texts))
	for _, name := range names {
		fresh.openAs(name, s.texts[name])
	}
	for _, name := range names {
		fresh.wait("diagnostics of "+name, func() bool { _, ok := fresh.diags[fresh.uri(name)]; return ok })
	}
	if len(names) > 0 { // which come in any order until all is loaded, and then again
		fresh.call("textDocument/hover", map[string]any{"textDocument": map[string]any{"uri": s.uri(names[0])}, "position": lsp.Position{}}, nil)
	}
	for end := time.Now().Add(patience); !maps.Equal(s.shown(), fresh.shown()); time.Sleep(5 * time.Millisecond) {
		if time.Now().After(end) {
			t.Fatalf("%s: the diagnostics are\n%v\nwant\n%v\nfor %q", what, s.shown(), fresh.shown(), s.texts)
		}
	}
	same := func(method string, params map[string]any) {
		t.Helper()
		var got, want json.RawMessage
		gotErr, wantErr := s.try(method, params, &got), fresh.try(method, params, &want)
		if method == "textDocument/completion" { // the numbers of the lists are others
			got, want = withoutData(got), withoutData(want)
		}
		if fmt.Sprint(gotErr) != fmt.Sprint(wantErr) || string(got) != string(want) {
			t.Fatalf("%s: %s with %v gives\n%s %v\nwant\n%s %v\nfor %q", what, method, params, got, gotErr, want, wantErr, s.texts)
		}
	}
	for _, query := range []string{"", "a", "added", "Square"} {
		same("workspace/symbol", map[string]any{"query": query})
	}
	for _, name := range names {
		doc := map[string]any{"uri": s.uri(name)}
		for _, method := range []string{"documentSymbol", "semanticTokens/full", "foldingRange"} {
			same("textDocument/"+method, map[string]any{"textDocument": doc})
		}
		src := s.texts[name]
		for range 12 {
			at := position(src, s.r.IntN(len(src)+1))
			for _, method := range []string{"hover", "definition", "typeDefinition", "references", "documentHighlight", "signatureHelp", "completion"} {
				same("textDocument/"+method, map[string]any{"textDocument": doc, "position": at, "context": map[string]any{"includeDeclaration": true}})
			}
		}
	}
	fresh.call("shutdown", nil, nil)
	fresh.notify("exit", nil)
}

func withoutData(raw json.RawMessage) json.RawMessage {
	var list *lsp.CompletionList
	if json.Unmarshal(raw, &list) != nil || list == nil {
		return raw
	}
	for i := range list.Items {
		list.Items[i].Data = nil
	}
	out, _ := json.Marshal(list)
	return out
}

// TestSession edits, saves, opens, closes, writes and asks at random, and compares what the
// server says with what another one that has just begun does.
func TestSession(t *testing.T) {
	for seed := range uint64(12) {
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			c := start(t, demo, nil)
			s := &session{c, rand.New(rand.NewPCG(seed, 7)), map[string]string{}, map[string]string{}}
			for _, name := range []string{"main.v", "shapes/shapes.v"} {
				b, _ := os.ReadFile(filepath.Join(c.dir, filepath.FromSlash(name)))
				s.disk[name] = string(b)
			}
			c.open("main.v")
			for round := range 8 {
				for range 25 {
					s.step()
				}
				s.check(fmt.Sprintf("seed %d, round %d", seed, round))
			}
		})
	}
}
