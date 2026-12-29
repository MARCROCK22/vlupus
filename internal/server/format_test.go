package server

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestMain lets the test program play the part of V when it is run as one.
func TestMain(m *testing.M) {
	name := strings.TrimSuffix(filepath.Base(os.Args[0]), ".exe")
	if name != "v" {
		os.Exit(m.Run())
	}
	in := os.Stdin
	what := os.Args[len(os.Args)-1]
	if what != "-" {
		in, _ = os.Open(what)
	}
	src, _ := io.ReadAll(in)
	if what == "-" && strings.Contains(string(src), "_types") { // it does not see that module
		fmt.Fprintln(os.Stderr, "it does not know those types")
		os.Exit(1)
	}
	if strings.Contains(string(src), "refuse") || strings.Contains(string(src), "JS.") != slices.Contains(os.Args, "js") {
		fmt.Fprintln(os.Stderr, "it cannot be formatted")
		os.Exit(1)
	}
	if strings.Contains(string(src), "slow") {
		time.Sleep(700 * time.Millisecond) // "compiles" the formatter
	}
	log, _ := os.OpenFile(filepath.Join(filepath.Dir(os.Args[0]), "log"), os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644)
	fmt.Fprintln(log, "finished")
	log.Close()
	fmt.Print(strings.ReplaceAll(string(src), "  ", "\t"))
}

// fakeV makes a folder where V seems to be installed.
func fakeV(t *testing.T) string {
	t.Helper()
	dir := vtest.Write(t, "\n-- vlib/builtin/builtin.v --\nmodule builtin\n")
	self, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	b, err := os.ReadFile(self)
	if err != nil {
		t.Fatal(err)
	}
	name := "v"
	if runtime.GOOS == "windows" {
		name = "v.exe"
	}
	if err := os.WriteFile(filepath.Join(dir, name), b, 0o755); err != nil {
		t.Fatal(err)
	}
	return dir
}

func TestFormat(t *testing.T) {
	const files = `
-- main.v --
fn a() {
  b()
}

fn b() {
}
-- done.v --
fn a() {
}
-- bad.v --
fn refuse() {
}
-- broken.v --
fn (
-- page.js.v --
fn a() {
	JS.alert()
}
-- by_hand_vfmt_off.v --
fn a() {
  b()
}
-- made_types/a.v --
@[generated]
module made_types

fn a() {
}
-- uses.v --
import made_types

fn a() {
}
`
	c := start(t, files, map[string]any{"vroot": fakeV(t)})
	format := func(name string) ([]lsp.TextEdit, error) {
		var edits []lsp.TextEdit
		err := c.try("textDocument/formatting", map[string]any{"textDocument": map[string]any{"uri": c.uri(name)}}, &edits)
		return edits, err
	}
	want := []lsp.TextEdit{{
		Range: lsp.Range{Start: lsp.Position{Line: 1}, End: lsp.Position{Line: 2}}, NewText: "\tb()\n",
	}}
	c.open("main.v")
	if edits, err := format("main.v"); err != nil || !slices.Equal(edits, want) {
		t.Errorf("main.v: %v %v", edits, err)
	}
	for _, name := range []string{"done.v", "broken.v", "page.js.v", "by_hand_vfmt_off.v", "made_types/a.v", "uses.v"} {
		c.open(name)
		if edits, err := format(name); err != nil || len(edits) > 0 {
			t.Errorf("%s: %v %v", name, edits, err)
		}
	}
	c.open("bad.v")
	if _, err := format("bad.v"); err == nil || !strings.Contains(err.Error(), "it cannot be formatted") {
		t.Errorf("bad.v: %v", err)
	}
	c.edit("made_types/a.v", "fn a", "fn b")
	if _, err := format("made_types/a.v"); err == nil || !strings.Contains(err.Error(), "saved") {
		t.Errorf("a generated module that is not saved: %v", err)
	}
}

// TestFormatOnSave has an editor that does not wait for the formatter to be built.
func TestFormatOnSave(t *testing.T) {
	old := formatSlow
	formatSlow = 200 * time.Millisecond
	t.Cleanup(func() { formatSlow = old })
	v := fakeV(t)
	c := start(t, "\n-- main.v --\nfn slow() {\n}\n", map[string]any{"vroot": v})
	c.open("main.v")
	params := map[string]any{"textDocument": map[string]any{"uri": c.uri("main.v")}}
	for i := range 3 {
		id := fmt.Sprintf("save%d", i)
		if err := c.conn.Request(id, "textDocument/formatting", params); err != nil {
			t.Fatal(err)
		}
		time.Sleep(50 * time.Millisecond)
		c.notify("$/cancelRequest", map[string]any{"id": id})
		if err := c.answer(id, "textDocument/formatting", nil); err == nil {
			t.Error("the request was not canceled")
		}
	}
	c.wait("the end of the formatter", func() bool {
		return slices.ContainsFunc(c.messages, func(m string) bool { return strings.Contains(m, "is ready") })
	})
	b, err := os.ReadFile(filepath.Join(v, "log"))
	if err != nil || string(b) != "finished\n" {
		t.Errorf("it had to run once, to its end: %q %v", b, err)
	}
	if err := c.try("textDocument/formatting", params, nil); err != nil {
		t.Error(err)
	}
}
