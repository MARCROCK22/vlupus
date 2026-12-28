package main

import (
	"encoding/json"
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"
)

// Things that are typed at the end of a line, with the cursor after them.
var unfinished = []string{
	"\nimport ", "\nimport n", "\nimport net.", "\nimport os { ", "\n@[", "\n@[in", "\nfn f(a ", "\nfn f(a &S", "\nstr", "\n\tos.", "\n\tC.", "\n\t.", "\n\tstrings.sp",
	"\n\tht", "\n\tjson2.de", "\n\t@F", "\n\tx := 'a'.", "\n\tx := [1].", "\n\tx := {'a': 1}.", "\n\tprintln(", "\n\tS{", "\n\t", " ", ".", "p", "(",
}

// dump asks for completions at many places of the files of a project, whole and being
// written, and stores the answers: those of two versions of a server can be compared.
func dump(name string, command []string, root string, env []string, log *os.File) {
	var files []source
	for _, f := range load(root) {
		if len(f.raw) > 200 && !strings.Contains(f.rel, "testdata") {
			files = append(files, f)
		}
	}
	sort.Slice(files, func(i, j int) bool { return files[i].rel < files[j].rel })
	r := rand.New(rand.NewSource(11))
	r.Shuffle(len(files), func(i, j int) { files[i], files[j] = files[j], files[i] })
	files = files[:min(len(files), 150)]
	c, err := start(command, root, env, log)
	if err != nil {
		panic(err)
	}
	defer c.job.kill()
	if _, _, err := c.initialize(root); err != nil {
		panic(err)
	}
	out, err := os.Create(filepath.Join("results", "offers-"+name+".txt"))
	if err != nil {
		panic(err)
	}
	defer out.Close()
	answers, items := 0, 0
	ask := func(f source, p Pos, what string) {
		raw, _, err := c.ask(time.Time{}, 60*time.Second, "textDocument/completion", at(f.path, p))
		if err != nil {
			fmt.Fprintf(out, "%s:%d:%d %q: %v\n", f.name, p.Line+1, p.Char+1, what, err)
			return
		}
		var list *struct {
			IsIncomplete bool
			Items        []map[string]any
		}
		if err := json.Unmarshal(raw, &list); err != nil {
			panic(err)
		}
		answers++
		if list == nil {
			fmt.Fprintf(out, "%s:%d:%d %q: null\n", f.name, p.Line+1, p.Char+1, what)
			return
		}
		fmt.Fprintf(out, "%s:%d:%d %q: %d %v\n", f.name, p.Line+1, p.Char+1, what, len(list.Items), list.IsIncomplete)
		var docs json.RawMessage
		if len(list.Items) > 0 {
			docs, _, _ = c.ask(time.Time{}, 60*time.Second, "completionItem/resolve", list.Items[r.Intn(len(list.Items))])
		}
		var full map[string]any
		json.Unmarshal(docs, &full)
		for _, it := range append(list.Items, full) {
			items++
			if d, ok := it["data"].(map[string]any); ok {
				delete(d, "list") // it counts the answers
			}
			b, _ := json.Marshal(it)
			fmt.Fprintf(out, "\t%s\n", b)
		}
	}
	for _, f := range files {
		c.open(f.path, f.raw)
		for range 14 { // where a name is written, before a letter or after the last one
			off := r.Intn(len(f.raw))
			for off < len(f.raw) && !strings.ContainsRune("_.", rune(f.raw[off])) && (f.raw[off]|0x20 < 'a' || f.raw[off]|0x20 > 'z') {
				off++
			}
			if p := position(f.raw, off); ascii(f.raw[off-p.Char : off]) {
				ask(f, p, "")
			}
		}
		for range 8 {
			off := r.Intn(len(f.raw))
			if i := strings.IndexByte(f.raw[off:], '\n'); i >= 0 {
				off += i
			}
			p := position(f.raw, off)
			if !ascii(f.raw[off-p.Char : off]) {
				continue
			}
			what := unfinished[r.Intn(len(unfinished))]
			c.change(f.path, p, p, what)
			end := Pos{p.Line, p.Char + len(what)}
			if what[0] == '\n' {
				end = Pos{p.Line + 1, len(what) - 1}
			}
			ask(f, end, what)
			c.change(f.path, p, end, "")
		}
		c.notify("textDocument/didClose", obj{"textDocument": obj{"uri": uriOf(f.path)}})
	}
	fmt.Println(name, len(files), "files,", answers, "answers,", items, "items")
}

func ascii(s string) bool {
	for i := range len(s) {
		if s[i] > 127 {
			return false
		}
	}
	return true
}
