package main

import (
	"context"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// session-disk changes the files of a copy of V outside of the editor, in every folder:
// some go away, come back, get other names or other contents, and so do modules and the
// v.mod that rules them. With a file of the folder open and another one that imports it,
// the server has to say what one does that begins after the change.
func init() { tracks["session-disk"] = disk }

type mover struct {
	e       *editor
	v       project.Config    // which the server looks for once, when it starts
	open    map[string]string // the text of the files that the editor has open
	version map[string]int32
	near    map[string]bool // the functions of the file that changes
	own     string          // the open file of the folder
	used    string          // a function of it, which another file begins to use
	step    int
	dir     string
}

// notice is what the editor tells about a change.
type notice struct {
	method string
	params any
}

func disk(c *corpus, r *report) error {
	program, err := build()
	if err != nil {
		return err
	}
	users, folders := map[string][]string{}, map[string][]string{} // by module, and by folder
	for _, path := range c.all {
		folders[filepath.Dir(path)] = append(folders[filepath.Dir(path)], c.rel(path))
		src, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		for _, im := range syntax.Imports(string(src)) {
			var name []string
			for _, id := range im.Path {
				name = append(name, id.Name)
			}
			users[strings.Join(name, ".")] = append(users[strings.Join(name, ".")], c.rel(path))
		}
	}
	root, err := copyCode(c.root)
	if err != nil {
		return err
	}
	c.root = project.OnDisk(root)
	v := project.Detect("", c.root)
	e, err := start(program, c, r)
	if err != nil {
		return err
	}
	c.files = nil
	for i, dir := range slices.Sorted(maps.Keys(folders)) {
		if uint32(i)%c.parts != c.part {
			continue
		}
		c.files = append(c.files, folders[dir]...)
		rel := folders[dir]
		m := &mover{e: e, v: v, open: map[string]string{}, version: map[string]int32{}, dir: filepath.Join(c.root, filepath.Dir(filepath.FromSlash(rel[0])))}
		name := strings.ReplaceAll(strings.TrimPrefix(filepath.ToSlash(filepath.Dir(rel[0])), "vlib/"), "/", ".")
		if err := m.folder(rel, users[name]); err != nil {
			r.skip("folders after the server stopped", len(folders)/int(c.parts)-r.right["folders"])
			return nil
		}
		r.ok("folders", 1)
	}
	now, peak := e.memory()
	fmt.Printf("memory of the server: %d MB at the end, %d MB at most\n", now, peak)
	e.end()
	return nil
}

// copyCode copies what matters of V to a new folder.
func copyCode(root string) (string, error) {
	dir, err := os.MkdirTemp("", "v")
	if err != nil {
		return "", err
	}
	return dir, filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() || !cache.IsSource(p) && d.Name() != "v.mod" {
			return err
		}
		rel, err := filepath.Rel(root, p)
		if err != nil {
			return err
		}
		b, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		if err := os.MkdirAll(filepath.Dir(filepath.Join(dir, rel)), 0o755); err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(dir, rel), b, 0o644)
	})
}

// The kinds of change of workspace/didChangeWatchedFiles.
const (
	created = 1
	changed = 2
	deleted = 3
)

// folder changes a folder with some files, which others import.
func (m *mover) folder(files, users []string) error {
	at := func(rel string) string { return filepath.Join(m.e.c.root, filepath.FromSlash(rel)) }
	n := hash(files[0])
	own := at(files[n%len(files)])
	m.own = own
	open := []string{own}
	if users = slices.DeleteFunc(slices.Clone(users), func(u string) bool { return slices.Contains(files, u) }); len(users) > 0 {
		open = append(open, at(users[n%len(users)]))
	}
	for _, path := range open {
		b, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		m.open[path], m.version[path] = string(b), 1
		m.e.open(uriOf(path), string(b), 1)
	}
	used := map[string]bool{} // the names in the open files
	for _, src := range m.open {
		for _, x := range names(syntax.Parse(src)) {
			used[x.Text(src)] = true
		}
	}
	// The one that changes is, if there is one, a file that others see and use, as they
	// do not do with tests.
	var other, src string
	var list []*syntax.FnDecl
	for i, best := 0, 0; i < len(files) && best < 3; i++ {
		path := at(files[(n+1+i)%len(files)])
		if path == own || best > 0 && project.IsTest(path) {
			continue
		}
		b, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		fns, worth := functions(string(b)), 1
		if !project.IsTest(path) {
			worth = 2
			if slices.ContainsFunc(fns, func(d *syntax.FnDecl) bool { return used[d.Name.Name] }) {
				worth = 3
			}
		}
		if worth > best {
			best, other, src, list = worth, path, string(b), fns
		}
	}
	m.near = map[string]bool{}
	for _, d := range list {
		m.near[d.Name.Name] = true
	}
	err := m.check("the files are opened")
	// Each change is made, looked at and unmade.
	change := func(what string, do, undo func() error, told ...notice) {
		for i, f := range []func() error{do, undo} {
			if err != nil {
				return
			}
			if err = f(); err != nil {
				m.e.r.bad("the judge cannot change the disk", m.e.c.rel(m.dir), "%s: %v", what, err)
				err = nil
				return
			}
			m.e.tell(told[i].method, told[i].params)
			err = m.check([]string{"", "unmade: "}[i] + what)
		}
	}
	if other != "" {
		write := func(src string) func() error {
			return func() error { return os.WriteFile(other, []byte(src), 0o644) }
		}
		change("a file is deleted", func() error { return os.Remove(other) }, write(src), files1(other, deleted), files1(other, created))
		moved := filepath.Join(m.dir, "moved9_"+filepath.Base(other))
		change("a file is renamed", func() error { return os.Rename(other, moved) }, func() error { return os.Rename(moved, other) },
			files2(other, deleted, moved, created), files2(moved, deleted, other, created))
		without := src
		if len(list) > 0 {
			d := list[n%len(list)]
			if i := slices.IndexFunc(list, func(d *syntax.FnDecl) bool { return used[d.Name.Name] }); i >= 0 {
				d = list[i]
			}
			without = src[:d.Pos()] + src[d.End():]
		}
		change("a function is gone from a file", write(without), write(src), files1(other, changed), files1(other, changed))
		change("a file is of another module", write("module other9\n"), write(src), files1(other, changed), files1(other, changed))
		for _, d := range functions(m.open[own]) {
			if d.Receiver == nil && used[d.Name.Name] {
				m.used = d.Name.Name
			}
		}
		if m.used != "" {
			change("a file uses a function of the open one", write(src+"\nfn uses9() {\n\t"+m.used+"()\n}\n"), write(src), files1(other, changed), files1(other, changed))
			m.used = ""
		}
	}
	added := filepath.Join(m.dir, "added9.v")
	module := "main"
	if f := syntax.Parse(m.open[own]); f.Module != nil && f.Module.Name != nil {
		module = f.Module.Name.Name
	}
	change("a file is added", func() error {
		return os.WriteFile(added, []byte("module "+module+"\n\npub fn added9() int {\n\treturn 1\n}\n"), 0o644)
	}, func() error { return os.Remove(added) }, files1(added, created), files1(added, deleted))
	inner := filepath.Join(m.dir, "module9", "module9.v")
	change("a module is added", func() error {
		if err := os.Mkdir(filepath.Dir(inner), 0o755); err != nil {
			return err
		}
		return os.WriteFile(inner, []byte("module module9\n\npub fn inner9() int {\n\treturn 1\n}\n"), 0o644)
	}, func() error { return os.RemoveAll(filepath.Dir(inner)) }, files1(inner, created), files1(inner, deleted))
	manifest := filepath.Join(m.dir, "v.mod")
	old, e := os.ReadFile(manifest)
	put := func(text string) func() error {
		return func() error { return os.WriteFile(manifest, []byte(text), 0o644) }
	}
	if e == nil {
		change("there is no v.mod", func() error { return os.Remove(manifest) }, put(string(old)), files1(manifest, deleted), files1(manifest, created))
		change("v.mod has other folders", put("Module {\n\tname: 'other9'\n\tsubdirs: ['module9', 'src']\n}\n"), put(string(old)), files1(manifest, changed), files1(manifest, changed))
	} else {
		change("there is a v.mod", put("Module {\n\tname: 'other9'\n}\n"), func() error { return os.Remove(manifest) }, files1(manifest, created), files1(manifest, deleted))
	}
	gone := m.dir + "_gone9"
	change("the folder has another name", func() error { return os.Rename(m.dir, gone) }, func() error { return os.Rename(gone, m.dir) },
		renamed(m.dir, gone), renamed(gone, m.dir))
	change("the folder is deleted", func() error { return os.Rename(m.dir, gone) }, func() error { return os.Rename(gone, m.dir) },
		notice{"workspace/didDeleteFiles", folders(m.dir, "", "")}, renamed(gone, m.dir))
	save := notice{"textDocument/didSave", lsp.DocumentParams{TextDocument: lsp.TextDocumentIdentifier{URI: uriOf(own)}}}
	change("the folder is gone, which only shows in a save", func() error { return os.Rename(m.dir, gone) }, func() error { return os.Rename(gone, m.dir) },
		save, renamed(gone, m.dir))
	text := m.open[own]
	saved := func(text string) func() error {
		return func() error {
			m.open[own] = text
			m.version[own]++
			m.e.tell("textDocument/didChange", map[string]any{
				"textDocument": map[string]any{"uri": uriOf(own), "version": m.version[own]}, "contentChanges": []any{map[string]any{"text": text}},
			})
			if err := os.WriteFile(own, []byte(text), 0o644); err != nil {
				return err
			}
			m.e.tell("workspace/didChangeWatchedFiles", files1(own, changed).params)
			return nil
		}
	}
	change("an open file is saved with another function", saved(text+"\npub fn saved9() int {\n\treturn 1\n}\n"), saved(text), save, save)
	for path := range m.open {
		m.e.close(uriOf(path))
	}
	return err
}

// files1 tells about a file, as an editor that watches the disk does.
func files1(path string, kind int) notice {
	return notice{"workspace/didChangeWatchedFiles", watched(path, kind)}
}

func files2(path string, kind int, other string, otherKind int) notice {
	p := watched(path, kind)
	p.Changes = append(p.Changes, watched(other, otherKind).Changes...)
	return notice{"workspace/didChangeWatchedFiles", p}
}

func watched(path string, kind int) (p lsp.WatchedFilesParams) {
	p.Changes = append(p.Changes, struct {
		URI  string `json:"uri"`
		Type int    `json:"type"`
	}{uriOf(path), kind})
	return p
}

func renamed(from, to string) notice {
	return notice{"workspace/didRenameFiles", folders("", from, to)}
}

// folders is what editors tell when a folder is deleted, or gets another name.
func folders(gone, from, to string) (p lsp.FilesParams) {
	uri := func(path string) string {
		if path == "" {
			return ""
		}
		return uriOf(path)
	}
	p.Files = append(p.Files, struct {
		URI    string `json:"uri"`
		OldURI string `json:"oldUri"`
		NewURI string `json:"newUri"`
	}{uri(gone), uri(from), uri(to)})
	return p
}

// check compares what the server says of the open files with what a new one does. what is
// the last change.
func (m *mover) check(what string) error {
	m.step++
	m.e.after = "after " + what
	snap := cache.New(m.v)
	a := &expected{roots: []string{m.e.c.root}, open: map[string]int32{}}
	paths := slices.Sorted(maps.Keys(m.open))
	for _, path := range paths {
		snap = snap.WithOpen(path, m.open[path], m.version[path])
		a.open[path] = m.version[path]
	}
	a.snap = snap
	type question struct {
		*asked
		want func(*asked) any
	}
	var all []question
	for i, path := range paths {
		doc := lsp.TextDocumentIdentifier{URI: uriOf(path)}
		all = append(all, question{m.e.ask("textDocument/semanticTokens/full", encode(lsp.DocumentParams{TextDocument: doc})), func(*asked) any { return a.tokens(path) }})
		f := snap.File(path)
		list := names(f.Unit().File)
		near := slices.DeleteFunc(slices.Clone(list), func(x syntax.Span) bool { return !m.near[x.Text(f.Unit().File.Src)] })
		for k := range min(len(list), 6) {
			from := list
			if k%2 == 0 && len(near) > 0 { // half of them of what changes
				from = near
			}
			off := from[(k*len(from)/6+m.step)%len(from)].End()
			p := lsp.TextDocumentPositionParams{TextDocument: doc, Position: a.page(f).position(off)}
			all = append(all,
				question{m.e.ask("textDocument/hover", encode(p)), func(*asked) any { return a.hover(path, off) }},
				question{m.e.ask("textDocument/definition", encode(p)), func(*asked) any { return a.locations(ide.Definition(snap, path, off)) }},
				question{m.e.ask("textDocument/completion", encode(p)), func(q *asked) any { return a.completion(path, off, listNumber(q.result)) }},
			)
			begins := path == m.own && m.used != ""
			if k == 0 && (begins || i == 0 && m.step%8 == hash(path)%8) { // it takes long: all of the project has to be read
				at := off
				if begins {
					at = list[slices.IndexFunc(list, func(x syntax.Span) bool { return x.Text(f.Unit().File.Src) == m.used })].End()
				}
				p := lsp.ReferenceParams{TextDocumentPositionParams: p}
				p.Position = a.page(f).position(at)
				p.Context.IncludeDeclaration = true
				all = append(all, question{m.e.ask("textDocument/references", encode(p)), func(*asked) any {
					var list []ide.Location
					for _, x := range ide.References(context.Background(), snap, a.roots, path, at) {
						list = append(list, x.Location)
					}
					return a.locations(list)
				}})
			}
		}
	}
	for _, q := range all {
		if err := m.e.wait(q.asked); err != nil {
			return err
		}
		m.e.judge(q.asked, func() any { return q.want(q.asked) })
	}
	for _, path := range paths {
		if err := m.e.settled(path, m.version[path], attempt(func() any { return a.problems(path) })); err != nil {
			return err
		}
	}
	return nil
}
