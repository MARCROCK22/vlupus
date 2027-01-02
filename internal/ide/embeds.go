package ide

import (
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// readsFiles are the names of what takes something from the files around the code while it is compiled.
var readsFiles = []string{"$embed_", "$tmpl", "$html", "$veb", "@VMOD_FILE", "@VMODHASH", "#in", "#flag", "#pre", "#post"}

// NotThere reports the files that f asks for while the code is compiled, and that do not exist.
func NotThere(s *cache.Snapshot, f *cache.File) (out []sema.Diag) {
	text := f.Text()
	if !slices.ContainsFunc(readsFiles, func(name string) bool { return strings.Contains(text, name) }) {
		return nil
	}
	dir := filepath.Dir(f.Path)
	root := project.Root(s, dir)
	e := embeds{text: text, dir: dir, root: root, vroot: s.Config.VRoot}
	if root == "" {
		e.root = dir
	}
	tell := func(x syntax.Node, sev sema.Severity, msg string) {
		if msg != "" {
			out = append(out, sema.Diag{Span: syntax.Span{P: int32(x.Pos()), E: int32(x.End())}, Severity: sev, Code: "no-file", Msg: msg})
		}
	}
	var fn *syntax.FnDecl
	var look func(n syntax.Node) bool
	look = func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Call:
			if path, ok := e.page(n, fn); ok {
				tell(n.Fn, sema.Error, "there is no template `"+path+"`")
			}
		case *syntax.If:
			if !n.Comptime {
				break
			}
			for i, b := range n.Branches { // V does not look into the others
				if sema.BranchTruth(n, i, s.Config.Target) == project.Yes {
					syntax.Walk(b.Body, look)
				}
			}
			return false
		case *syntax.HashStmt:
			if at, path := e.forC(n, s.Config.Target.OS); path != "" && s.Config.Target.Builds([]string{filepath.Base(f.Path)}) {
				out = append(out, sema.Diag{Span: at, Severity: sema.Error, Code: "no-file", Msg: "there is no file `" + path + "`"})
			}
		case *syntax.Ident:
			if root == "" && (n.Name == "@VMOD_FILE" || n.Name == "@VMODHASH") {
				tell(n, sema.Error, "`"+n.Name+"` is of the `v.mod` of a project, and there is none here")
			}
		case *syntax.ComptimeCall:
			for _, a := range n.Args {
				path, ok := e.written(valueOf(f.Unit().File, a))
				if !ok {
					continue
				}
				switch n.Name.Name {
				case "embed_file":
					if info, err := os.Stat(e.place(path)); err != nil || info.IsDir() {
						tell(a, sema.Warning, "there is no file `"+path+"`: what is embedded will be empty")
					}
				case "embed_dir":
					if info, err := os.Stat(e.place(path)); err != nil || !info.IsDir() {
						tell(a, sema.Error, "there is no directory `"+path+"`")
					}
				case "embed_files":
					tell(a, sema.Error, e.matchless(path))
				case "tmpl", "html":
					if !e.hasTemplate(path) {
						tell(a, sema.Error, "there is no template `"+path+"`")
					}
				default:
					return true
				}
				if n.Name.Name != "embed_files" {
					break
				}
			}
		}
		return true
	}
	for _, d := range f.Unit().File.Decls {
		fn, _ = d.(*syntax.FnDecl)
		syntax.Walk(d, look)
	}
	return out
}

// embeds tells where the files that the code of a file asks for are.
type embeds struct {
	text, dir, root, vroot string
}

// valueOf returns what the constant x of the file is, or x if it is not one.
func valueOf(file *syntax.File, x syntax.Expr) syntax.Expr {
	id, ok := x.(*syntax.Ident)
	if !ok {
		return x
	}
	for _, d := range file.Decls {
		if d, ok := d.(*syntax.ConstDecl); ok {
			for _, s := range d.Specs {
				if s.Name.Name == id.Name && s.Value != nil {
					return s.Value
				}
			}
		}
	}
	return x
}

// page returns the template that x, a `$veb.html()` in the function fn, shows, if it is not there.
func (e *embeds) page(x *syntax.Call, fn *syntax.FnDecl) (string, bool) {
	sel, ok := x.Fn.(*syntax.Selector)
	if !ok || sel.Sel.Name != "html" {
		return "", false
	}
	if of, ok := sel.X.(*syntax.ComptimeCall); !ok || of.Name.Name != "veb" {
		return "", false
	}
	if len(x.Args) > 0 {
		path, ok := e.written(x.Args[0].X)
		return path, ok && path != "" && !e.hasTemplate(path)
	}
	if fn == nil || fn.Name == nil {
		return "", false
	}
	path := fn.Name.Name + ".html"
	return path, !e.hasTemplate(path) && !e.hasTemplate(strings.ReplaceAll(fn.Name.Name, "_", "/")+".html")
}

// written returns the path x, if it is between quotes with nothing to compute in it.
func (e *embeds) written(x syntax.Expr) (string, bool) {
	s, ok := x.(*syntax.StringLit)
	if !ok || len(s.Parts) > 0 || s.Prefix != 0 && s.Prefix != 'r' {
		return "", false
	}
	text := strings.TrimPrefix(e.text[s.Pos():s.End()], "r")
	if len(text) < 2 || strings.Contains(text, `\`) {
		return "", false
	}
	return text[1 : len(text)-1], true
}

// place returns where path is.
func (e *embeds) place(path string) string {
	first, rest, _ := strings.Cut(path, "/")
	switch {
	case path == "":
		return ""
	case first == "@VEXEROOT":
		return filepath.Join(e.vroot, rest)
	case first == "@VMODROOT":
		return filepath.Join(e.root, rest)
	case filepath.IsAbs(path):
		return path
	}
	return filepath.Join(e.dir, path)
}

// forC returns the file that the line x, such as `#include "@DIR/a.h"`, asks for, and where its path is, if it does not exist. The
// headers that C looks for in other places are not looked for.
func (e *embeds) forC(x *syntax.HashStmt, system string) (at syntax.Span, path string) {
	line := e.text[x.Pos():x.End()]
	name, rest, _ := strings.Cut(strings.ReplaceAll(line, "\t", " "), " ")
	if word, after, _ := strings.Cut(strings.TrimSpace(rest), " "); word != "" && !strings.ContainsAny(word[:1], `"<-@'/`) && strings.IndexByte(word, '.') < 0 {
		if word != system { // #flag windows -lws2_32
			return
		}
		rest = after
	}
	var asked []string
	switch name {
	case "#insert", "#include", "#preinclude", "#postinclude":
		if p := strings.Split(rest, `"`); len(p) > 2 && strings.TrimSpace(p[0]) == "" {
			asked = append(asked, p[1])
		}
	case "#flag":
		rest, _, _ = strings.Cut(rest, " //")
		for w := range strings.FieldsSeq(rest) {
			w = strings.Trim(w, `"'`)
			if i := strings.LastIndexByte(w, '.'); i >= 0 && w[0] != '-' && slices.Contains([]string{"o", "obj", "c", "cc", "cpp", "m", "mm", "a"}, w[i+1:]) {
				asked = append(asked, w)
			}
		}
	}
	for _, p := range asked {
		first, _, _ := strings.Cut(p, "/")
		if first != "@DIR" && first != "@VMODROOT" && !filepath.IsAbs(p) && (name != "#insert" || strings.HasPrefix(p, "@") || strings.Contains(e.text, "-I")) {
			continue
		}
		where, there := e.place(strings.TrimPrefix(p, "@DIR/")), false
		ext := filepath.Ext(where)
		tries := []string{ext}
		if name == "#flag" && (ext == ".o" || ext == ".obj") { // V makes it of the code next to it
			tries = append(tries, ".c", ".cpp", ".cc", ".m", ".mm", ".S", ".s")
		}
		for _, t := range tries {
			_, err := os.Stat(strings.TrimSuffix(where, ext) + t)
			there = there || err == nil
		}
		if i := strings.Index(line, p); !there && i >= 0 {
			from := x.Pos() + i
			return syntax.Span{P: int32(from), E: int32(from + len(p))}, p
		}
	}
	return
}

// matchless tells that no file is like the pattern, if that is so.
func (e *embeds) matchless(pattern string) string {
	where := e.place(pattern)
	special := strings.IndexAny(where, `*?[`)
	if special < 0 {
		if _, err := os.Stat(where); err != nil {
			return "no file is like `" + pattern + "`"
		}
		return ""
	}
	if strings.ContainsAny(e.dir+e.root, `*?[`) {
		return "" // they are not a pattern
	}
	if dir := filepath.Dir(where[:special] + "x"); strings.Contains(where, "**") {
		if info, err := os.Stat(dir); err != nil || !info.IsDir() {
			return "there is no directory for `" + pattern + "`"
		}
	} else if found, err := filepath.Glob(where); err == nil && len(found) == 0 {
		return "no file is like `" + pattern + "`"
	}
	return ""
}

// hasTemplate reports whether there is a template called path, next to the code or in a folder for templates.
func (e *embeds) hasTemplate(path string) bool {
	there := func(p string) bool {
		_, err := os.Stat(p)
		return err == nil
	}
	if path == "" || filepath.IsAbs(path) {
		return path == "" || there(path) // what checks the arguments tells about the first
	}
	if there(filepath.Join(e.root, path)) || there(filepath.Join(e.root, "templates", path)) || there(filepath.Join(e.dir, path)) {
		return true
	}
	for dir := e.dir; ; dir = filepath.Dir(dir) {
		if there(filepath.Join(dir, "templates", path)) || filepath.Base(dir) == "templates" && there(filepath.Join(dir, path)) {
			return true
		}
		if dir == e.root || dir == filepath.Dir(dir) {
			return false
		}
	}
}
