package ide

import (
	"path/filepath"
	"regexp"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// V programs name things in places that are not V: SQL, assembly and templates.
// The server does not analyze them, but it can say where a name appears.

// inC returns the names that C can give to a declaration, none if it has none of its own:
// a module can have more than one path. The code of V can use them as well: C.log__Logger
// is the type of module log.
func inC(s *cache.Snapshot, o *sema.Object) (names []string) {
	if isLocal(o) || o.Kind == sema.FieldObj || language(o) != "" || o.Unit == nil || o.Unit.Module == "" {
		return nil
	}
	of := "__"
	if t, ok := s.World(s.Config.Target).OwnerOf(o).(*sema.Named); ok {
		of += t.Name + "__"
	}
	for _, m := range s.ModulesNamed(o.Pkg.Dir, o.Unit.Module) {
		if m.Dir == o.Pkg.Dir && m.Name() == o.Unit.Module {
			names = append(names, strings.ReplaceAll(m.Path, ".", "__")+of+o.Name)
		}
	}
	if names == nil {
		names = []string{o.Unit.Module + of + o.Name}
	}
	return names
}

// mention is a place that may name something.
type mention struct {
	from syntax.Span // the V code that leads to it
	Location
}

// foreign finds name in the parts of a declaration that are not V, and in the
// templates it uses.
func foreign(s *cache.Snapshot, f *cache.File, d syntax.Stmt, name string) (out []mention) {
	add := func(from syntax.Span, list []Location) {
		for _, l := range list {
			out = append(out, mention{from, l})
		}
	}
	syntax.Walk(d, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Sql:
			add(n.Span, words(f, n.Body, name))
		case *syntax.Asm:
			add(n.Span, words(f, n.Span, name))
		}
		return true
	})
	templates(s, f, d, func(from syntax.Span, path string, _ bool) {
		add(from, inTemplate(s, path, name, map[string]bool{}))
	})
	return out
}

// templates calls each with the templates that a declaration uses, and whether V finds
// them by the name of the function.
func templates(s *cache.Snapshot, f *cache.File, d syntax.Stmt, each func(from syntax.Span, path string, own bool)) {
	template := func(from syntax.Span, args []syntax.Expr) {
		file := ""
		if len(args) > 0 {
			lit, ok := args[0].(*syntax.StringLit)
			if !ok || len(lit.Parts) > 0 {
				return
			}
			file = strings.Trim(lit.Span.Text(f.Text()), `'"`)
		} else if fn, ok := d.(*syntax.FnDecl); ok { // the one named after the function
			file = fn.Name.Name + ".html"
		}
		dir := filepath.Dir(f.Path)
		path := templatePath(s, dir, file)
		if path == "" && len(args) == 0 {
			path = templatePath(s, dir, strings.ReplaceAll(file, "_", "/"))
		}
		if path != "" {
			each(from, path, len(args) == 0)
		}
	}
	syntax.Walk(d, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.ComptimeCall: // $tmpl('a.txt')
			if n.Name.Name == "tmpl" || n.Name.Name == "html" {
				template(n.Span, n.Args)
			}
		case *syntax.Call: // $veb.html()
			if sel, ok := n.Fn.(*syntax.Selector); ok && sel.Sel.Name == "html" {
				if c, ok := sel.X.(*syntax.ComptimeCall); ok && (c.Name.Name == "veb" || c.Name.Name == "vweb") {
					var args []syntax.Expr
					for _, a := range n.Args {
						args = append(args, a.X)
					}
					template(n.Span, args)
				}
			}
		}
		return true
	})
}

var templateCall = regexp.MustCompile(`\$(tmpl|html|v?w?eb\.html)\(`)

func hasTemplate(src string) bool {
	return strings.Contains(src, "$") && templateCall.MatchString(src)
}

// templatePath finds a template the way V does: next to the code, in templates/,
// and in the same places of the project.
func templatePath(s *cache.Snapshot, dir, file string) string {
	if filepath.IsAbs(file) {
		return file
	}
	bases := []string{dir, filepath.Join(dir, "templates")}
	for up := dir; ; up = filepath.Dir(up) { // a template may include others
		if filepath.Base(up) == "templates" {
			bases = append(bases, up)
			break
		}
		if up == filepath.Dir(up) {
			break
		}
	}
	if root := project.Root(s, dir); root != "" {
		bases = append(bases, root, filepath.Join(root, "templates"))
	}
	for _, base := range bases {
		if p := filepath.Join(base, filepath.FromSlash(file)); s.File(p) != nil {
			return p
		}
	}
	return ""
}

var includes = regexp.MustCompile(`@(?:include|html)\b[\s(]*['"]([^'"]+)['"]`)

// inTemplate finds name in the lines of a template that hold V code, and in the
// templates it includes.
func inTemplate(s *cache.Snapshot, path, name string, seen map[string]bool) []Location {
	if path == "" || seen[path] {
		return nil
	}
	seen[path] = true
	f := s.File(path)
	if f == nil {
		return nil
	}
	var out []Location
	at := 0
	for line := range strings.Lines(f.Text()) {
		if i := strings.IndexAny(line, "@$"); i >= 0 {
			out = append(out, words(f, syntax.Span{P: int32(at + i), E: int32(at + len(line))}, name)...)
		}
		at += len(line)
	}
	for _, m := range includes.FindAllStringSubmatch(f.Text(), -1) {
		file := m[1]
		if filepath.Ext(file) == "" {
			file += ".html"
		}
		out = append(out, inTemplate(s, templatePath(s, filepath.Dir(path), file), name, seen)...)
	}
	return out
}

// words finds a name in a stretch of a file.
func words(f *cache.File, sp syntax.Span, name string) []Location {
	var out []Location
	text := sp.Text(f.Text())
	for i := 0; i < len(text); {
		j := strings.Index(text[i:], name)
		if j < 0 {
			break
		}
		from := i + j
		to := from + len(name)
		if (from == 0 || !isWord(text[from-1])) && (to == len(text) || !isWord(text[to])) {
			out = append(out, Location{f, syntax.Span{P: sp.P + int32(from), E: sp.P + int32(to)}})
		}
		i = to
	}
	return out
}

// reach returns the stretches of a file where a local can be named.
func reach(in *sema.Info, o *sema.Object) []syntax.Span {
	var out []syntax.Span
	for _, sc := range in.Scopes() {
		for _, x := range sc.Vars {
			if x.Same(o) {
				out = append(out, sc.Span)
			}
		}
	}
	return out
}
