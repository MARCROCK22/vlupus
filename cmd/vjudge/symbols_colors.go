package main

import (
	"fmt"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// symbols-colors checks the semantic tokens against the names that the scanner of V finds,
// and what its parser says that they declare.
func init() {
	tracks["symbols-colors"] = func(c *corpus, r *report) error {
		files, err := listing(c.files)
		if err != nil {
			return err
		}
		names, err := listing(c.files, "names")
		if err != nil {
			return err
		}
		s, err := newSession(c.root, nil)
		if err != nil {
			return err
		}
		j := &judge{c: c, r: r, files: files}
		c.each(func(path string) {
			f := files[path]
			if f.wrong != "" {
				r.bad("not judged: V does not accept the syntax", c.rel(path), "%s", f.wrong)
				return
			}
			f.names = names[path].names
			j.colors(s, f)
		})
		return nil
	}
}

const (
	declaration = 1 << iota
	readonly
	library
)

// colorOf has the type of the tokens of what is declared.
var colorOf = map[string]string{
	"fn": "function", "foreign": "function", "method": "method", "static": "method", "required": "method", "struct": "struct",
	"union": "struct", "interface": "interface", "enum": "enum", "type": "type", "const": "variable", "global": "variable",
	"field": "property", "value": "enumMember", "param": "typeParameter", "parameter": "parameter", "variable": "variable", "label": "label",
}

// declared returns what each name of a file declares, by where it is.
func (f *listed) declared() map[int]string {
	out := map[int]string{}
	for _, n := range f.names {
		if n.kind != "" {
			out[n.from] = n.kind
		}
	}
	var add func(list []*decl)
	add = func(list []*decl) {
		for _, d := range list {
			if d.kind != "embed" { // it names a type that another place declares
				out[d.name.from] = d.kind
			}
			if at := d.name.to; at < len(f.src) && f.src[at] == '[' && colorOf[d.kind] != "variable" && d.kind != "field" {
				for n := at + 1; n < f.balanced(at); n++ { // [T, U Foo]
					name := f.one(n)
					if name.to > n {
						out[n] = "param"
					}
					more := strings.IndexByte(f.src[name.to:f.balanced(at)], ',')
					if more < 0 {
						break
					}
					n = name.to + more
					for f.src[n+1] == ' ' {
						n++
					}
				}
			}
			add(d.children)
		}
	}
	add(f.decls)
	return out
}

// color is what a name is painted with, as the server tells it.
type color struct {
	length     uint32
	kind, mods int
}

// painted returns the colors of a file, by where they are.
func (j *judge) painted(s *session, f *listed) map[lsp.Position]color {
	var tokens lsp.SemanticTokens
	if err := s.about("textDocument/semanticTokens/full", f.path, &tokens); err != nil || len(tokens.Data)%5 != 0 {
		j.r.bad("colors: fails", j.c.rel(f.path), "%v, %d numbers", err, len(tokens.Data))
		return nil
	}
	got := map[lsp.Position]color{}
	var at, end lsp.Position
	for d := tokens.Data; len(d) > 0; d = d[5:] {
		if d[0] > 0 {
			at.Character = 0
		}
		at.Line, at.Character = at.Line+d[0], at.Character+d[1]
		if at.Line < end.Line || at.Line == end.Line && at.Character < end.Character || d[2] == 0 {
			j.r.bad("colors: overlaps another", j.at(f, at), "%d", d[2])
		}
		end = lsp.Position{Line: at.Line, Character: at.Character + d[2]}
		got[at] = color{d[2], int(d[3]), int(d[4])}
	}
	return got
}

func (j *judge) colors(s *session, f *listed) {
	got := j.painted(s, f)
	declared := f.declared()
	tree := syntax.Parse(f.src)
	builtin := strings.HasPrefix(j.c.rel(f.path), "vlib/builtin/")
	right := 0
	for _, n := range f.names {
		at := f.position(n.from)
		x, ok := got[at]
		delete(got, at)
		kind := declared[n.from]
		switch {
		case !ok && kind != "":
			j.r.bad("colors: none for the declaration of "+kind, j.at(f, at), "%s", f.text(n.span))
		case !ok:
			j.r.bad("colors: none for a name in "+within(tree, n.from), j.at(f, at), "%s", f.text(n.span))
		case x.length != f.position(n.to).Character-at.Character:
			j.r.bad("colors: another length", j.at(f, at), "%s: %d", f.text(n.span), x.length)
		case kind == "" && x.mods&declaration != 0:
			j.r.bad("colors: declares nothing for V", j.at(f, at), "%s: %s", f.text(n.span), ide.TokenTypes[x.kind])
		case kind != "" && (ide.TokenTypes[x.kind] != colorOf[kind] || x.mods&^library != modifiers(kind)):
			j.r.bad("colors: another for the declaration of "+kind, j.at(f, at), "%s: %s %b", f.text(n.span), ide.TokenTypes[x.kind], x.mods)
		case kind != "" && (x.mods&library != 0) != (builtin && !local(kind)):
			j.r.bad("colors: of the library or not, "+kind, j.at(f, at), "%s: %b", f.text(n.span), x.mods)
		default:
			right++
		}
	}
	for at, x := range got {
		line := f.src[f.starts[at.Line]:]
		line, _, _ = strings.Cut(line, "\n")
		j.r.bad("colors: not a name", j.at(f, at), "%s of %d in %s", ide.TokenTypes[x.kind], x.length, strings.TrimSpace(line))
	}
	j.r.ok("semanticTokens: names", right)
}

func modifiers(kind string) int {
	if kind == "const" {
		return declaration | readonly
	}
	return declaration
}

func local(kind string) bool {
	return slices.Contains([]string{"param", "parameter", "variable", "label"}, kind)
}

// within names the innermost kinds of syntax that a place is in.
func within(tree *syntax.File, off int) string {
	var kinds []string
	for _, n := range slices.Backward(tree.PathTo(off)) {
		if kinds = append(kinds, strings.TrimPrefix(fmt.Sprintf("%T", n), "*syntax.")); len(kinds) == 3 {
			break
		}
	}
	return strings.Join(kinds, " in ")
}
