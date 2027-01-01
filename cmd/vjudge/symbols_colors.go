package main

import (
	"fmt"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/project"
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
		mine := map[string]bool{}
		for _, p := range c.files {
			mine[c.rel(p)] = true
		}
		said, err := answers(func(path string) bool { return mine[path] })
		if err != nil {
			return err
		}
		s, err := newSession(c.root, nil)
		if err != nil {
			return err
		}
		flags, err := flagsOf()
		if err != nil {
			return err
		}
		target := project.Detect("", c.root).Target
		c.each(func(path string) {
			f := files[path]
			j := &judge{c: c, r: r, files: files, apart: others(flags[c.rel(path)], target.For(filepath.Base(path)))}
			if f.wrong != "" {
				r.skip("files whose syntax V does not accept", 1)
				return
			}
			f.names = names[path].names
			j.colors(s, f, said[c.rel(path)])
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
	"field": "property", "embed": "property", "value": "enumMember", "param": "typeParameter", "parameter": "parameter", "variable": "variable", "label": "label",
}

// The parameters of a generic type in the receiver of a method, which are of one letter.
var typeParam = regexp.MustCompile(`\b[A-Z]\b[^.]`)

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
			out[d.name.from] = d.kind
			if at := strings.LastIndexByte(f.src[:d.name.from], '('); d.kind == "method" && strings.Contains(f.src[at:d.name.from], "[") {
				at += strings.IndexByte(f.src[at:], '[')
				for _, m := range typeParam.FindAllStringIndex(f.src[at:d.name.from], -1) {
					if !f.again(d, f.src[at+m[0]:at+m[0]+1]) {
						out[at+m[0]] = "param"
					}
				}
			}
			if at := d.name.to; at < len(f.src) && f.src[at] == '[' && colorOf[d.kind] != "variable" && colorOf[d.kind] != "property" {
				for n := at + 1; n < f.balanced(at); n++ { // [T, U Foo]
					name := f.one(n)
					if name.to > n && f.src[n] != '\'' { // nor a lifetime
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

// again reports whether a method declares a parameter of its receiver for itself, as in
// `fn (l List[T]) add[T](x T)`.
func (f *listed) again(d *decl, param string) bool {
	list, ok := strings.CutPrefix(f.src[d.name.to:], "[")
	list, _, _ = strings.Cut(list, "]")
	return ok && regexp.MustCompile(`\b`+param+`\b`).MatchString(list)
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
		j.bad("colors: fails", j.c.rel(f.path), "%v, %d numbers", err, len(tokens.Data))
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
			j.bad("colors: overlaps another", j.at(f, at), "%d", d[2])
		}
		end = lsp.Position{Line: at.Line, Character: at.Character + d[2]}
		got[at] = color{d[2], int(d[3]), int(d[4])}
	}
	return got
}

func (j *judge) colors(s *session, f *listed, said []answer) {
	lost := map[int]bool{} // the names that V does not find
	for _, a := range said {
		lost[a.off] = a.def == ""
	}
	got := j.painted(s, f)
	declared := f.declared()
	tree := syntax.Parse(f.src)
	builtin := inLibrary(j.c.rel(f.path))
	names, listed := f.names, map[int]bool{}
	for _, n := range names {
		listed[n.from] = true
	}
	for from := range declared {
		if !listed[from] { // an operator
			names = append(names, name{f.one(from), ""})
		}
	}
	right := 0
	for _, n := range names {
		at := f.position(n.from)
		x, ok := got[at]
		delete(got, at)
		kind := declared[n.from]
		if kind == "embed" { // it names a type that another place declares
			kind = ""
		}
		around := within(tree, n.from)
		switch {
		case !ok && kind != "":
			j.bad("colors: none for the declaration of "+kind, j.at(f, at), "%s", f.text(n.span))
		case !ok && f.plain(n.span, around) != "":
			j.r.nothing("without a color: "+f.plain(n.span, around), 1)
		case !ok && unread(around):
			j.r.skip("without a color in assembly: symbols-uses tells the words from the names", 1)
		case !ok && f.foreign(n.from):
			j.r.skip("names of C and JS that vlupus does not find: names tells who is right", 1)
		case !ok && said == nil:
			j.r.skip("without a color, in a file that V does not check", 1)
		case !ok && lost[n.from]:
			j.r.skip("without a color, and V does not know what declares it", 1)
		case !ok:
			j.bad("colors: none for a name in "+around, j.at(f, at), "%s", f.text(n.span))
		case x.length != f.position(n.to).Character-at.Character:
			j.bad("colors: another length", j.at(f, at), "%s: %d", f.text(n.span), x.length)
		case kind == "" && (strings.HasPrefix(around, "Ident in ImportDecl") || strings.HasPrefix(around, "Ident in Param in FnType")): // V keeps them as text
			want := "parameter"
			if strings.HasPrefix(around, "Ident in ImportDecl") {
				want = "namespace"
			}
			if x.mods == declaration && ide.TokenTypes[x.kind] == want {
				right++
			} else if x.mods&declaration == 0 && ide.TokenTypes[x.kind] != "parameter" {
				j.r.skip("what an import lists, and the types of what a type of function takes: symbols-uses judges them", 1)
			} else {
				j.bad("colors: another for a "+want, j.at(f, at), "%s: %s %b", f.text(n.span), ide.TokenTypes[x.kind], x.mods)
			}
		case kind == "" && x.mods&declaration != 0:
			j.bad("colors: declares nothing for V", j.at(f, at), "%s: %s", f.text(n.span), ide.TokenTypes[x.kind])
		case kind != "" && (ide.TokenTypes[x.kind] != colorOf[kind] || x.mods&^library != modifiers(kind)):
			j.bad("colors: another for the declaration of "+kind, j.at(f, at), "%s: %s %b", f.text(n.span), ide.TokenTypes[x.kind], x.mods)
		case kind != "" && (x.mods&library != 0) != (builtin && !local(kind)):
			j.bad("colors: of the library or not, "+kind, j.at(f, at), "%s: %b", f.text(n.span), x.mods)
		default:
			right++
		}
	}
	for at, x := range got {
		line := f.src[f.starts[at.Line]:]
		line, _, _ = strings.Cut(line, "\n")
		j.bad("colors: not a name", j.at(f, at), "%s of %d in %s", ide.TokenTypes[x.kind], x.length, strings.TrimSpace(line))
	}
	j.r.ok("semanticTokens: names", right)
}

// Types of the language, and what is not of V.
var basic = regexp.MustCompile(`^(void|bool|string|rune|char|[iu](8|16|32|64|128)|int|uint|byte|isize|usize|f32|f64|voidptr|byteptr|charptr|any|map|chan|thread|C|JS|WASM|WASI)$`)

// plain tells what a name without a color is, if it is one of those that have none: the
// grammar of the editor paints most of them.
func (f *listed) plain(n span, around string) string {
	name := f.text(n)
	before := strings.TrimRight(f.src[:n.from], " ")
	switch {
	case basic.MatchString(name):
		return "types of the language, C and JS"
	case name == "_":
		return "_, which names nothing"
	case name == "bitsof", strings.HasSuffix(before, "bitsof("):
		return "bitsof, and what it is of"
	case name == "implements" && around == "StructDecl", name == "module" && around == "ModuleDecl",
		name == "struct" && strings.HasPrefix(around, "StructDecl in StructType"), slices.Contains([]string{"fn", "shared", "atomic"}, name):
		return "words of the language that V takes for names"
	case strings.HasPrefix(name, "@") && strings.ToUpper(name) == name:
		return "values of the compiler, such as @FILE"
	case strings.HasSuffix(before, "$"):
		return "words of compile time, such as $if"
	case strings.HasPrefix(around, "StringLit"):
		return "letters of a format"
	case strings.HasPrefix(around, "Attr"), strings.HasPrefix(around, "Ident in Attr"):
		return "attributes"
	case strings.HasPrefix(around, "Ident in ModuleDecl"), strings.HasPrefix(around, "Ident in ImportDecl"):
		return "paths of modules"
	case strings.HasPrefix(around, "FnDecl") && strings.HasSuffix(before, "."): // JS.Array.prototype.at
		return "paths of names of JS"
	case strings.HasPrefix(around, "Sql"): // sql makes sure of it
		return "words of SQL"
	}
	return ""
}

// unread reports whether a name is in what vlupus does not analyze.
func unread(around string) bool {
	return strings.HasPrefix(around, "Asm")
}

// foreign reports whether C or JS declares the name at a place.
func (f *listed) foreign(at int) bool {
	return strings.HasSuffix(f.src[:at], "C.") || strings.HasSuffix(f.src[:at], "JS.")
}

// inLibrary reports whether a file of V is one of those that every module sees.
func inLibrary(path string) bool {
	path = strings.Replace(path, "/builtin/js/", "/builtin/", 1) // that of JavaScript
	return strings.HasPrefix(path, "vlib/builtin/") && strings.Count(path, "/") == 2 && !strings.Contains(path, "_test.")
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
