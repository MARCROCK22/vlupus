package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// docs compares the documentation that a hover shows with that of `v doc`.
func (t *typesOf) docs() {
	out, err := exec.Command(os.Getenv("VDOCS"), t.path).Output()
	if err != nil {
		t.r.skip("documentation: v doc does not read the file", 1)
		return
	}
	seen := map[int]bool{}
	for line := range strings.Lines(string(out)) {
		at, text, _ := strings.Cut(strings.TrimSuffix(line, "\n"), "\t")
		text = strings.NewReplacer(`\\`, `\`, `\n`, "\n").Replace(text)
		if at == "module" {
			t.module(trimmed(text))
			continue
		}
		off, err := strconv.Atoi(at)
		if err != nil {
			t.r.skip("documentation: v doc says something else", 1)
			return
		}
		if seen[off] {
			t.r.skip("documentation: a method that V writes for an enum", 1)
			continue
		}
		seen[off] = true
		name, one := declaredAt(t.f.Unit().File.PathTo(off))
		if name == nil {
			t.r.skip("documentation: a declaration that vlupus reads in another way", 1)
			continue
		}
		if !one {
			t.r.skip("documentation: a group of constants, that v doc takes as one", 1)
			continue
		}
		ours := ""
		if h := ide.Hover(t.s, t.path, name.Pos()); h != nil {
			ours = example.ReplaceAllString(trimmed(h.Doc), "Example: $1")
		}
		v := example.ReplaceAllString(trimmed(text), "Example: $1")
		switch src := t.f.Unit().File.Src; {
		case ours == v && v == "":
			t.r.ok("no documentation", 1)
		case ours == v:
			t.r.ok("documentation", 1)
		case markdown(v) != "" && ours == v+"\n```":
			t.r.ok("documentation, with the end that its code lacks", 1)
		case v == "" && noted(src, name.End(), ours):
			t.r.skip("documentation: a comment beside a declaration, which v doc leaves out", 1)
		case v == "" && block(src[:strings.LastIndexByte(src[:off], '\n')+1]):
			t.r.skip("documentation: a comment with /* */, which v doc leaves out", 1)
		default:
			group := "documentation: another"
			if v == "" {
				group = "documentation: v doc has none"
			} else if ours == "" {
				group = "documentation: none"
			}
			t.r.bad(group, place(t.c, t.path, t.f.Lines(), name.Pos()), "%.200q, V says %.200q", ours, v)
		}
	}
}

// module compares the documentation of the module of the file with what v doc takes for it: all
// the comments there are before the first declaration, with the license and the notes.
func (t *typesOf) module(v string) {
	m := t.f.Unit().File.Module
	if m == nil {
		return
	}
	ours := ""
	if h := ide.Hover(t.s, t.path, m.Name.Pos()); h != nil {
		ours = example.ReplaceAllString(trimmed(h.Doc), "Example: $1")
	}
	v = example.ReplaceAllString(v, "Example: $1")
	switch {
	case ours == v:
		t.r.ok("documentation of a module", 1)
	case ours == "":
		t.r.skip("documentation of a module: v doc takes comments that are not above it, or the license", 1)
	case strings.Contains(v, ours):
		t.r.ok("documentation of a module, among all that v doc takes", 1)
	case docsOfFolder(filepath.Dir(t.path), ours):
		t.r.skip("documentation of a module, that another file of it has", 1)
	default:
		t.r.bad("documentation of a module", place(t.c, t.path, t.f.Lines(), m.Name.Pos()), "%.200q, V says %.200q", ours, v)
	}
}

// docsOfFolder tells if the comments of one of the files of a folder have a text.
func docsOfFolder(dir, text string) bool {
	list, _ := filepath.Glob(filepath.Join(dir, "*.v"))
	return slices.ContainsFunc(list, func(path string) bool {
		src, err := os.ReadFile(path)
		return err == nil && strings.Contains(trimmed(ofComment.ReplaceAllString(string(src), "")), text)
	})
}

var ofComment = regexp.MustCompile(`(?m)^[ \t]*(?://|/?\*+/?)`)

// member compares the documentation of a field or a value of an enum, about which v doc says
// nothing, with the comments in the text: those in the lines above, or else the one beside.
func (t *typesOf) member(o *sema.Object, doc string) {
	src := t.f.Unit().File.Src
	from := strings.LastIndexByte(src[:o.Span.P], '\n') + 1
	if before := strings.TrimSpace(note.ReplaceAllString(src[from:o.Span.P], "")); before != "" && !strings.HasPrefix(before, "@[") && before != "mut" && before != "pub" && before != "pub mut" {
		t.r.skip("documentation: a member with others in its line", 1)
		return
	}
	var above []string
	for lines := strings.Split(src[:from], "\n"); len(lines) > 1; {
		line := strings.TrimSpace(lines[len(lines)-2])
		if lines = lines[:len(lines)-1]; strings.HasSuffix(line, "*/") {
			t.r.skip("documentation: a member with a comment with /* */", 1)
			return
		} else if text, ok := strings.CutPrefix(line, "//"); ok {
			above = append(above, strings.TrimPrefix(text, " "))
		} else if len(above) > 0 || !strings.HasPrefix(line, "@[") {
			break
		}
	}
	slices.Reverse(above)
	want := trimmed(strings.Join(above, "\n"))
	if want == "" { // it can be after a literal of several lines
		line, _, _ := strings.Cut(src[max(int(o.Span.E), o.Node.End()):], "\n")
		if _, text, ok := strings.Cut(line, "//"); ok {
			want = trimmed(text)
		}
	}
	if ours := trimmed(doc); example.ReplaceAllString(ours, "Example: $1") == want {
		t.r.ok("documentation of a member", 1)
	} else {
		t.r.bad("documentation: another for a member", place(t.c, t.path, t.f.Lines(), int(o.Span.P)), "%.200q, and the text has %.200q", ours, want)
	}
}

// example is one of a line, that a hover shows as code.
var example = regexp.MustCompile("(?m)^Example:\n```v\n(.*)\n```$")

// noted tells if text is the comment that ends the line of a declaration.
func noted(src string, end int, text string) bool {
	line, _, _ := strings.Cut(src[end:], "\n")
	line, ok := strings.CutSuffix(strings.TrimSpace(line), text)
	return ok && !strings.Contains(text, "\n") && strings.HasSuffix(strings.TrimSpace(line), "//")
}

// block tells if a comment with /* */ is what is above a declaration, or above its attributes.
func block(src string) bool {
	for {
		src = strings.TrimSpace(src)
		at := strings.LastIndexByte(src, '\n') + 1
		if !strings.HasPrefix(src[at:], "@[") {
			return strings.HasSuffix(src, "*/")
		}
		src = src[:at]
	}
}

// markdown tells what is not well formed in the documentation of a name.
func markdown(doc string) string {
	open := false
	for line := range strings.Lines(doc) {
		if rest, ok := strings.CutPrefix(strings.TrimSpace(line), "```"); ok && !strings.Contains(rest, "`") {
			open = !open
		}
	}
	if open {
		return "a block of code without its end"
	}
	return ""
}

// declaredAt returns the name of the declaration that a place is in. one is false where it
// is that of several constants.
func declaredAt(path []syntax.Node) (name *syntax.Ident, one bool) {
	for _, n := range path {
		switch d := n.(type) {
		case *syntax.FnDecl:
			return d.Name, true
		case *syntax.StructDecl:
			return d.Name, true
		case *syntax.EnumDecl:
			return d.Name, true
		case *syntax.InterfaceDecl:
			return d.Name, true
		case *syntax.TypeDecl:
			return d.Name, true
		case *syntax.ConstDecl:
			if len(d.Specs) > 0 {
				return d.Specs[0].Name, d.LParen < 0
			}
		}
	}
	return nil, false
}

// trimmed is a text without the spaces around its lines.
func trimmed(text string) string {
	lines := strings.Split(strings.TrimSpace(text), "\n")
	for i := range lines {
		lines[i] = strings.TrimSpace(lines[i])
	}
	return strings.Join(lines, "\n")
}
