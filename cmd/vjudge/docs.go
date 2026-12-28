package main

import (
	"os"
	"os/exec"
	"regexp"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/ide"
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
		v := trimmed(strings.NewReplacer(`\\`, `\`, `\n`, "\n").Replace(text))
		v = example.ReplaceAllString(v, "Example: $1")
		switch src := t.f.Unit().File.Src; {
		case ours == v && v == "":
			t.r.ok("no documentation", 1)
		case ours == v:
			t.r.ok("documentation", 1)
		case markdown(v) != "" && ours == v+"\n```":
			t.r.ok("documentation, with the end that its code lacks", 1)
		case v == "" && noted(src, name.End(), ours):
			t.r.skip("documentation: a comment beside a declaration, which v doc leaves out", 1)
		case v == "" && block(src[:off]):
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

// example is one of a line, that a hover shows as code.
var example = regexp.MustCompile("(?m)^Example:\n```v\n(.*)\n```$")

// noted tells if text is the comment that ends the line of a declaration.
func noted(src string, end int, text string) bool {
	line, _, _ := strings.Cut(src[end:], "\n")
	return !strings.Contains(text, "\n") && strings.HasSuffix(strings.TrimSpace(line), "// "+text)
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
