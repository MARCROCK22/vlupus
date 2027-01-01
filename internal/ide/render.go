package ide

import (
	"cmp"
	"fmt"
	"path/filepath"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// maxLines limits how much of a declaration is shown.
const maxLines = 40

// describe shows the declaration of o as V code. t is the type o has where it was
// found, which may be more precise than what the declaration says.
func (v *view) describe(o *sema.Object, t sema.Type) string {
	if t == nil {
		t = v.in.World.TypeOf(o)
	}
	typ := ""
	if t != nil {
		typ = v.fmt(sema.Settled(t))
	}
	switch o.Kind {
	case sema.VarObj, sema.ParamObj:
		s := strings.TrimSpace(written(o) + " " + typ)
		if o.Mut && !o.Magic {
			s = access(o) + " " + s
		}
		return s
	case sema.ModuleObj:
		return "module " + v.moduleName(o)
	case sema.TypeParamObj:
		return o.Name
	case sema.LabelObj:
		return "label " + o.Name
	}
	if o.Unit == nil || o.Node == nil {
		return strings.TrimSpace(o.Name + " " + typ)
	}
	src := o.Unit.File.Src
	switch d := o.Node.(type) {
	case *syntax.FnDecl:
		if f, ok := t.(*sema.Fn); ok && f != nil && o.Pkg == v.in.World.Builtin && d.Receiver != nil {
			// Methods of arrays and maps are declared over untyped memory.
			if recv := src[d.Receiver.Type.Pos():d.Receiver.Type.End()]; recv == "array" || recv == "&array" || recv == "map" || recv == "&map" {
				return "fn " + o.Name + v.fmt(f)[len("fn "):]
			}
		}
		s := dedent(src, d.Sig.Pos(), d.Sig.End())
		if o.Owner != nil {
			if f, ok := t.(*sema.Fn); ok && f != nil && len(o.Owner.TypeParams()) > 0 {
				s = o.Name + strings.TrimPrefix(v.fmt(f), "fn ")
			}
			return "fn " + s + " // method of " + o.Owner.Name
		}
		if d.Pub {
			s = "pub " + s
		}
		return s
	case *syntax.ConstSpec:
		s := "const " + qualified(d.Lang, d.Name)
		if typ != "" {
			s += " " + typ
		}
		if d.Value != nil {
			if text := src[d.Value.Pos():d.Value.End()]; !strings.Contains(text, "\n") && len(text) < 100 {
				s += " = " + text
			}
		}
		return s
	case *syntax.GlobalSpec:
		return "__global " + qualified(d.Lang, d.Name) + " " + typ
	case *syntax.Field:
		s := written(o) + " " + typ
		if d.Default != nil {
			if text := src[d.Default.Pos():d.Default.End()]; !strings.Contains(text, "\n") {
				s += " = " + text
			}
		}
		if d.Mut {
			s = "mut " + s
		}
		if d.Pub {
			s = "pub " + s
		}
		return s + owner(o)
	case *syntax.Arg: // of a literal without a type
		return written(o) + " " + typ
	case *syntax.EnumField:
		return v.enumValue(o, d)
	}
	start := o.Node.Pos()
	for _, a := range o.Attrs() {
		start = max(start, a.End())
	}
	return dedent(src, start, o.Node.End())
}

// written returns the name of o as its declaration writes it: `@type`.
func written(o *sema.Object) string {
	if o.Unit != nil && !o.Magic {
		if at := o.Unit.File.Src[o.Span.P:o.Span.E]; at == "@"+o.Name {
			return at
		}
	}
	return o.Name
}

// enumValue shows a value of an enum with its number, and how it is written if that is
// another thing: `Color.red = 0`, `Perm.write = 0b010 (2)`.
func (v *view) enumValue(o *sema.Object, d *syntax.EnumField) string {
	s, value := o.Owner.Name+"."+written(o), ""
	if d.Value != nil {
		value = o.Unit.File.Src[d.Value.Pos():d.Value.End()]
	}
	n, unsigned, known := v.in.World.Number(o)
	number := strconv.FormatInt(n, 10)
	if unsigned {
		number = strconv.FormatUint(uint64(n), 10)
	}
	if e, ok := o.Owner.Node.(*syntax.EnumDecl); ok && known && o.Owner.HasAttr("flag") {
		value = fmt.Sprintf("0b%0*b", len(e.Fields), uint64(n))
	}
	switch {
	case known && (value == "" || value == number):
		return s + " = " + number
	case known:
		return s + " = " + value + " (" + number + ")"
	case value != "":
		return s + " = " + value
	}
	return s
}

// access returns the word that lets a variable change.
func access(o *sema.Object) string {
	kind := syntax.KwMut
	switch d := o.Node.(type) {
	case *syntax.Param:
		kind = cmp.Or(d.Kind, kind)
	case *syntax.Binding:
		kind = cmp.Or(d.Kind, kind)
	}
	return kind.String()
}

func owner(o *sema.Object) string {
	if o.Owner == nil {
		return ""
	}
	return " // field of " + o.Owner.Name
}

func (v *view) moduleName(o *sema.Object) string {
	if d, ok := o.Node.(*syntax.ImportDecl); ok {
		return importPath(d)
	}
	return o.Name
}

func importPath(d *syntax.ImportDecl) string {
	var parts []string
	for _, p := range d.Path {
		parts = append(parts, p.Name)
	}
	return strings.Join(parts, ".")
}

// dedent returns a stretch of source without the indentation of its first line.
func dedent(src string, from, to int) string {
	for from < to && (src[from] == ' ' || src[from] == '\t' || src[from] == '\n' || src[from] == '\r') {
		from++
	}
	line := strings.LastIndexByte(src[:from], '\n') + 1
	indent := src[line : line+len(src[line:from])-len(strings.TrimLeft(src[line:from], " \t"))]
	lines := strings.Split(strings.ReplaceAll(src[from:to], "\r\n", "\n"), "\n")
	for i := 1; i < len(lines); i++ {
		lines[i] = strings.TrimPrefix(lines[i], indent)
	}
	if len(lines) > maxLines {
		lines = append(lines[:maxLines], "\t// ...", "}")
	}
	return strings.Join(lines, "\n")
}

// docOf returns the comment above the declaration of o, or after it on the same
// line.
func docOf(o *sema.Object) string {
	if o == nil || o.Unit == nil {
		return ""
	}
	switch o.Kind {
	case sema.VarObj, sema.ParamObj, sema.TypeParamObj, sema.LabelObj:
		return ""
	}
	if o.Node == nil {
		return ""
	}
	if d := docAbove(o.Unit.File, o.Node.Pos()); d != "" {
		return markdown(d)
	}
	return markdown(docAfter(o.Unit.File, o.Node.End()))
}

// markdown returns a comment as it is shown: with the code of `Example: code` as code, and
// with an end for the block that the comment leaves open, which would take in what follows.
func markdown(doc string) string {
	if !strings.Contains(doc, "```") && !strings.Contains(doc, "Example: ") {
		return doc
	}
	var b strings.Builder
	open := false
	for line := range strings.Lines(doc) {
		if rest, ok := strings.CutPrefix(strings.TrimSpace(line), "```"); ok && !strings.Contains(rest, "`") {
			open = !open
		} else if code, ok := strings.CutPrefix(line, "Example: "); ok && !open && !strings.HasPrefix(code, "`") {
			line = "Example:\n```v\n" + strings.TrimSpace(code) + "\n```\n"
		}
		b.WriteString(line)
	}
	if open {
		b.WriteString("\n```")
	}
	return strings.TrimSpace(b.String())
}

func docAbove(f *syntax.File, pos int) string {
	src := f.Src
	line := strings.LastIndexByte(src[:pos], '\n') + 1
	if strings.ContainsAny(src[line:pos], "{}") {
		return "" // the comment is about what it is in, which begins in the same line, or in what ends there
	}
	for line > 0 { // attributes may stand between the comment and the declaration
		prev := strings.LastIndexByte(src[:line-1], '\n') + 1
		text := strings.TrimSpace(src[prev : line-1])
		if !strings.HasPrefix(text, "@[") || !strings.HasSuffix(text, "]") {
			break
		}
		line = prev
	}
	list := f.Comments() // once: there are more when somebody else fills the file
	i := sort.Search(len(list), func(i int) bool { return int(list[i].Pos) >= line })
	var parts []string
	next, lines := line, false
	for i--; i >= 0; i-- {
		c := list[i]
		if len(parts) > 0 && strings.HasPrefix(src[c.Pos:], "/*") { // it is the title of a part of the file
			break
		}
		gap := src[c.End:next]
		start := strings.LastIndexByte(src[:c.Pos], '\n') + 1
		if strings.TrimSpace(gap) != "" || strings.Count(gap, "\n") > 1 || strings.TrimSpace(src[start:c.Pos]) != "" {
			break
		}
		text := src[c.Pos:c.End]
		// A block above the comment of a declaration, or one that starts with a line of
		// stars, is the heading of all that comes after it.
		if block := strings.HasPrefix(text, "/*"); block && lines || strings.HasPrefix(text, "/***") {
			break
		} else if !block {
			lines = true
		}
		parts = append(parts, comment(text))
		next = start
	}
	slices.Reverse(parts)
	return strings.TrimSpace(strings.Join(parts, "\n"))
}

func docAfter(f *syntax.File, end int) string {
	list := f.Comments()
	i := sort.Search(len(list), func(i int) bool { return int(list[i].Pos) >= end })
	if i < len(list) && strings.Trim(f.Src[end:list[i].Pos], " \t,") == "" {
		return strings.TrimSpace(comment(f.Src[list[i].Pos:list[i].End]))
	}
	return ""
}

func comment(s string) string {
	s = strings.TrimRight(s, "\r\n")
	if t, ok := strings.CutPrefix(s, "//"); ok {
		return strings.TrimPrefix(t, " ")
	}
	lines := strings.Split(strings.TrimSuffix(strings.TrimPrefix(s, "/*"), "*/"), "\n")
	indent := "" // that of the first line that has one of its own
	for _, line := range lines[1:] {
		if text := strings.TrimLeft(line, " \t"); strings.TrimSpace(text) != "" {
			indent = line[:len(line)-len(text)]
			break
		}
	}
	for i, line := range lines {
		line = strings.TrimPrefix(strings.TrimRight(line, " \t\r"), indent)
		if star, ok := strings.CutPrefix(strings.TrimSpace(line), "*"); ok && (star == "" || star[0] == ' ') {
			line = strings.TrimPrefix(star, " ")
		}
		lines[i] = line
	}
	return strings.TrimSpace(strings.Join(lines, "\n"))
}

// moduleDoc returns the comment above the module clause of a package.
func moduleDoc(p *sema.Package) string {
	if p == nil {
		return ""
	}
	best := ""
	for _, u := range p.Units {
		if m := u.File.Module; m != nil {
			d := docAbove(u.File, m.Pos())
			if strings.HasPrefix(d, "Copyright") || strings.Contains(d, "that can be found in the LICENSE") {
				continue
			}
			if d != "" && (best == "" || strings.TrimSuffix(filepath.Base(u.Path), ".v") == p.Name) {
				best = d
			}
		}
	}
	return best
}
