package main

import (
	"fmt"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// It compares where the type of each name is declared with the type that V shows for it.
func init() { tracks["actions-types"] = typeDefinitions }

func typeDefinitions(c *corpus, r *report) error {
	mine := map[string]bool{}
	for _, p := range c.files {
		mine[c.rel(p)] = true
	}
	all, err := answers(func(path string) bool { return mine[path] })
	if err != nil {
		return err
	}
	flags, err := flagsOf()
	if err != nil {
		return err
	}
	s := cache.New(project.Detect(c.root, c.root))
	j := &typing{c: c, r: r, s: s}
	j.index()
	c.each(func(path string) {
		list, ok := all[c.rel(path)]
		if !ok {
			r.skip("types: in a file that V does not check", len(ide.Tokens(s, path)))
			return
		}
		f := s.File(path)
		apart := others(flags[c.rel(path)], s.Config.Target.For(filepath.Base(path)))
		for _, a := range list {
			switch kind, detail := j.judge(path, f, a); {
			case detail == "":
				r.ok("types, "+kind, 1)
			case detail == untold:
				r.skip("types, "+kind, 1)
			case apart != "":
				r.skip("types: not the same, but V was asked with other flags: "+apart, 1)
			default:
				r.bad("types, "+kind+": "+around(f, a.off), place(c, path, f.Lines(), a.off), "%s: %s, V says %q", a.name, detail, a.hover)
			}
		}
	})
	return nil
}

type typing struct {
	c        *corpus
	r        *report
	s        *cache.Snapshot
	declared map[string][]typeOf // by module and name, as V writes them
}

// untold is the detail of what cannot be judged.
const untold = "?"

// judge compares the type of a name with the one in what V shows. There is no detail if they
// are the same.
func (j *typing) judge(path string, f *cache.File, a answer) (what, detail string) {
	if a.hover == "" {
		return "V does not know", untold
	}
	var ours *spot
	for _, l := range ide.TypeDefinition(j.s, path, a.off) {
		ours = &spot{j.c.rel(l.File.Path), l.Span.Pos()}
	}
	none := func(what string) (string, string) {
		if ours == nil {
			return what, ""
		}
		return what + ": it has none", fmt.Sprint(*ours)
	}
	followed := strings.HasPrefix(f.Text()[a.off+len(a.name):], ".")
	module := followed && slices.ContainsFunc(f.Unit().Imports, func(im sema.Import) bool { return im.Name == a.name }) && !strings.HasPrefix(a.hover, a.name+" ")
	switch {
	case a.name == "_":
		return none("_, which names nothing")
	case module || followed && (a.name == "C" || a.name == "JS"):
		return none("a module, where V answers about the member that follows")
	case strings.HasPrefix(f.Text()[max(0, a.off-1):], "$"):
		return none("a kind of types in a compile-time condition")
	}
	kind, name := typeShown(a)
	var want []spot
	switch {
	case kind == "type":
		at := spot{a.def, a.at}
		if text := j.text(at); strings.HasPrefix(text, "C.") || strings.HasPrefix(text, "JS.") {
			at.off += strings.IndexByte(text, '.') + 1
		}
		want = []spot{at}
	case kind == "enum value": // it does not show the module
		want = j.enumWith(a)
	case name == "array" || name == "map" || name == "voidptr" && ours != nil && strings.HasPrefix(a.def, "vlib/builtin/"):
		return "V only says that it is an " + name, untold
	}
	if want == nil {
		want = j.find(name, a.def, j.c.rel(path))
	}
	last := name[strings.LastIndexByte(name, '.')+1:]
	near := ours != nil && (filepath.Dir(ours.path) == filepath.Dir(j.c.rel(path)) || filepath.Dir(ours.path) == filepath.Dir(a.def))
	switch {
	case ours == nil && len(want) == 0:
		return kind + ": none is declared", ""
	case ours != nil && slices.Contains(want, *ours):
		if slices.ContainsFunc(want, func(x spot) bool { return filepath.Dir(x.path) != filepath.Dir(want[0].path) }) {
			return kind + ": of one of the modules with that name", ""
		}
		return kind + ": as in V", ""
	case len(want) == 0 && near && strings.HasPrefix(j.text(*ours), last) && last != "":
		return kind + ": as in V, in a function or without its module", ""
	case len(want) == 0 && near && strings.Contains(name, "AnonStruct") && strings.HasPrefix(j.text(*ours), "struct"):
		return kind + ": a struct without a name, as in V", ""
	case len(want) == 0 && regexp.MustCompile(`^[A-Z]$`).MatchString(name):
		return "V only says that it is a type parameter", untold
	case kind == "value" && j.isFunction(a):
		return "V says what is wanted where a function is given", untold
	case kind == "value" && j.narrowed(path, a, name):
		return "V says the type from before an `is`, a match or an `as`", untold
	case ours == nil:
		return kind + ": nothing", fmt.Sprintf("%s is in %v", name, want)
	case len(want) == 0:
		return kind + ": V has none", fmt.Sprint(*ours)
	}
	return kind + ": another", fmt.Sprintf("%v and not %v", *ours, want)
}

// text returns what a file has from a place on.
func (j *typing) text(at spot) string {
	if f := j.s.File(filepath.Join(j.c.root, at.path)); f != nil && at.off <= len(f.Text()) {
		return f.Text()[at.off:]
	}
	return ""
}

// find returns where the types that V calls so are. Those without a module are of builtin, or
// of the file that declares or names something. There are many modules called main.
func (j *typing) find(name, def, path string) (out []spot) {
	all := j.declared[name]
	for _, dir := range []string{filepath.Dir(def), filepath.Dir(path)} {
		if len(all) > 0 && !strings.HasPrefix(name, "main.") {
			break
		}
		for _, t := range j.declared[name[strings.LastIndexByte(name, '.')+1:]+" of "+dir] {
			out = append(out, j.at(t))
		}
		if len(out) > 0 {
			return out
		}
	}
	for _, t := range all {
		out = append(out, j.at(t))
	}
	return out
}

func (j *typing) at(t typeOf) spot { return spot{j.c.rel(t.o.Unit.Path), int(t.o.Span.P)} }

// isFunction reports whether a name is that of a function.
func (j *typing) isFunction(a answer) bool {
	f := j.s.File(filepath.Join(j.c.root, a.def))
	if a.def == "" || f == nil {
		return false
	}
	for _, n := range f.Unit().File.PathTo(a.at) {
		if fn, ok := n.(*syntax.FnDecl); ok && fn.Name.Pos() == a.at {
			return true
		}
	}
	return false
}

// narrowed reports whether the type of a name is one of those of the sum type or interface
// that V says.
func (j *typing) narrowed(path string, a answer, name string) bool {
	in := j.s.Check(path)
	if in == nil {
		return false
	}
	u := in.UseAt(a.off)
	if u == nil || u.Type == nil {
		return false
	}
	o := in.World.DeclOf(in.Pkg, u.Type)
	for _, t := range slices.Concat(j.declared[name], j.declared[name+" of "+filepath.Dir(j.c.rel(path))]) {
		switch {
		case o != nil && t.o.Same(o):
		case t.isInterface() && o != nil && t.w.Implements(t.pkg, o, t.o):
			return true
		case t.isSum():
			text := sema.Format(sema.Strip(u.Type), nil)
			if last := regexp.MustCompile(`\w+$`).FindString(text); last != "" && regexp.MustCompile(`\b`+last+`\b`).MatchString(t.o.Unit.File.Src[t.o.Node.Pos():t.o.Node.End()]) {
				return true
			}
		}
	}
	return false
}

// enumWith finds the enum that declares the value of an answer.
func (j *typing) enumWith(a answer) []spot {
	if f := j.s.File(filepath.Join(j.c.root, a.def)); a.def != "" && f != nil {
		for _, n := range f.Unit().File.PathTo(a.at) {
			if d, ok := n.(*syntax.EnumDecl); ok {
				return []spot{{a.def, d.Name.Pos()}}
			}
		}
	}
	return nil
}

// index finds the types by module and name, and by name and folder.
func (j *typing) index() {
	found := make([][]typeOf, len(j.c.all))
	cache.Parallel(len(j.c.all), func(i int) {
		if w, p, u := j.s.PackageOf(j.c.all[i]); p != nil {
			add := func(o *sema.Object) {
				if o.Unit == u && o.Kind.IsType() {
					found[i] = append(found[i], typeOf{w, p, o, u.Path})
				}
			}
			p.Types(add)
			p.CNames(add)
		}
	})
	j.declared = map[string][]typeOf{}
	seen := map[spot]bool{}
	for _, t := range slices.Concat(found...) {
		if at := t.at(); seen[at] {
			continue
		} else {
			seen[at] = true
		}
		names := []string{t.o.Unit.Module + "." + t.o.Name, t.o.Name + " of " + filepath.Dir(j.c.rel(t.o.Unit.Path))}
		if t.o.Lang != "" {
			names = []string{t.o.Lang + "." + t.o.Name}
		} else if t.o.Unit.Module == "builtin" {
			names = append(names, t.o.Name)
		}
		for _, name := range names {
			j.declared[name] = append(j.declared[name], t)
		}
	}
}

var (
	aroundType = regexp.MustCompile(`^(&|\?|!|\.\.\.|\[[^\]]*\]|mut |shared |atomic |chan |thread )`)
	nameOfType = regexp.MustCompile(`^[\w.]+`)
	typeShows  = regexp.MustCompile(`^(struct|union|enum|interface|type) `)
	enumValue  = regexp.MustCompile(`^([\w.]+)\.@?\w+( = .*)?$`)
)

// typeShown takes out of the code that V shows for a name what kind of name it is and its
// type, without what is around it.
func typeShown(a answer) (kind, name string) {
	text, _, _ := strings.Cut(a.hover, "\n")
	kind = "value"
	switch {
	case typeShows.MatchString(text):
		return "type", ""
	case strings.HasPrefix(text, "["):
		return "type parameter", ""
	case strings.HasPrefix(text, "fn "):
		kind, text = "function", result(text)
	case enumValue.MatchString(text):
		return "enum value", enumValue.FindStringSubmatch(text)[1]
	default:
		text = strings.TrimPrefix(strings.TrimPrefix(text, "const "), "__global ")
		_, text, _ = strings.Cut(text, " ")
	}
	for {
		if strings.HasPrefix(text, "map[") {
			text = text[closing(text, 3)+1:]
		} else if m := aroundType.FindString(text); m != "" {
			text = text[len(m):]
		} else if strings.HasPrefix(text, "fn ") || strings.HasPrefix(text, "fn(") {
			text = result(text)
		} else {
			return kind, nameOfType.FindString(text)
		}
	}
}

// result returns what comes after the parameters of a function.
func result(text string) string {
	open := strings.IndexByte(text, '(')
	if open < 0 {
		return ""
	}
	return strings.TrimSpace(text[closing(text, open)+1:])
}

// closing returns where the bracket at i closes.
func closing(text string, i int) int {
	for depth := 0; i < len(text); i++ {
		switch text[i] {
		case '(', '[':
			depth++
		case ')', ']':
			if depth--; depth == 0 {
				return i
			}
		}
	}
	return len(text) - 1
}

// around names the kinds of syntax that a place is in, from the inside.
func around(f *cache.File, off int) string {
	path := f.Unit().File.PathTo(off)
	var kinds []string
	for i := len(path) - 1; i >= 0 && len(kinds) < 3; i-- {
		kinds = append(kinds, strings.TrimPrefix(fmt.Sprintf("%T", path[i]), "*syntax."))
	}
	return strings.Join(kinds, " in ")
}
