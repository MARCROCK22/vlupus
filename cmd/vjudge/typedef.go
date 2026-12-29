package main

import (
	"fmt"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// It compares where the type of each name is declared with the type that V shows for it.
// Where V shows none, or another one than vlupus, which the track types judges, it has to be
// where the type that vlupus shows is declared.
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
	config := project.Detect(c.root, c.root)
	s := cache.New(config)
	j := &defining{c: c, r: r, s: s}
	j.index()
	var mu sync.Mutex
	with := map[project.Target]*cache.Snapshot{config.Target: s} // one for each way in which V was asked
	c.each(func(path string) {
		list, ok := all[c.rel(path)]
		if !ok {
			r.skip("types: in a file that V does not check", len(ide.Tokens(s, path)))
			return
		}
		given := flags[c.rel(path)]
		t := targetOf(given, config.Target)
		mu.Lock()
		s := with[t]
		if s == nil {
			s = cache.New(project.Config{VRoot: config.VRoot, VModules: config.VModules, Target: t})
			with[t] = s
		}
		mu.Unlock()
		f := s.File(path)
		in := &typesOf{c: c, r: r, s: s, path: path, f: f, in: s.Check(path)}
		apart := others(given, t.For(filepath.Base(path)))
		for _, a := range list {
			switch kind, detail := j.judge(in, a); {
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

type defining struct {
	c        *corpus
	r        *report
	s        *cache.Snapshot
	declared map[string][]typeOf // by module and name, as V writes them
}

// untold is the detail of what cannot be judged.
const untold = "?"

// judge compares the type of a name with the one in what V shows. There is no detail if they
// are the same.
func (j *defining) judge(in *typesOf, a answer) (what, detail string) {
	f, path := in.f, j.c.rel(in.path)
	var ours *spot
	for _, l := range ide.TypeDefinition(in.s, in.path, a.off) {
		ours = &spot{j.c.rel(l.File.Path), l.Span.Pos()}
	}
	none := func(what string) (string, string) {
		if ours == nil {
			return what, ""
		}
		return what + ": it has none", fmt.Sprint(*ours)
	}
	followed := strings.HasPrefix(f.Text()[a.off+len(a.name):], ".")
	about := shownName.FindStringSubmatch(a.hover)[1] == a.name // and not what follows
	module := followed && !about && (a.hover != "" || ours == nil) &&
		(a.name == f.Unit().Module || slices.ContainsFunc(f.Unit().Imports, func(im sema.Import) bool { return im.Name == a.name }))
	switch {
	case a.name == "_":
		return none("_, which names nothing")
	case module || followed && (a.name == "C" || a.name == "JS"):
		return none("a module, where V answers about the member that follows")
	}
	kind, name := typeShown(a)
	switch {
	case a.hover == "":
		return j.byHover(in, a, ours, "", "V shows nothing")
	case kind == "value" && !about:
		return j.byHover(in, a, ours, "", "V answers about another name")
	case name == "unknown" || name == "void":
		return j.byHover(in, a, ours, "", "V does not know the type")
	}
	var want []spot
	switch {
	case kind == "type":
		at := spot{a.def, a.at}
		if text := j.text(at); strings.HasPrefix(text, "C.") || strings.HasPrefix(text, "JS.") {
			at.off += strings.IndexByte(text, '.') + 1
		}
		want = []spot{at}
		if off := at.off - 2; off > 0 && strings.HasPrefix(j.text(spot{at.path, off}), "C.") || at.path == "" {
			for _, t := range j.declared["C."+a.name] {
				want = append(want, j.at(t))
			}
		}
	case parameter.MatchString(name):
		return "V only says that it is a type parameter", untold
	case kind == "enum value": // it does not show the module
		want = j.enumWith(a)
	case name == "array" || name == "map" || name == "voidptr" && ours != nil && strings.HasPrefix(a.def, "vlib/builtin/"):
		return j.byHover(in, a, ours, "", "V only says that it is an "+name)
	}
	if want == nil {
		want = j.find(name, a.def, path)
		// V can write the name that the file gives to the module.
		as, rest, _ := strings.Cut(name, ".")
		for _, im := range f.Unit().Imports {
			if of := im.Path[strings.LastIndexByte(im.Path, '.')+1:]; im.Name == as && of != as {
				want = append(want, j.find(of+"."+rest, a.def, path)...)
			}
		}
	}
	last := lastWord(name)
	here := filepath.Dir(path)
	near := ours != nil && (strings.HasPrefix(name, "C.") || filepath.Dir(ours.path) == here || filepath.Dir(ours.path) == filepath.Dir(a.def))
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
	case kind == "enum value" && ours != nil && identifier.FindString(j.text(*ours)) == last:
		return kind + ": as in V, that does not tell the module", ""
	case variantShown.MatchString(a.hover) && (ours == nil || slices.Contains([]string{variantShown.FindStringSubmatch(a.hover)[1], held.FindStringSubmatch(f.Text()[a.off:])[1]}, identifier.FindString(j.text(*ours)))):
		return kind + ": the type of a variant with a name, as in V", ""
	case len(want) == 0 && near && (strings.Contains(name, "AnonStruct") && strings.HasPrefix(j.text(*ours), "struct") || strings.Contains(name, "AnonUnion") && strings.HasPrefix(j.text(*ours), "union")):
		return kind + ": a struct without a name, as in V", ""
	case ours != nil && len(want) > 0 && filepath.Dir(ours.path) == here && identifier.FindString(j.text(*ours)) == identifier.FindString(j.text(want[0])) && (ours.path == path || filepath.Dir(want[0].path) != here):
		return kind + ": declared next to the name too, in what V does not take into the program", ""
	case kind == "type":
		for _, l := range ide.Definition(in.s, in.path, a.off) {
			if ours == nil || *ours == (spot{j.c.rel(l.File.Path), l.Span.Pos()}) {
				return "the declaration of a type is another than in V, which the track names judges", untold
			}
		}
	}
	return j.byHover(in, a, ours, name, fmt.Sprintf("%s is in %v", name, want))
}

// byHover judges the place of a type by the type that vlupus shows. If that is the type that
// V names, v, then V knows better where it is.
func (j *defining) byHover(in *typesOf, a answer, ours *spot, v, why string) (what, detail string) {
	built := *in // the hover reads code for another platform as such
	if t, ok := in.in.Foreign(a.off); ok {
		if x := in.s.CheckFor(in.path, t); x != nil {
			built.in = x
		}
	}
	u, name := built.in.UseAt(a.off), ""
	kind, text := built.words(a.off, u, ide.Hover(in.s, in.path, a.off))
	if kind == "variant" && u.Obj.Owner != nil {
		name = u.Obj.Owner.Name // V shows the sum type too, in `Shape@variant@Circle`
	} else if text != "" && kind != "module" {
		a := a
		a.hover = text
		_, name = typeShown(a)
	}
	last, declared := lastWord(name), []spot(nil)
	if last != "" && !parameter.MatchString(last) {
		declared = j.find(name, a.def, j.c.rel(in.path))
	}
	switch {
	case parameter.MatchString(last) && (ours == nil || v == ""):
		return "the hover shows a type parameter", untold
	case v != "" && last == lastWord(v) && ours == nil:
		return "nothing", why
	case v != "" && last == lastWord(v):
		return "another", fmt.Sprintf("%v and %s", *ours, why)
	case ours == nil && len(declared) > 0:
		return "nothing for the type of the hover", fmt.Sprintf("%s, and %s is in %v", why, text, declared)
	case ours != nil && identifier.FindString(j.text(*ours)) != last:
		return "another than the type of the hover", fmt.Sprintf("%s, and %s is not in %v", why, text, *ours)
	case v != "":
		return "the hover shows another type than V, which the track types judges, and it leads to it", untold
	case text == "":
		return why + ", nor does vlupus", untold
	}
	return "the type that the hover shows, where " + why, ""
}

func lastWord(name string) string { return name[strings.LastIndexByte(name, '.')+1:] }

// text returns what a file has from a place on.
func (j *defining) text(at spot) string {
	if f := j.s.File(filepath.Join(j.c.root, at.path)); f != nil && at.off <= len(f.Text()) {
		return f.Text()[at.off:]
	}
	return ""
}

// find returns where the types that V calls so are. Those without a module are of builtin, or
// of the file that declares or names something. There are many modules called main.
func (j *defining) find(name, def, path string) (out []spot) {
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

func (j *defining) at(t typeOf) spot { return spot{j.c.rel(t.o.Unit.Path), int(t.o.Span.P)} }

// enumWith finds the enum that declares the value of an answer.
func (j *defining) enumWith(a answer) []spot {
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
func (j *defining) index() {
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
	aroundType   = regexp.MustCompile(`^(&|\?|!|\.\.\.|\[[^\]]*\]|mut |shared |atomic |chan |thread )`)
	nameOfType   = regexp.MustCompile(`^[\w.]+`)
	typeShows    = regexp.MustCompile(`^(struct|union|enum|interface|type) `)
	enumValue    = regexp.MustCompile(`^([\w.]+)\.@?\w+( = .*)?$`)
	shownName    = regexp.MustCompile(`^(?:const |__global )?@?([\w.]*)`)
	parameter    = regexp.MustCompile(`^[A-Z]$`)
	variantShown = regexp.MustCompile(`^struct (?:\w+\.)?(\w+)@variant@(\w+)`)
	held         = regexp.MustCompile(`^\w*(?:\((\w*))?`) // by a variant with a name
	constraint   = regexp.MustCompile(`^\[\w* ?([\w.]*)`)
	identifier   = regexp.MustCompile(`^\w*`)
)

// typeShown takes out of the code that V shows for a name what kind of name it is and its
// type, without what is around it.
func typeShown(a answer) (kind, name string) {
	text, _, _ := strings.Cut(a.hover, "\n")
	kind = "value"
	switch {
	case typeShows.MatchString(text) && !strings.HasPrefix(text, a.name+" "): // or a field called type
		_, name, _ = strings.Cut(text, " ")
		return "type", nameOfType.FindString(name)
	case constraint.MatchString(text):
		return "type parameter", constraint.FindStringSubmatch(text)[1]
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
			text = text[closes(text, 3)+1:]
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
	return strings.TrimSpace(text[closes(text, open)+1:])
}

// closes returns where the bracket at i closes.
func closes(text string, i int) int {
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
