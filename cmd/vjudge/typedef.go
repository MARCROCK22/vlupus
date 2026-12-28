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
	s := cache.New(project.Detect(c.root, c.root))
	declared := typesByName(c, s)
	c.each(func(path string) {
		list, ok := all[c.rel(path)]
		if !ok {
			r.skip("types: in a file that V does not check", len(ide.Tokens(s, path)))
			return
		}
		f := s.File(path)
		for i, a := range list {
			if a.hover == "" {
				r.skip("types: V does not know", 1)
				continue
			}
			var ours []spot
			for _, l := range ide.TypeDefinition(s, path, a.off) {
				ours = append(ours, spot{c.rel(l.File.Path), l.Span.Pos()})
			}
			kind, name := typeShown(a)
			want := declared[name]
			switch {
			case strings.HasPrefix(f.Text()[a.off+len(a.name):], ".") && (a.name == "C" || a.name == "JS" || i+1 < len(list) && sameAnswer(a, list[i+1])):
				kind, want = "module, where V answers about the member after it", nil
			case kind == "type":
				want = []spot{{a.def, a.at}}
			case kind == "enum value": // it does not show the module
				want = enumWith(s, filepath.Join(c.root, a.def), a)
			case name == "array" || name == "map":
				r.skip("types: V only says that it is an "+name, 1)
				continue
			case strings.HasPrefix(name, "main."): // there are many programs
				if here := slices.DeleteFunc(slices.Clone(want), func(x spot) bool { return filepath.Dir(x.path) != filepath.Dir(c.rel(path)) }); len(here) > 0 {
					want = here
				}
			}
			where := place(c, path, f.Lines(), a.off)
			switch {
			case len(ours) == 0 && len(want) == 0:
				r.ok("types, "+kind+": none is declared", 1)
			case len(ours) == 1 && slices.Contains(want, ours[0]):
				if slices.ContainsFunc(want, func(x spot) bool { return filepath.Dir(x.path) != filepath.Dir(want[0].path) }) {
					r.ok("types, "+kind+": of one of the modules with that name", 1)
				} else {
					r.ok("types, "+kind+": as in V", 1)
				}
			case len(ours) == 0:
				r.bad("types, "+kind+": nothing: "+around(f, a.off), where, "%s: V says %s, %q", a.name, name, a.hover)
			case len(want) == 0:
				r.bad("types, "+kind+": V has none: "+around(f, a.off), where, "%s: %v, V says %q", a.name, ours, a.hover)
			default:
				r.bad("types, "+kind+": another: "+around(f, a.off), where, "%s: %v, V says %s, %q", a.name, ours, name, a.hover)
			}
		}
	})
	return nil
}

func sameAnswer(a, b answer) bool { return a.def == b.def && a.at == b.at && a.hover == b.hover }

// enumWith finds the enum that declares the value of an answer.
func enumWith(s *cache.Snapshot, path string, a answer) []spot {
	if f := s.File(path); f != nil {
		for _, n := range f.Unit().File.PathTo(a.at) {
			if d, ok := n.(*syntax.EnumDecl); ok {
				return []spot{{a.def, d.Name.Pos()}}
			}
		}
	}
	return nil
}

// typesByName finds the types by module and name, as V writes them.
func typesByName(c *corpus, s *cache.Snapshot) map[string][]spot {
	found := make([][]*sema.Object, len(c.all))
	cache.Parallel(len(c.all), func(i int) {
		if _, p, u := s.PackageOf(c.all[i]); p != nil {
			add := func(o *sema.Object) {
				if o.Unit == u && o.Kind.IsType() {
					found[i] = append(found[i], o)
				}
			}
			p.Types(add)
			p.CNames(add)
		}
	})
	out := map[string][]spot{}
	for _, o := range slices.Concat(found...) {
		at := spot{c.rel(o.Unit.Path), int(o.Span.P)}
		names := []string{o.Unit.Module + "." + o.Name}
		if o.Lang != "" {
			names[0] = o.Lang + "." + o.Name
		} else if o.Unit.Module == "builtin" {
			names = append(names, o.Name)
		}
		for _, name := range names {
			if !slices.Contains(out[name], at) {
				out[name] = append(out[name], at)
			}
		}
	}
	return out
}

var (
	aroundType = regexp.MustCompile(`^(&|\?|!|\.\.\.|\[[^\]]*\]|mut |shared |atomic |chan |thread )`)
	nameOfType = regexp.MustCompile(`^[\w.]+`)
	typeShows  = regexp.MustCompile(`^(struct|union|enum|interface|type) `)
	enumValue  = regexp.MustCompile(`^([\w.]+)\.\w+( = .*)?$`)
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
