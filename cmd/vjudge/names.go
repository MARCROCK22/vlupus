package main

import (
	"fmt"
	"path/filepath"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
)

// names compares where each name is declared with what V says.
func init() {
	tracks["names"] = func(c *corpus, r *report) error {
		mine := map[string]bool{}
		for _, p := range c.files {
			mine[c.rel(p)] = true
		}
		all, err := answers(func(path string) bool { return mine[path] })
		if err != nil {
			return err
		}
		s := cache.New(project.Detect("", c.root))
		c.each(func(path string) {
			list, ok := all[c.rel(path)]
			tokens := ide.Tokens(s, path)
			if !ok {
				r.unjudged("in a file that V does not check", len(tokens))
				return
			}
			f := s.File(path)
			asked := map[int]bool{}
			for _, a := range list {
				asked[a.off] = true
			}
			module := map[int]bool{}
			for _, t := range tokens {
				module[t.Span.Pos()] = t.Type == 0
				if !asked[t.Span.Pos()] {
					r.unjudged("not a name for V: "+around(f, t.Span.Pos()), 1)
				}
			}
			for _, a := range list {
				ours, at := "", 0
				if l := ide.Definition(s, path, a.off); len(l) > 0 {
					ours, at = c.rel(l[0].File.Path), l[0].Span.Pos()
				}
				where := place(c, path, f.Lines(), a.off)
				switch {
				case ours == a.def && at == a.at:
					if ours == "" {
						r.unjudged("neither knows: "+around(f, a.off), 1)
					} else {
						r.ok("definitions as in V", 1)
					}
				case module[a.off] && a.def != "" && filepath.Dir(ours) == filepath.Dir(a.def):
					r.ok("modules: V leads to the member that follows, which is there", 1)
				case a.def == "":
					r.unjudged("V does not know: "+around(f, a.off), 1)
				case ours == "":
					r.bad("nothing: "+around(f, a.off), where, "%s: V says %s:%d", a.name, a.def, a.at)
				default:
					r.bad("another: "+around(f, a.off), where, "%s: %s:%d, V says %s:%d", a.name, ours, at, a.def, a.at)
				}
			}
		})
		return nil
	}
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
