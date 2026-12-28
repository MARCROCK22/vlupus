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
		known, err := declarations()
		if err != nil {
			return err
		}
		var kinds sync.Map
		s := cache.New(project.Detect("", c.root))
		c.each(func(path string) {
			(&namesOf{c: c, r: r, s: s, path: path, f: s.File(path), basic: sema.BasicNames(), known: known, kinds: &kinds}).judge(all[c.rel(path)])
		})
		return nil
	}
}

type namesOf struct {
	c     *corpus
	r     *report
	s     *cache.Snapshot
	path  string
	f     *cache.File
	basic []string
	known map[string][]spot // where V says that each name is declared
	kinds *sync.Map         // what those places declare
}

// spot is a place of a file of V.
type spot struct {
	path string
	off  int
}

func (n *namesOf) judge(list []answer) {
	n.f.Unit().File.Fill()
	tokens := ide.Tokens(n.s, n.path)
	if list == nil {
		n.r.unjudged("in a file that V does not check", len(tokens))
		return
	}
	asked := map[int]int{}
	for i, a := range list {
		asked[a.off] = i
	}
	module := map[int]bool{}
	for _, t := range tokens {
		module[t.Span.Pos()] = t.Type == 0
		if _, ok := asked[t.Span.Pos()]; !ok {
			n.r.unjudged("not a name for V: "+n.around(t.Span.Pos()), 1)
		}
	}
	for i, a := range list {
		ours, v := n.ours(a.off), spot{a.def, a.at}
		where := place(n.c, n.path, n.f.Lines(), a.off)
		bad := func(what string) {
			n.r.bad(what+": "+n.around(a.off), where, "%s: %s:%d, V says %s:%d", a.name, ours.path, ours.off, v.path, v.off)
		}
		switch {
		case a.name == "_":
			n.r.ok("_, which names nothing", 1)
		case ours == v && ours.path != "":
			n.r.ok("definitions as in V", 1)
		case ours == v && slices.Contains(n.basic, a.name):
			n.r.ok("types of the language, which have no declaration", 1)
		case ours == v:
			n.r.unjudged("neither knows: "+n.around(a.off), 1)
		case v.path == "" && module[a.off]:
			if n.isModule(a.name, ours.path) {
				n.r.ok("V is silent: modules that lead to their folder", 1)
			} else {
				bad("not that module")
			}
		case v.path == "" && !n.names(ours, a.name) && !magic[a.name]:
			bad("leads to another name")
		case v.path == "":
			if ok, why := n.alone(list, i, ours); ok {
				n.r.ok("V is silent: the only declaration that it could be", 1)
			} else {
				n.r.unjudged("V is silent and "+why, 1)
			}
		case module[a.off] && filepath.Dir(ours.path) == filepath.Dir(v.path):
			n.r.ok("modules: V leads to the member that follows, which is there", 1)
		case (a.name == "C" || a.name == "JS") && i+1 < len(list) && list[i+1].def == a.def && list[i+1].at == a.at:
			n.r.ok("C and JS: V leads to the member that follows", 1)
		case ours.path == v.path && strings.HasSuffix(n.text(v)[:max(0, ours.off-v.off)], "."):
			n.r.ok("definitions as in V, which includes the C. before the name", 1)
		case ours.path == "":
			bad("nothing")
		case n.names(ours, a.name) && !n.names(v, a.name):
			bad("V leads to another name")
		default:
			bad("another")
		}
	}
}

// What names something that has no declaration of its own.
var magic = map[string]bool{"it": true, "err": true, "a": true, "b": true, "index": true}

// isModule reports whether a file is one of the module that this file names so.
func (n *namesOf) isModule(name, file string) bool {
	dir := "/" + filepath.ToSlash(filepath.Dir(file))
	for _, im := range n.f.Unit().Imports {
		if im.Name == name && strings.HasSuffix(dir, "/"+strings.ReplaceAll(im.Path, ".", "/")) {
			return true
		}
	}
	return strings.HasSuffix(dir, "/"+name)
}

func (n *namesOf) ours(off int) spot {
	l := ide.Definition(n.s, n.path, off)
	if len(l) == 0 {
		return spot{}
	}
	return spot{n.c.rel(l[0].File.Path), l[0].Span.Pos()}
}

// text returns what a file has from a place on.
func (n *namesOf) text(at spot) string {
	if f := n.s.File(filepath.Join(n.c.root, at.path)); f != nil && at.off <= len(f.Text()) {
		return f.Text()[at.off:]
	}
	return ""
}

var word = regexp.MustCompile(`^@?(\w+)`)

// names reports whether a place has that name.
func (n *namesOf) names(at spot, name string) bool {
	m := word.FindStringSubmatch(n.text(at))
	return m != nil && m[1] == strings.TrimPrefix(name, "@")
}

// around names the kinds of syntax that a place is in, from the inside.
func (n *namesOf) around(off int) string {
	path := n.f.Unit().File.PathTo(off)
	var kinds []string
	for i := len(path) - 1; i >= 0 && len(kinds) < 3; i-- {
		kinds = append(kinds, strings.TrimPrefix(fmt.Sprintf("%T", path[i]), "*syntax."))
	}
	return strings.Join(kinds, " in ")
}
