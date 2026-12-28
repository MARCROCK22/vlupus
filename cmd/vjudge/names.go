package main

import (
	"fmt"
	"maps"
	"os"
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
		lists, err := listsOf(c, r, cache.New(project.Detect("", c.root)))
		if err != nil {
			return err
		}
		c.each(func(path string) { lists.names(path, all[c.rel(path)]).judge() })
		return lists.write(os.Getenv("EXAMPLES"))
	}
}

// lists has what all the files declare.
type lists struct {
	c       *corpus
	r       *report
	s       *cache.Snapshot
	flags   map[string]string     // those that V had for each file
	known   map[string][]declared // what all the files declare for others
	folders map[string][]string   // the files of each folder
	*examples
}

func listsOf(c *corpus, r *report, s *cache.Snapshot) (*lists, error) {
	flags, err := flagsOf()
	l := &lists{c: c, r: r, s: s, flags: flags, known: declarations(c), folders: map[string][]string{}, examples: &examples{of: map[string][]string{}}}
	for _, p := range c.all {
		dir := filepath.Dir(c.rel(p))
		l.folders[dir] = append(l.folders[dir], filepath.Base(p))
	}
	return l, err
}

// names returns what is needed to judge the names of a file, about which V gave those answers.
func (l *lists) names(path string, list []answer) *namesOf {
	n := &namesOf{lists: l, path: path, rel: l.c.rel(path), f: l.s.File(path), list: list, asked: map[int]int{}, basic: sema.BasicNames(), sources: map[string][]string{}, quiet: "V is silent"}
	n.target = l.s.Config.Target.For(filepath.Base(path))
	n.apart = others(l.flags[n.rel], n.target)
	n.own = declaredIn(n.f.Unit().File, n.rel)
	for i, a := range list {
		n.asked[a.off] = i
	}
	if list == nil {
		n.quiet = "V does not check the file"
	}
	return n
}

type namesOf struct {
	*lists
	path      string
	rel       string // the path from the root of V
	f         *cache.File
	list      []answer
	asked     map[int]int // which of them is of each place
	basic     []string
	target    project.Target
	quiet     string                // why V says nothing, when it does not
	apart     string                // the flags that V had and vlupus does not know of
	own       map[string][]declared // what the file declares, with its locals
	deep      int                   // how many types depend on the one that is looked for
	sources   map[string][]string   // the files of each folder that V compiles with this one
	elsewhere bool                  // something that was looked for is not in those
}

// examples has some of the places that are not judged, by reason.
type examples struct {
	mu sync.Mutex
	of map[string][]string
}

func (e *examples) write(path string) error {
	var b strings.Builder
	for _, why := range slices.Sorted(maps.Keys(e.of)) {
		for _, x := range e.of[why] {
			fmt.Fprintf(&b, "%s\t%s\n", why, x)
		}
	}
	return os.WriteFile(path, []byte(b.String()), 0o644)
}

// skip counts a name that is not judged.
func (n *namesOf) skip(why string, a answer) {
	n.r.skip(why, 1)
	n.mu.Lock()
	defer n.mu.Unlock()
	if list := n.of[why]; len(list) < 60 && !slices.ContainsFunc(list, func(x string) bool { return strings.HasSuffix(x, "\t"+a.name) }) {
		n.of[why] = append(n.of[why], place(n.c, n.path, n.f.Lines(), a.off)+"\t"+a.name)
	}
}

// spot is a place of a file of V.
type spot struct {
	path string
	off  int
}

func (n *namesOf) judge() {
	add := func(sp syntax.Span) { // a name that V was not asked about
		if _, ok := n.asked[sp.Pos()]; !ok {
			n.asked[sp.Pos()] = len(n.list)
			n.list = append(n.list, answer{off: sp.Pos(), name: sp.Text(n.f.Text())})
		}
	}
	tokens, _, _ := syntax.Tokens(n.f.Text(), 0, len(n.f.Text()))
	for _, t := range tokens {
		if t.Kind == syntax.Name {
			add(syntax.Span{P: t.Pos, E: t.End})
		}
	}
	module := map[int]bool{}
	for _, t := range ide.Tokens(n.s, n.path) {
		module[t.Span.Pos()] = t.Type == 0
		add(t.Span)
	}
	for _, a := range n.list {
		all, v := n.ours(a.off), spot{a.def, a.at}
		ours := all[0]
		if slices.Contains(all, v) { // a branch for several types has several
			ours = v
		}
		if ours != v && v.path == n.rel && strings.HasSuffix(n.f.Text()[:a.off], ".") && n.declared(v, a.name).kind == "local" {
			v = spot{} // no name after a dot is a local: V says nothing about it
		}
		why := n.better(a.off, a.name, ours, v)
		where := place(n.c, n.path, n.f.Lines(), a.off)
		bad := func(what string) {
			if n.apart != "" {
				n.skip("not the same, but V was asked with other flags: "+n.apart, a)
				return
			}
			n.r.bad(what+": "+n.around(a.off), where, "%s: %s:%d, V says %s:%d", a.name, ours.path, ours.off, v.path, v.off)
		}
		switch {
		case a.name == "_":
			n.r.ok("_, which names nothing", 1)
		case (a.name == "C" || a.name == "JS") && strings.HasPrefix(n.f.Text()[a.off+len(a.name):], "."):
			n.r.ok("C and JS, which name nothing: what follows is judged", 1)
		case ours == v && ours.path != "":
			n.r.ok("definitions as in V", 1)
		case ours == v && slices.Contains(n.basic, a.name):
			n.r.ok("types of the language, which have no declaration", 1)
		case v == spot{n.rel, a.off} && ours.path == "" && slices.Contains(n.basic, a.name):
			n.r.ok("types of the language, which have no declaration", 1)
		case why != "":
			n.r.ok(why, 1)
		case v.path == "" && ours.path != "" && module[a.off]:
			if n.isModule(a.name, ours.path) {
				n.r.ok(n.quiet+": modules that lead to their folder", 1)
			} else if n.missing(a.name) {
				n.skip("modules that are not in V", a)
			} else {
				bad("not that module")
			}
		case v.path == "" && ours.path != "" && !n.names(ours, a.name) && !magic[a.name]:
			bad("leads to another name")
		case v.path == "":
			n.silent(a, ours, bad)
		case module[a.off] && filepath.Dir(ours.path) == filepath.Dir(v.path):
			n.r.ok("modules: V leads to the member that follows, which is there", 1)
		case ours.path == v.path && strings.HasSuffix(n.text(v)[:max(0, ours.off-v.off)], "."):
			n.r.ok("definitions as in V, which includes the C. before the name", 1)
		case ours.path == "":
			bad("nothing")
		case n.within(ours, v):
			n.r.ok("definitions: V leads into the value of what has that name", 1)
		case n.names(ours, a.name) && !n.names(v, a.name):
			bad("V leads to another name")
		case v == spot{n.rel, a.off}:
			bad("V leads to the name itself")
		default:
			bad("another")
		}
	}
}

// others returns the flags that change which code there is and that t does not have. V
// has them from comments such as `// vtest vflags: -d http3`.
func others(flags string, t project.Target) string {
	var out []string
	f := strings.Fields(flags)
	for i := 0; i < len(f); i++ {
		has := ""
		switch f[i] {
		case "-os":
			has = t.OS
		case "-arch":
			has = t.Arch
		case "-d":
			has = t.Define
		case "-gc":
			has = "boehm"
		case "-autofree", "-ownership", "-prealloc":
			out = append(out, f[i])
			continue
		default:
			continue
		}
		if i++; i < len(f) && f[i] != has {
			out = append(out, f[i-1]+" "+f[i])
		}
	}
	return strings.Join(out, " ")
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
	return strings.HasSuffix(dir, "/"+name) || name == moduleOf(n.f.Unit().File) && filepath.Dir(file) == filepath.Dir(n.rel)
}

// missing reports whether the module that this file names so has no folder.
func (n *namesOf) missing(name string) bool {
	for _, im := range n.f.Unit().Imports {
		if im.Name == name {
			dir := "/" + strings.ReplaceAll(im.Path, ".", "/")
			return !slices.ContainsFunc(n.c.all, func(p string) bool { return strings.HasSuffix(filepath.ToSlash(filepath.Dir(p)), dir) })
		}
	}
	return false
}

// within reports whether v is in the value of the constant or variable declared at a place.
func (n *namesOf) within(at, v spot) bool {
	f := n.s.File(filepath.Join(n.c.root, at.path))
	if at.path != v.path || f == nil {
		return false
	}
	f.Unit().File.Fill()
	for _, x := range f.Unit().File.PathTo(at.off) {
		var value syntax.Expr
		switch x := x.(type) {
		case *syntax.ConstSpec:
			value = x.Value
		case *syntax.DefineStmt:
			value = x.Rhs[len(x.Rhs)-1]
		}
		if value != nil && at.off < value.Pos() && value.Pos() <= v.off && v.off < value.End() {
			return true
		}
	}
	return false
}

// ours returns the places that vlupus leads to, an empty one if there are none.
func (n *namesOf) ours(off int) (all []spot) {
	for _, l := range ide.Definition(n.s, n.path, off) {
		all = append(all, spot{n.c.rel(l.File.Path), l.Span.Pos()})
	}
	if all == nil {
		all = []spot{{}}
	}
	return all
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
	if m := word.FindStringSubmatch(n.text(at)); m != nil {
		return m[1] == strings.TrimPrefix(name, "@")
	}
	return strings.HasPrefix(n.text(at), name) // an operator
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
