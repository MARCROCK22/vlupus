package ide

import (
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

// graph tells what the files and modules of a snapshot use. A file leads to the
// module it is in and to those it imports, and a module to its files.
type graph struct {
	s    *cache.Snapshot
	next map[string][]string
}

// newGraph has the given files, and all that they lead to.
func newGraph(s *cache.Snapshot, files []string) *graph {
	g := &graph{s, map[string][]string{}}
	for todo := files; len(todo) > 0; {
		found := make([][]string, len(todo))
		cache.Parallel(len(todo), func(i int) { found[i] = g.edges(todo[i]) })
		for i, n := range todo {
			g.next[n] = found[i]
		}
		var more []string
		seen := map[string]bool{}
		for _, list := range found {
			for _, n := range list {
				if _, known := g.next[n]; !known && !seen[n] {
					seen[n] = true
					more = append(more, n)
				}
			}
		}
		todo = more
	}
	return g
}

func (g *graph) edges(n string) (out []string) {
	if !cache.IsSource(n) {
		_, dirs := g.s.Spread(n)
		for _, dir := range dirs {
			for _, name := range g.s.List(dir) {
				if filepath.Ext(name) == ".v" && !project.IsTest(name) {
					out = append(out, filepath.Join(dir, name))
				}
			}
		}
		return out
	}
	f := g.s.File(n)
	if f == nil {
		return nil
	}
	imports := outlineOf(f).imports
	if filepath.Ext(n) == ".vsh" {
		imports = append(slices.Clone(imports), "os") // scripts have it by themselves
	} else {
		home, _ := g.s.Spread(filepath.Dir(n))
		out = append(out, home)
	}
	for _, im := range imports {
		if dir := g.s.Import(n, im); dir != "" {
			out = append(out, dir)
		}
	}
	return out
}

// users returns all that leads to a node, itself included.
func (g *graph) users(n string) map[string]bool {
	back := map[string][]string{}
	for from, list := range g.next {
		for _, to := range list {
			back[to] = append(back[to], from)
		}
	}
	return closure(back, []string{n})
}

// closure returns the nodes that edges lead to from some of them, those included.
func closure(edges map[string][]string, from []string) map[string]bool {
	seen := map[string]bool{}
	for len(from) > 0 {
		n := from[len(from)-1]
		from = from[:len(from)-1]
		if !seen[n] {
			seen[n] = true
			from = append(from, edges[n]...)
		}
	}
	return seen
}

// everywhere reports whether every file can use what o declares without importing
// anything.
func everywhere(s *cache.Snapshot, o *sema.Object) bool {
	b := s.World(s.Config.Target).Builtin
	return o.Pkg == nil || b != nil && o.Pkg.Dir == b.Dir
}

// seeing keeps the files that can come across what o declares. The others are of
// programs without its module.
func seeing(s *cache.Snapshot, files []string, o *sema.Object) []string {
	if everywhere(s, o) {
		return files
	}
	if cache.IsSource(o.Pkg.Key) { // a program or a test, that nothing imports
		return slices.DeleteFunc(files, func(f string) bool { return f != o.Pkg.Key })
	}
	users := newGraph(s, files).users(o.Pkg.Dir)
	return slices.DeleteFunc(files, func(f string) bool { return !users[f] })
}

// related lists the files under roots of the programs that the module of o takes part
// in.
func related(s *cache.Snapshot, roots []string, o *sema.Object) []string {
	files := s.Sources(roots)
	if everywhere(s, o) {
		return files
	}
	g := newGraph(s, files)
	var users []string
	if cache.IsSource(o.Pkg.Key) {
		users = []string{o.Pkg.Key}
		g = newGraph(s, users)
	} else {
		for n := range g.users(o.Pkg.Dir) {
			users = append(users, n)
		}
	}
	in := closure(g.next, users)
	files = slices.DeleteFunc(files, func(f string) bool { return !in[f] })
	if o.Unit != nil && !slices.Contains(files, o.Unit.Path) {
		files = append(files, o.Unit.Path)
	}
	return files
}

// mentions reports whether a name appears in a text as a whole word.
func mentions(src, name string) bool {
	if name == "" {
		return false
	}
	for at := 0; ; {
		i := strings.Index(src[at:], name)
		if i < 0 {
			return false
		}
		from, to := at+i, at+i+len(name)
		if !isWord(name[0]) || (from == 0 || !isWord(src[from-1])) && (to == len(src) || !isWord(src[to])) {
			return true
		}
		at = to
	}
}
