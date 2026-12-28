package main

import (
	"hash/fnv"
	"net/url"
	"path/filepath"
	"slices"
	"strings"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/project"
)

// site is where the name of a declaration is.
type site struct {
	path string
	at   lsp.Position
}

// global is a declaration as workspace/symbol shows it.
type global struct {
	lsp.SymbolInformation
	short string // the name without what is before the last dot
	site
}

// globals has what all the files declare at their top level, by place and by short name.
type globals struct {
	at     map[site]*global
	named  map[string][]*global
	folded map[string][]*global // by the name in lower case
	early  int
}

func (j *judge) globals() *globals {
	g := &globals{at: map[site]*global{}, named: map[string][]*global{}, folded: map[string][]*global{}}
	for _, path := range j.c.all {
		f := j.files[path]
		hidden := slices.ContainsFunc(strings.Split(j.c.rel(filepath.Dir(path)), "/"), func(dir string) bool { return dir != "." && project.SkipDir(dir) })
		for _, d := range f.decls {
			x := &global{short: f.text(d.name), site: site{path, f.position(d.name.from)}}
			if hidden {
				if j.c.ours(x.short) {
					j.r.unjudged("workspace/symbol: in testdata and folders with a dot, which have no code of the project", 1)
				}
				continue
			}
			x.Name, x.Kind, x.ContainerName = f.name(d), kindNumbers[d.kind], f.module
			x.Location = lsp.Location{URI: uriOf(path), Range: f.rangeOf(d.name)}
			g.at[x.site] = x
			g.named[x.short] = append(g.named[x.short], x)
			g.folded[strings.ToLower(x.short)] = append(g.folded[strings.ToLower(x.short)], x)
		}
	}
	return g
}

// mostFound is how many results there are when more fit, unless there are more exact ones.
const mostFound = 200

// fit tells how well a name matches a query, less being better: the same, the same but for
// the case, its beginning, the beginning but for the case, a part, or its letters in order.
func fit(name, query string) int {
	low, q := strings.ToLower(name), strings.ToLower(query)
	switch {
	case name == query:
		return 0
	case low == q:
		return 1
	case strings.HasPrefix(name, query):
		return 2
	case strings.HasPrefix(low, q):
		return 3
	case strings.Contains(low, q):
		return 4
	}
	for i := range len(low) {
		if q != "" && low[i] == q[0] {
			q = q[1:]
		}
	}
	if q == "" {
		return 5
	}
	return 6
}

// find asks for a name and checks all the results. It returns how good the worst is.
func (j *judge) find(s *session, g *globals, query string) (got map[site]bool, worst int) {
	var list []lsp.SymbolInformation
	if err := s.ask("workspace/symbol", lsp.WorkspaceSymbolParams{Query: query}, &list); err != nil {
		j.r.bad("workspace/symbol: fails", query, "%v", err)
		return nil, 0
	}
	got = map[site]bool{}
	near := func(name string) int {
		return min(fit(name, query), fit(name[strings.LastIndexByte(name, '.')+1:], query))
	}
	for _, x := range list {
		path, _ := url.PathUnescape(strings.TrimPrefix(x.Location.URI, "file://"))
		at := site{path, x.Location.Range.Start}
		n := near(x.Name)
		if n > 5 {
			j.r.bad("workspace/symbol: does not have what was asked for", query, "%s", x.Name)
		} else if n < worst && n < 2 {
			j.r.bad("workspace/symbol: exact after others", query, "%s", x.Name)
		}
		worst = max(worst, n)
		if got[at] {
			j.r.bad("workspace/symbol: twice", query, "%v", x)
		}
		got[at] = true
		want := g.at[at]
		if f := j.files[at.path]; f != nil && f.wrong != "" {
			continue
		}
		if want == nil {
			j.r.bad("workspace/symbol: not a declaration", query, "%v", x)
		} else if x != want.SymbolInformation {
			j.r.bad("workspace/symbol: wrong", query, "got %v, want %v", x, want.SymbolInformation)
		}
	}
	return got, worst
}

// names checks what is found with a name, with other capitals and with a part of it.
func (j *judge) names(s *session, g *globals, name string) {
	right := 0
	check := func(found bool, by, query string, x *global) {
		if found {
			right++
		} else {
			j.r.bad("workspace/symbol: not found by "+by, j.c.rel(x.path), "%s with %q", x.Name, query)
		}
	}
	got, _ := j.find(s, g, name)
	for _, x := range g.named[name] {
		check(got[x.site], "its name", name, x)
	}
	other := strings.ToUpper(name)
	if other == name {
		other = strings.ToLower(name)
	}
	if other != name {
		got, _ = j.find(s, g, other)
		for _, x := range g.folded[strings.ToLower(name)] {
			check(got[x.site], "its name with other capitals", other, x)
		}
	}
	if len(name) > 3 {
		for _, part := range []string{name[:len(name)-1], name[1:]} {
			got, worst := j.find(s, g, part)
			crowded := 0 // out of the results, which have no worse ones
			for _, x := range g.named[name] {
				if !got[x.site] && len(got) >= mostFound && worst <= fit(name, part) {
					crowded++
					continue
				}
				check(got[x.site], "a part of its name", part, x)
			}
			j.r.unjudged("workspace/symbol: a part of a name with more results as good as fit", crowded)
		}
	}
	for _, x := range g.named[name] {
		if x.Name != name { // with the type of a method
			got, _ := j.find(s, g, x.Name)
			check(got[x.site], "its name with the type", x.Name, x)
		}
	}
	j.r.ok("workspace/symbol: declarations found by queries", right)
}

// ours reports whether the part of this process has a name to check.
func (c *corpus) ours(name string) bool {
	h := fnv.New32a()
	h.Write([]byte(name))
	return h.Sum32()%c.parts == c.part
}

func (j *judge) workspaceSymbols(sessions chan *session, g *globals) {
	var wg sync.WaitGroup
	for name := range g.named {
		if !j.c.ours(name) {
			continue
		}
		s := <-sessions
		wg.Go(func() {
			defer func() { sessions <- s }()
			j.names(s, g, name)
		})
	}
	wg.Wait()
}

// whileLoading asks a server that has just begun, which has nothing of the project yet.
func (j *judge) whileLoading(s *session, g *globals) {
	var wg sync.WaitGroup
	for name := range g.named {
		if g.early++; g.early%20 == 0 {
			break
		}
		wg.Go(func() { j.names(s, g, name) })
	}
	wg.Wait()
}
