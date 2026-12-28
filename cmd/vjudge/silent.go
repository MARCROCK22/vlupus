package main

import (
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Where V does not say what a name stands for, the judge is its own list of declarations:
// if only one of them could be meant, that has to be the answer.

// declarations returns the places that V says to be the declaration of each name.
func declarations() (map[string][]spot, error) {
	parts, _ := filepath.Glob(filepath.Join(os.Getenv("ANSWERS"), "answers-*", "*.gz"))
	out := map[string][]spot{}
	var mu sync.Mutex
	var wg sync.WaitGroup
	errs := make([]error, len(parts))
	for i, p := range parts {
		wg.Go(func() {
			errs[i] = readAnswers(p, func(string) bool { return true }, func(path string, list []answer) {
				mu.Lock()
				defer mu.Unlock()
				for _, a := range list {
					if a.def == path && a.at == a.off {
						name := strings.Clone(a.name)
						out[name] = append(out[name], spot{path, a.off})
					}
				}
			})
		})
	}
	wg.Wait()
	for _, err := range errs {
		if err != nil {
			return nil, err
		}
	}
	return out, nil
}

// declared is what a place declares.
type declared struct {
	spot
	owner string         // the type that has it, if any does
	fn    *syntax.FnDecl // the function it is local to
	local bool
}

func (n *namesOf) declared(at spot) declared {
	if d, ok := n.kinds.Load(at); ok {
		return d.(declared)
	}
	d := n.declaredAt(at)
	n.kinds.Store(at, d)
	return d
}

func (n *namesOf) declaredAt(at spot) (d declared) {
	d.spot = at
	f := n.s.File(filepath.Join(n.c.root, at.path))
	if f == nil {
		return d
	}
	src := f.Text()
	f.Unit().File.Fill()
	path := f.Unit().File.PathTo(at.off)
	for i := len(path) - 1; i > 0; i-- {
		id, ok := path[i].(*syntax.Ident)
		if !ok || id.Pos() != at.off {
			continue
		}
		switch p := path[i-1].(type) {
		case *syntax.Field, *syntax.EnumField:
			switch t := path[max(0, i-2)].(type) {
			case *syntax.StructDecl:
				d.owner = nameOf(t.Name)
			case *syntax.InterfaceDecl:
				d.owner = nameOf(t.Name)
			case *syntax.EnumDecl:
				d.owner = nameOf(t.Name)
			}
			return d
		case *syntax.FnDecl:
			if p.Name == id {
				if p.Receiver != nil {
					d.owner = lastName(src[p.Receiver.Type.Pos():p.Receiver.Type.End()])
				} else if p.Static != nil {
					d.owner = p.Static.Name
				} else if i > 1 {
					if t, ok := path[i-2].(*syntax.InterfaceDecl); ok {
						d.owner = nameOf(t.Name)
					}
				}
				return d
			}
		case *syntax.ConstSpec, *syntax.GlobalSpec, *syntax.StructDecl, *syntax.InterfaceDecl, *syntax.EnumDecl, *syntax.TypeDecl:
			return d
		}
		break
	}
	d.local, d.fn = true, function(path)
	return d
}

func function(path []syntax.Node) *syntax.FnDecl {
	for _, x := range path {
		if fn, ok := x.(*syntax.FnDecl); ok {
			return fn
		}
	}
	return nil
}

func nameOf(id *syntax.Ident) string {
	if id == nil {
		return "struct"
	}
	return id.Name
}

var typeName = regexp.MustCompile(`^(?:mut |shared |[&?!]|\.\.\.)*(?:\[\w*\]|(map)\[|(?:[\w.]*\.)?@?(\w+))`)

// lastName returns the name of a type without its module: `Node` of `&list.Node[int]`.
func lastName(typ string) string {
	m := typeName.FindStringSubmatch(strings.TrimSpace(typ))
	switch {
	case m == nil:
		return ""
	case m[1]+m[2] == "":
		return "array"
	}
	return m[1] + m[2]
}

// alone tells whether at is the only declaration that the name a could stand for, and why
// not if it is not.
func (n *namesOf) alone(list []answer, i int, at spot) (bool, string) {
	a, src := list[i], n.f.Text()
	path := n.f.Unit().File.PathTo(a.off)
	module, member, receiver := "", false, ""
	if len(path) > 1 {
		id := path[len(path)-1]
		switch p := path[len(path)-2].(type) {
		case *syntax.Selector:
			if p.Sel != id {
				break
			}
			member = true
			x, ok := p.X.(*syntax.Ident)
			if !ok {
				break
			}
			if x.Name == "C" || x.Name == "JS" {
				return false, "a name of C, which V does not lead to"
			}
			for _, im := range n.f.Unit().Imports {
				if im.Name == x.Name {
					module = strings.ReplaceAll(im.Path, ".", "/")
				}
			}
			if j := slices.IndexFunc(list, func(b answer) bool { return b.off == x.Pos() }); j >= 0 {
				_, typ, _ := strings.Cut(list[j].hover, " ")
				receiver = lastName(typ)
			}
		case *syntax.EnumVal:
			member = true
		case *syntax.Arg:
			member = p.Name == id
		}
	}
	fn, dir := function(path), filepath.Dir(n.c.rel(n.path))
	var could []declared
	for _, s := range n.known[strings.TrimPrefix(a.name, "@")] {
		d := n.declared(s)
		folder := filepath.Dir(d.path)
		switch {
		case module != "":
			if d.local || d.owner != "" || !strings.HasSuffix("/"+folder, "/"+module) {
				continue
			}
		case member:
			if d.owner == "" || receiver != "" && d.owner != receiver {
				continue
			}
		case d.local:
			if d.path != n.c.rel(n.path) || d.fn != fn {
				continue
			}
		case d.owner != "" || folder != dir && folder != "vlib/builtin" && !strings.Contains(src[:a.off], a.name):
			continue
		}
		could = append(could, d)
	}
	switch {
	case !slices.ContainsFunc(could, func(d declared) bool { return d.spot == at }):
		return false, "V does not say that it is a declaration"
	case len(could) > 1:
		return false, "several declarations have that name"
	}
	return true, ""
}
