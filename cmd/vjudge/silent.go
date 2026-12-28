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
					if a.def == path && (a.at == a.off || a.at == a.off-len("C.")) {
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
	kind  string         // field, method, fn, value, type or local
	lang  string         // C or JS
	owner string         // the type that has it, if any does
	fn    *syntax.FnDecl // the function it is local to
	in    syntax.Node    // what a local can be used in, nil for the whole of a script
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
			d.kind = "field"
			switch t := path[max(0, i-2)].(type) {
			case *syntax.StructDecl:
				d.owner, d.lang = nameOf(t.Name), t.Lang
			case *syntax.InterfaceDecl:
				d.owner, d.lang = nameOf(t.Name), t.Lang
			case *syntax.EnumDecl:
				d.owner = nameOf(t.Name)
			}
			return d
		case *syntax.FnDecl:
			if p.Name == id {
				d.kind, d.lang = "fn", p.Lang
				if p.Receiver != nil {
					d.kind = "method"
					d.owner = lastName(src[p.Receiver.Type.Pos():p.Receiver.Type.End()])
				} else if p.Static != nil {
					d.owner = p.Static.Name
				} else if i > 1 {
					if t, ok := path[i-2].(*syntax.InterfaceDecl); ok {
						d.kind, d.owner = "method", nameOf(t.Name)
					}
				}
				return d
			}
		case *syntax.ConstSpec, *syntax.GlobalSpec:
			d.kind = "value"
			return d
		case *syntax.StructDecl:
			d.kind, d.lang = "type", p.Lang
			return d
		case *syntax.InterfaceDecl:
			d.kind, d.lang = "type", p.Lang
			return d
		case *syntax.TypeDecl:
			d.kind, d.lang = "type", p.Lang
			return d
		case *syntax.EnumDecl:
			d.kind = "type"
			return d
		}
		break
	}
	d.kind, d.fn = "local", function(path)
	for _, x := range path {
		switch x.(type) {
		case *syntax.Block, *syntax.FnDecl, *syntax.FnLit, *syntax.Lambda, *syntax.If, *syntax.ForIn:
			d.in = x
		}
	}
	return d
}

// better tells why the place at of vlupus is right although V leads the name at off to v,
// which has the same name. V looks for the names after a dot, and others, by their text.
func (n *namesOf) better(off int, name string, at, v spot) string {
	if at.path == "" || !n.names(at, name) || !n.names(v, name) {
		return ""
	}
	ours, theirs, here := n.declared(at), n.declared(v), spot{n.c.rel(n.path), off}
	src := n.f.Text()
	switch {
	case at == here && (ours.kind != "local" || theirs.kind != "local"):
		return "declarations, for which V leads to another one of that name"
	case ours.kind == "local" && theirs.kind != "local" && at.path == here.path && at.off < off &&
		(ours.in == nil || off < ours.in.End()) && !strings.HasSuffix(src[:off], "."):
		return "local variables, for which V leads to what the module declares with that name"
	case ours.kind == "field" && theirs.kind == "method" && !strings.HasPrefix(src[off+len(name):], "("):
		return "fields that are not called, for which V leads to the method of that name"
	case ours.lang != "" && ours.lang == theirs.lang && ours.kind == theirs.kind && ours.owner == theirs.owner:
		return "names of C, for which V leads to another declaration of the same"
	}
	return ""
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

// alone tells whether at is the only declaration that the name a could stand for, and why.
func (n *namesOf) alone(list []answer, i int, at spot) (bool, string) {
	a, src := list[i], n.f.Text()
	path := n.f.Unit().File.PathTo(a.off)
	module, member, receiver, lang := "", false, "", ""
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
				lang = x.Name
				break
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
		case lang != "":
			if d.lang != lang || d.owner != "" {
				continue
			}
		case module != "":
			if d.kind == "local" || d.owner != "" || !strings.HasSuffix("/"+folder, "/"+module) {
				continue
			}
		case member:
			if d.owner == "" || receiver != "" && d.owner != receiver {
				continue
			}
		case d.kind == "local":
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
	case lang != "":
		return true, "a declaration of that name of C"
	case len(could) > 1:
		return false, "several declarations have that name"
	}
	return true, "the only declaration that it could be"
}
