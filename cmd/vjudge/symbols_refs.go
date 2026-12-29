package main

import (
	"context"
	"slices"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

// symbols-refs checks that what is highlighted with each name is what a search for its
// references finds in the file, asked from every name. A rename changes these.
func init() {
	tracks["symbols-refs"] = func(c *corpus, r *report) error {
		names, err := listing(c.files, "names")
		if err != nil {
			return err
		}
		j := &judge{c: c, r: r, files: names}
		s := cache.New(project.Detect("", c.root))
		s.Index([]string{c.root}, func() bool { return true })
		c.each(func(path string) { j.refs(s, names[path]) })
		return nil
	}
}

// refs asks at each name of a file for what is highlighted, and for the references of each
// thing that some name stands for: they depend on nothing else. To look for them in all the
// code of V would take days, and what other files have changes nothing in this one: that is
// made sure of for the name that the file has most.
func (j *judge) refs(s *cache.Snapshot, f *listed) {
	in := func(list []ide.Reference) (out []span) {
		for _, x := range list {
			if x.File.Path == f.path {
				out = append(out, span{x.Span.Pos(), x.Span.End()})
			}
		}
		slices.SortFunc(out, func(a, b span) int { return a.from - b.from })
		return out
	}
	info := s.Check(f.path)
	known := map[*sema.Object][]span{}
	right, unknown, most, at := 0, 0, 0, 0
	for _, n := range f.names {
		lit := in(ide.Highlight(s, f.path, n.from))
		var o *sema.Object
		if u := info.UseAt(n.from); u != nil {
			o = u.Obj
		}
		refs, ok := known[o]
		if !ok || o == nil {
			refs = in(ide.References(context.Background(), s, nil, f.path, n.from))
			known[o] = refs
		}
		if len(lit) == 0 && len(refs) == 0 {
			unknown++
			continue
		}
		if len(refs) > most {
			most, at = len(refs), n.from
		}
		// Those of a field that several types have, which are of no declaration.
		one := slices.DeleteFunc(slices.Clone(lit), func(x span) bool { u := info.UseAt(x.from); return u != nil && u.Obj == nil })
		where := j.at(f, f.position(n.from))
		switch {
		case !slices.Contains(lit, n.span):
			j.bad("refs: not highlighted itself", where, "%s: %v", f.text(n.span), lit)
		case slices.Equal(lit, refs):
			right++
		case o != nil && o.Magic && len(refs) == 0:
			j.bad("refs: highlighted, and provided by the language", where, "%s", f.text(n.span))
		case o == nil, slices.Equal(one, refs):
			j.bad("refs: highlighted, and of several types", where, "%s: %d, and %d of one", f.text(n.span), len(lit), len(one))
		default:
			j.bad("refs: highlighted, and not a reference, or the other way round", where, "%s: %d highlighted, %d references", f.text(n.span), len(lit), len(refs))
		}
	}
	j.r.ok("names whose highlights are their references", right)
	j.r.nothing("names that stand for nothing in vlupus, without highlights or references", unknown)
	if most > 0 {
		near := in(ide.References(context.Background(), s, nil, f.path, at))
		if far := in(ide.References(context.Background(), s, []string{j.c.root}, f.path, at)); !slices.Equal(near, far) {
			j.bad("refs: others when all the code is looked at", j.at(f, f.position(at)), "%d and %d", len(near), len(far))
		} else {
			j.r.ok("files with the same references when all the code is looked at", 1)
		}
	}
}
