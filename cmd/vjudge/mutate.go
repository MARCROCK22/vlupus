package main

import (
	"cmp"
	"fmt"
	"path/filepath"
	"regexp"
	"slices"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// bundle is some files that V compiles together.
type bundle struct {
	key    string // a file, or the folder of a module
	target project.Target
	paths  []string
	size   int
}

const (
	small        = 1 << 16 // bytes of a program that is not worth sharing out
	perRun       = 100000  // lines of copies that V gets at once
	copiesAtOnce = 50      // copies with a syntax error that V gets at once
	tries        = 40      // times that V reads those of a batch
)

// apart has the lines that there are between two mutants of the same copy, the first
// time and for those that are still in doubt. In the last one each has its own copy.
var apart = []int{10, 40, 160, 1 << 30}

// mutations breaks the functions of every file, in copies of them that are added to the
// file, and compares what is said about each.
func mutations(c *corpus, r *report) error {
	cfg := project.Detect(c.root)
	s := cache.New(cfg)
	by := map[string]*bundle{}
	for _, path := range c.all {
		_, pkg, _ := s.PackageOf(path)
		if pkg == nil {
			continue
		}
		t := cfg.Target.For(filepath.Base(path))
		k := fmt.Sprint(c.rel(pkg.Key), t)
		if by[k] == nil {
			by[k] = &bundle{key: pkg.Key, target: t}
		}
		by[k].paths = append(by[k].paths, path)
		by[k].size += s.File(path).Len()
	}
	var names []string
	for k, p := range by {
		if p.size > small || c.mine(k) {
			names = append(names, k)
		}
	}
	slices.SortFunc(names, func(a, b string) int { return cmp.Or(cmp.Compare(hashOf(a), hashOf(b)), cmp.Compare(a, b)) })
	shops, err := workshops(c.root)
	if err != nil {
		return err
	}
	work := make(chan func(v *workshop))
	var wg sync.WaitGroup
	for _, v := range shops {
		wg.Go(func() {
			for f := range work {
				f(v)
			}
		})
	}
	for _, k := range names {
		p := by[k]
		for i, all := range p.batches(r, s, c.mine(k)) {
			if p.size > small && !c.mine(fmt.Sprint(k, i)) {
				continue
			}
			r.ok("mutants", count(all))
			t := &tryout{corpus: c, report: r, s: s, p: p}
			work <- func(v *workshop) {
				t.v = v
				t.judge(all)
			}
		}
	}
	close(work)
	wg.Wait()
	return nil
}

// batches makes the copies of the functions of a program, some for each time that V reads
// it. Only one part of the judge tells what is left out.
func (p *bundle) batches(r *report, s *cache.Snapshot, tell bool) [][]*clone {
	var all []*clone
	for _, path := range p.paths {
		in := s.Check(path)
		if in.Silent() {
			if tell {
				r.skip("files that vlupus says nothing about", 1)
			}
			continue
		} else if elsewhere.MatchString(in.Unit.File.Src) {
			if tell {
				r.skip("files with a `#line`, for which V says other places", 1)
			}
			continue
		}
		for _, d := range in.Unit.File.Decls {
			d, ok := d.(*syntax.FnDecl)
			if !ok || d.Body == nil || d.Body.RBrace < 0 || d.Lang != "" || d.Comptime {
				continue
			}
			list := mutants(in, d)
			if len(d.TypeParams) > 0 || d.Receiver != nil && isGeneric(d.Receiver.Type) {
				if tell {
					r.skip("mutants of generic functions, that V checks only if somebody calls them", len(list))
				}
				continue
			}
			head := 0 // those before the body, that change what it means
			for head < len(list) && list[head].where.P <= d.Body.P {
				head++
			}
			all = append(all, copies(s, path, d, list[:head], apart[0])...)
			all = append(all, copies(s, path, d, list[head:], apart[0])...)
		}
	}
	return slices.Collect(chunks(all))
}

var elsewhere = regexp.MustCompile(`(?m)^\s*#line `)

func isGeneric(t syntax.Expr) bool {
	switch t := t.(type) {
	case *syntax.PrefixType:
		return isGeneric(t.X)
	case *syntax.Index:
		return true
	}
	return false
}
