package cache

import (
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// private is a function or a constant that only its module can name.
type private struct {
	name *syntax.Ident
	of   string // the type of a constant that belongs to one, and a dot
	kind string
	hash uint32 // as in words
}

// privates are those of a file, and how many times the code of the file has the name of each.
type privates struct {
	list  []private
	times []int
	index map[string]int
}

type (
	privatesKey struct{}
	wordsKey    struct{}
)

// worded is what matters of a file for the names of others.
type worded struct {
	Outline
	templates bool // it compiles some, which can name anything
}

// unused returns the private functions and constants of a file that nothing in its module names.
// It goes by the words, in any file of the module: V compiles only some of them, and only a part
// of each. Like V, it does not look at tests and scripts.
func (s *Snapshot) unused(path string, in *sema.Info) []sema.Diag {
	if in.Silent() || in.Pkg.Name == "builtin" || project.IsTest(filepath.Base(path)) || filepath.Ext(path) != ".v" {
		return nil
	}
	f := s.File(path)
	p := f.whatIsPrivate()
	if len(p.list) == 0 {
		return nil
	}
	times := p.times
	if len(f.again) > 0 {
		times = slices.Clone(times)
		for i := range f.again {
			a := &f.again[i]
			p.count(f.base.Unit().File, a.was.Span, func(i int) { times[i]-- })
			now := a.unit.File
			p.count(now, syntax.Span{E: int32(len(now.Src))}, func(i int) { times[i]++ })
		}
	}
	var alone []private
	for i, x := range p.list {
		if times[i] == 1 { // only where it is declared
			alone = append(alone, x)
		}
	}
	if len(alone) == 0 || len(f.SyntaxErrors()) > 0 || f.worded().templates {
		return nil
	}
	_, dirs := s.Spread(filepath.Dir(path))
	for _, dir := range dirs {
		for _, name := range s.List(dir) {
			at := filepath.Join(dir, name)
			if at == path || !IsSource(name) {
				continue
			}
			if o := s.File(at); o != nil {
				if o.worded().templates {
					return nil
				}
				if alone = slices.DeleteFunc(alone, o.names); len(alone) == 0 {
					return nil
				}
			}
		}
	}
	out := make([]sema.Diag, len(alone))
	for i, x := range alone {
		at := x.name.Span
		if f.base != nil {
			at, _ = f.here(f.base.Unit(), at)
		}
		out[i] = sema.Diag{Span: at, Severity: sema.Notice, Code: "unused-" + x.kind, Msg: "unused " + x.kind + " `" + x.of + x.name.Name + "`"}
	}
	return out
}

// whatIsPrivate returns the privates of the file, or of the one that it is based on.
func (f *File) whatIsPrivate() *privates {
	if f.base != nil {
		return f.base.whatIsPrivate()
	}
	if p, ok := f.Kept(privatesKey{}).(*privates); ok {
		return p
	}
	p := &privates{}
	file := f.Unit().File
	if !file.Translated {
		for _, d := range file.Decls {
			p.add(file, d)
		}
	}
	if len(p.list) > 0 {
		p.times = make([]int, len(p.list))
		p.count(file, syntax.Span{E: int32(len(file.Src))}, func(i int) { p.times[i]++ })
	}
	f.Keep(privatesKey{}, p)
	return p
}

func (p *privates) add(file *syntax.File, d syntax.Stmt) {
	add := func(of string, id *syntax.Ident, kind string) {
		if h, ok := hashOf(id.Name); ok {
			if p.index == nil {
				p.index = map[string]int{}
			}
			if _, twice := p.index[id.Name]; !twice {
				p.index[id.Name] = len(p.list)
				p.list = append(p.list, private{id, of, kind, h})
			}
		}
	}
	switch d := d.(type) {
	case *syntax.ConstDecl:
		for _, c := range d.Specs {
			if !d.Pub && c.Lang == "" && !strings.HasPrefix(c.Name.Name, "_") {
				of := ""
				if c.Static != nil {
					of = c.Static.Name + "."
				}
				add(of, c.Name, "constant")
			}
		}
	case *syntax.FnDecl:
		if d.Pub || d.Lang != "" || d.Receiver != nil || d.Static != nil || d.Body == nil {
			return
		}
		switch name := d.Name.Name; {
		case name == "main", name == "init", name == "cleanup", strings.HasPrefix(name, "test_"), strings.HasPrefix(name, "testsuite_"),
			strings.HasPrefix(name, "before_"), strings.HasPrefix(name, "after_"), strings.HasPrefix(name, "bare_"): // V calls these
			return
		}
		if slices.ContainsFunc(d.Attrs, func(a *syntax.Attr) bool { // and C, or who reads it, these
			text := a.Text(file.Src)
			return strings.Contains(text, "export") || strings.Contains(text, "markused") || strings.Contains(text, "structor")
		}) {
			return
		}
		add("", d.Name, "function")
	}
}

// count calls f with the place in the list of each name that the code has there. What a string
// has counts too, but not what a comment does.
func (p *privates) count(file *syntax.File, at syntax.Span, f func(i int)) {
	src, notes := file.Src, file.Comments()
	next, _ := slices.BinarySearchFunc(notes, at.P, func(c syntax.Comment, off int32) int { return int(c.Pos - off) })
	for i := int(at.P); i < int(at.E); i++ {
		if next < len(notes) && i >= int(notes[next].Pos) {
			i = int(notes[next].End) - 1
			next++
			continue
		}
		if !inWord[src[i]] {
			continue
		}
		from := i
		for i < len(src) && inWord[src[i]] {
			i++
		}
		if n, ok := p.index[src[from:i]]; ok {
			f(n)
		}
		i--
	}
}

// worded returns the words of the file, or of the one that it is based on.
func (f *File) worded() *worded {
	if f.base != nil {
		return f.base.worded()
	}
	if w, ok := f.Kept(wordsKey{}).(*worded); ok {
		return w
	}
	b := outliners.Get().(*outliner)
	defer outliners.Put(b)
	w := &worded{}
	w.words = slices.Clone(b.words.of(f.src))
	for _, name := range []string{"$tmpl", "$veb", "$vweb"} {
		w.templates = w.templates || strings.Contains(f.src, name)
	}
	f.Keep(wordsKey{}, w)
	return w
}

// names reports whether the file has the name of x.
func (f *File) names(x private) bool {
	name, was := x.name.Name, false
	known := f.worded().has(x.hash)
	for i := range f.again {
		a := &f.again[i]
		if Mentions(a.unit.File.Src, name) {
			return true
		}
		was = was || known && Mentions(f.base.src[a.was.P:a.was.E], name)
	}
	return known && (!was || Mentions(f.Text(), name))
}

// sameUnused reports whether what has changed inside of other files since o leaves unused the same
// names of this one.
func (s *Snapshot) sameUnused(o *Snapshot, path string) bool {
	_, dirs := s.Spread(filepath.Dir(path))
	changed := func(a, b map[string]*File) bool {
		for p, f := range a {
			if p != path && b[p] != f && slices.Contains(dirs, filepath.Dir(p)) {
				return true
			}
		}
		return false
	}
	if !changed(s.edited, o.edited) && !changed(o.edited, s.edited) {
		return true
	}
	in := s.check(path)
	return in == nil || slices.Equal(s.unused(path, in), o.unused(path, in))
}
