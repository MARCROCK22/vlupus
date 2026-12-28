package main

import (
	"cmp"
	"context"
	"fmt"
	"maps"
	"regexp"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// fixes breaks the code in each way that an action repairs, in every place where that can
// be done. What each action leaves has to be the code as it was, or something else that V
// accepts.
func init() { tracks["actions-fix"] = fixes }

// damage is a change that should be repaired.
type damage struct {
	kind  string
	edits []ide.Edit
	in    syntax.Span    // the declaration that it is in
	fn    *syntax.FnDecl // the function whose body it is in, if it is
}

func cut(from, to int) ide.Edit { return put(from, to, "") }

func put(from, to int, text string) ide.Edit {
	return ide.Edit{Span: syntax.Span{P: int32(from), E: int32(to)}, New: text}
}

// lineOf returns the stretch from the beginning of the line of from to that after to.
func lineOf(src string, from, to int) (int, int) {
	start := strings.LastIndexByte(src[:from], '\n') + 1
	if i := strings.IndexByte(src[to:], '\n'); i >= 0 {
		return start, to + i + 1
	}
	return start, len(src)
}

var sectionOfFields = regexp.MustCompile(`(?m)^[ \t]*(pub[ \t]+)?mut[ \t]*:[ \t]*\r?\n`)

// damages lists all that can be done to a file.
func damages(in *sema.Info, unusedImport string) (out []damage) {
	f := in.Unit.File
	src := f.Src
	var decl syntax.Span
	var fn *syntax.FnDecl
	add := func(kind string, edits ...ide.Edit) {
		d := damage{kind: kind, edits: edits, in: decl}
		if fn != nil && inBody(fn, edits) {
			d.fn = fn
		}
		out = append(out, d)
	}
	for _, im := range f.Imports {
		decl = im.Span
		from, to := lineOf(src, im.Pos(), im.End())
		add("remove an import", cut(from, to))
	}
	if n := len(f.Imports); n > 0 && unusedImport != "" {
		_, to := lineOf(src, f.Imports[n-1].Pos(), f.Imports[n-1].End())
		add("import what is not used", put(to, to, "import "+unusedImport+"\n"))
	}
	handled := map[syntax.Node]bool{} // calls whose failure is dealt with, or that cannot fail there
	misspelled := map[string]bool{}
	visit := func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.DefineStmt:
			from, to := n.Vars[len(n.Vars)-1].End(), n.Rhs[0].Pos()
			op := strings.Index(src[from:to], ":=")
			if op < 0 || slices.ContainsFunc(n.Vars, func(b *syntax.Binding) bool { return b.Kind != 0 }) {
				break
			}
			var edits []ide.Edit
			for _, b := range n.Vars {
				if b.Mut {
					edits = append(edits, cut(b.Pos(), b.Name.Pos()))
				}
			}
			add("assign instead of declaring", append(edits, put(from+op, from+op+2, "="))...)
		case *syntax.AssignStmt:
			if _, ok := n.Lhs[0].(*syntax.Ident); ok && len(n.Lhs) == 1 && n.Op == syntax.Assign {
				from := n.Lhs[0].End()
				if op := strings.IndexByte(src[from:n.Rhs[0].Pos()], '='); op >= 0 {
					add("declare instead of assigning", put(from+op, from+op+1, ":="))
				}
			}
		case *syntax.Postfix:
			if n.Op == syntax.Not || n.Op == syntax.Question {
				handled[n.X] = true
				end := n.End()
				add("remove a "+src[end-1:end], cut(n.X.End(), end))
				add("another sign for "+src[end-1:end], put(end-1, end, map[string]string{"!": "?", "?": "!"}[src[end-1:end]]))
			}
		case *syntax.OrExpr:
			handled[n.X] = true
			add("remove an or", cut(n.X.End(), n.End()))
		case *syntax.Guard:
			handled[n.X] = true
		case *syntax.Spawn:
			handled[n.X] = true
		case *syntax.Call:
			if !handled[n] && n.RParen > 0 && in.TypeOf(n) != nil {
				add("add a !", put(n.End(), n.End(), "!"))
				add("add an or", put(n.End(), n.End(), " or {}"))
			}
		case *syntax.Binding:
			if n.Mut && n.Kind == 0 {
				add("remove the mut of a variable", cut(n.Pos(), n.Name.Pos()))
			}
		case *syntax.Param:
			if n.Mut && n.Name != nil && strings.HasPrefix(src[n.Pos():], "mut ") {
				add("remove the mut of a parameter", cut(n.Pos(), n.Name.Pos()))
			}
		case *syntax.Arg:
			if n.Mut && n.Name == nil {
				add("remove the mut of an argument", cut(n.Pos(), n.X.Pos()))
			}
		case *syntax.StructDecl:
			for _, m := range sectionOfFields.FindAllStringIndex(src[n.Pos():n.End()], -1) {
				from, to := n.Pos()+m[0], n.Pos()+m[1]
				if line := src[from:to]; strings.Contains(line, "pub") {
					i := from + strings.Index(line, "mut")
					j := strings.LastIndexByte(src[:i], 'b') + 1
					add("remove the mut of some fields", cut(j, i+3))
				} else {
					add("remove the mut of some fields", cut(from, to))
				}
			}
		case *syntax.Match:
			if n.Comptime || len(n.Branches) < 2 {
				break
			}
			whole := !slices.ContainsFunc(n.Branches, func(b *syntax.MatchBranch) bool { return b.Else })
			for _, b := range n.Branches {
				from, to := lineOf(src, b.Pos(), b.End())
				if strings.TrimSpace(src[from:b.Pos()]) != "" || strings.TrimSpace(src[b.End():to]) != "" {
					from, to = b.Pos(), b.End()
				}
				if b.Else {
					add("remove an else", cut(from, to))
				} else if whole {
					add("remove a branch", cut(from, to))
				}
			}
		case *syntax.StructLit:
			for i, a := range n.Fields {
				if a.Name == nil {
					continue
				}
				if u := in.UseAt(a.Name.Pos()); u == nil || u.Obj == nil || !u.Obj.HasAttr("required") {
					continue
				}
				from, to := a.Pos(), a.End()
				if start, end := lineOf(src, from, to); strings.TrimSpace(src[start:from]) == "" && strings.TrimSpace(src[to:end]) == "" {
					from, to = start, end
				} else if i+1 < len(n.Fields) {
					to = n.Fields[i+1].Pos()
				} else if i > 0 {
					from = n.Fields[i-1].End()
				}
				add("remove a required field", cut(from, to))
			}
		case *syntax.FnLit:
			for i, b := range n.Captures {
				from, to := b.Pos(), b.End()
				if i+1 < len(n.Captures) {
					to = n.Captures[i+1].Pos()
				} else if i > 0 {
					from = n.Captures[i-1].End()
				}
				if len(n.Captures) == 1 {
					from, to = strings.LastIndexByte(src[:from], '['), to+1
				}
				add("remove what a function captures", cut(from, to))
			}
		case *syntax.Selector:
			if id, ok := n.X.(*syntax.Ident); ok && !misspelled[id.Name] {
				if u := in.UseAt(id.Pos()); u != nil && u.Obj != nil && u.Obj.Kind == sema.ModuleObj {
					misspelled[id.Name] = true
					add("misspell a module", put(id.End(), id.End(), "x"))
				}
			}
		}
		return true
	}
	for _, d := range f.Decls {
		decl = syntax.Span{P: int32(d.Pos()), E: int32(d.End())}
		if fn, _ = d.(*syntax.FnDecl); fn != nil {
			if t, ok := fn.Ret.(*syntax.PrefixType); ok && (t.Op == syntax.Not || t.Op == syntax.Question) {
				from, to := t.Pos(), t.Pos()+1
				if t.X == nil {
					from = len(strings.TrimRight(src[:from], " "))
				}
				add("remove the "+src[t.Pos():to]+" of a function", cut(from, to))
			}
		}
		syntax.Walk(d, visit)
	}
	return out
}

// inBody reports whether some edits only change the body of a function.
func inBody(fn *syntax.FnDecl, edits []ide.Edit) bool {
	return fn.Body != nil && fn.Body.RBrace > 0 && !slices.ContainsFunc(edits, func(e ide.Edit) bool { return e.Span.P <= fn.Body.P || e.Span.E > fn.Body.RBrace })
}

// alike reports whether V says the same about a copy of a function with another name. It
// does not look at a generic one that nobody calls.
func alike(fn *syntax.FnDecl) bool {
	generic := len(fn.TypeParams) > 0
	if fn.Receiver != nil {
		syntax.Walk(fn.Receiver.Type, func(n syntax.Node) bool {
			_, args := n.(*syntax.Index)
			generic = generic || args
			return true
		})
	}
	return !generic && !fn.Comptime && fn.Lang == "" && regexp.MustCompile(`^[@\w]`).MatchString(fn.Name.Name)
}

func fixes(c *corpus, r *report) error {
	s := cache.New(project.Detect(c.root, c.root))
	s.Index([]string{c.root}, func() bool { return true })
	j := &fixing{c: c, r: r, s: s}
	began := time.Now()
	files := slices.Clone(c.files) // the longest take the most time
	slices.SortFunc(files, func(a, b string) int { return cmp.Compare(s.File(b).Len(), s.File(a).Len()) })
	cache.Parallel(len(files), func(i int) {
		start := time.Now()
		j.file(files[i])
		if d := time.Since(start); d > 10*time.Second {
			fmt.Println(c.rel(files[i]), d.Round(time.Second))
		}
	})
	fmt.Println("the server took", time.Since(began).Round(time.Second))
	return try(c, r, s, j.trials)
}

type fixing struct {
	c *corpus
	r *report
	s *cache.Snapshot

	mu     sync.Mutex
	trials []*trial // for V to judge
}

// unused picks a module that a file does not name.
func (j *fixing) unused(path, src string) string {
	all := j.s.Modules(strings.TrimSuffix(path[:strings.LastIndexByte(path, '/')], "/"))
	for i := range all {
		if m := all[(i+len(src))%len(all)]; !cache.Mentions(src, m.Name()) && !strings.HasPrefix(path, m.Dir+"/") {
			return m.Path
		}
	}
	return ""
}

func (j *fixing) file(path string) {
	in := j.s.Check(path)
	if in == nil || len(in.Unit.File.Errors()) > 0 {
		j.r.skip("fixes: the file has syntax errors", 1)
		return
	}
	src := in.Unit.File.Src
	list := damages(in, j.unused(path, src))
	// One in the body of each function at the same time, and the others one by one.
	var rounds [][]damage
	round := map[int32]int{}
	for _, d := range list {
		if d.fn == nil {
			rounds = append(rounds, []damage{d})
			continue
		}
		n := round[d.in.P]
		round[d.in.P]++
		for len(rounds) <= n {
			rounds = append(rounds, nil)
		}
		rounds[n] = append(rounds[n], d)
	}
	before := ide.Diagnostics(j.s, path)
	for _, all := range rounds {
		j.repair(path, src, all, before)
	}
	j.organize(path, in.Unit.File)
}

// organize lets the server put the imports of a file in order: as they are, without any
// and with some more. What comes out has to be in order, with the same comments.
func (j *fixing) organize(path string, f *syntax.File) {
	var none, more []ide.Edit
	names := map[string]bool{}
	for _, im := range f.Imports {
		from, to := lineOf(f.Src, im.Pos(), im.End())
		if n := len(none); n == 0 || none[n-1].Span.End() <= from {
			none = append(none, cut(from, to))
		}
		names[strings.Join(strings.Fields(im.Text(f.Src)), " ")] = true
	}
	if n, other := len(f.Imports), j.unused(path, f.Src); n > 0 && other != "" {
		_, first := lineOf(f.Src, f.Imports[0].Pos(), f.Imports[0].End())
		_, last := lineOf(f.Src, f.Imports[n-1].Pos(), f.Imports[n-1].End())
		more = []ide.Edit{put(first, first, "import "+other+"\n")}
		if last > first {
			more = append(more, put(last, last, "import "+other+" as vj_other\n"))
		}
	}
	for what, damage := range map[string][]ide.Edit{"as they are": nil, "without them": none, "with more": more} {
		if damage == nil && what != "as they are" {
			continue
		}
		what = "organize imports, " + what
		where := j.c.rel(path) + ":1:1"
		text, _ := changed(f.Src, damage)
		s := j.s.WithEdits(map[string]string{path: text})
		order := func(s *cache.Snapshot) []ide.Edit {
			if a := ide.OrganizeImports(context.Background(), s, []string{j.c.root}, path); a != nil {
				for f, list := range a.Edits {
					if f.Path != path {
						j.r.bad(what+": it changes another file", where, "%s", j.c.rel(f.Path))
						continue
					}
					return list
				}
			}
			return nil
		}
		list := order(s)
		after, _ := changed(text, list)
		if len(list) > 0 {
			if again := order(j.s.WithEdits(map[string]string{path: after})); len(again) > 0 {
				j.r.bad(what+": it changes them twice", where, "%q", again)
			}
		}
		comments := func(src string) (all []string) {
			for _, c := range syntax.Parse(src).Comments() {
				all = append(all, src[c.Pos:c.End])
			}
			return all
		}
		if a, b := comments(text), comments(after); !slices.Equal(a, b) {
			j.r.bad(what+": it changes the comments", where, "%d are %d", len(a), len(b))
		}
		left := compose(f.Src, damage, list)
		if len(left) == 0 {
			j.r.ok(what+": they are as they were", 1)
			continue
		}
		lacks, extra := maps.Clone(names), 0
		now := syntax.Parse(after)
		for _, im := range now.Imports {
			if text := strings.Join(strings.Fields(im.Text(after)), " "); lacks[text] {
				delete(lacks, text)
			} else {
				extra++
			}
		}
		switch {
		case extra > 0 && what != "organize imports, without them":
			j.r.bad(what+": it leaves what is not used", where, "%d", extra)
			continue
		case len(lacks) > 0 && what != "organize imports, as they are":
			j.r.miss(what+": some are not there", where, "%s", strings.Join(slices.Sorted(maps.Keys(lacks)), ", "))
			continue
		case extra+len(lacks) == 0 && withoutImports(now) == withoutImports(f):
			j.r.ok(what+": they are the same", 1)
			continue
		}
		j.mu.Lock()
		j.trials = append(j.trials, &trial{what: what, where: where, path: path, edits: map[string][]ide.Edit{path: left}})
		j.mu.Unlock()
	}
}

// withoutImports returns the words of a file that are not in its imports.
func withoutImports(f *syntax.File) string {
	src := f.Src
	for _, im := range slices.Backward(f.Imports) {
		src = src[:im.Pos()] + src[im.End():]
	}
	return strings.Join(strings.Fields(src), " ")
}

// repair does some damage to a file and applies each action that the server offers for the
// problems that come.
func (j *fixing) repair(path, src string, all []damage, before []sema.Diag) {
	var edits []ide.Edit
	own := make([][]ide.Edit, len(all)) // as compose writes them
	for i, d := range all {
		edits = append(edits, d.edits...)
		own[i] = compose(src, d.edits, nil)
	}
	broken, moved := changed(src, edits)
	s := j.s.WithEdits(map[string]string{path: broken})
	known := map[string]int{}
	for _, d := range before {
		known[d.Code+d.Msg]++
	}
	found := make([]int, len(all))
	for _, p := range ide.Diagnostics(s, path) {
		if known[p.Code+p.Msg]--; known[p.Code+p.Msg] >= 0 {
			continue
		}
		i := 0 // the damage in the same function
		if len(all) > 1 {
			i = slices.IndexFunc(all, func(d damage) bool { return moved(d.in.Pos()) <= p.Span.Pos() && p.Span.Pos() <= moved(d.in.End()) })
		}
		if i < 0 {
			j.r.miss("a problem elsewhere", place(j.c, path, s.File(path).Lines(), p.Span.Pos()), "%s", p.Msg)
			continue
		}
		d := &all[i]
		found[i]++
		where := place(j.c, path, j.s.File(path).Lines(), d.edits[0].Span.Pos())
		actions := ide.Fixes(context.Background(), s, []string{j.c.root}, path, p.Span)
		if len(actions) == 0 {
			j.r.miss(d.kind+": nothing for "+p.Code, where, "%s", p.Msg)
			continue
		}
		for n, a := range actions {
			x := &trial{what: "fixes, " + d.kind + ": " + generalize(a.Title), where: where, note: p.Msg + ": " + a.Title, path: path, edits: map[string][]ide.Edit{}}
			var here []ide.Edit
			for f, list := range a.Edits {
				if f.Path == path {
					here = list
				} else {
					x.edits[f.Path] = compose(f.Text(), nil, list)
				}
			}
			here = compose(src, edits, here)
			for k, other := range own { // the rest of the damage stays as it was
				if k != i {
					here = slices.DeleteFunc(here, func(e ide.Edit) bool { return slices.Contains(other, e) })
				}
			}
			if len(here) > 0 {
				x.edits[path] = here
			}
			nth := "another action"
			if n == 0 {
				nth = "the first action"
			}
			if len(x.edits) == 0 {
				j.r.ok("fixes, "+d.kind+": "+nth+" restores the code", 1)
				continue
			}
			j.r.miss(d.kind+": "+nth+" is "+generalize(a.Title), where, "%s: %s", p.Msg, a.Title)
			if len(x.edits) == 1 && len(here) > 0 && d.fn != nil && inBody(d.fn, here) && alike(d.fn) {
				x.fn = d.fn
			}
			j.mu.Lock()
			j.trials = append(j.trials, x)
			j.mu.Unlock()
		}
	}
	for i, n := range found {
		if n == 0 {
			j.r.skip("fixes, "+all[i].kind+": the server sees no problem", 1)
		}
	}
}
