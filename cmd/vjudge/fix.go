package main

import (
	"cmp"
	"context"
	"fmt"
	"regexp"
	"slices"
	"strings"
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
	in    syntax.Span // the declaration that it is in
	inner bool        // it is inside of the body of a function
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
	var body *syntax.Block
	add := func(kind string, edits ...ide.Edit) {
		out = append(out, damage{kind, edits, decl, body != nil && edits[0].Span.P > body.P && edits[len(edits)-1].Span.E < body.E})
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
		decl, body = syntax.Span{P: int32(d.Pos()), E: int32(d.End())}, nil
		if fn, ok := d.(*syntax.FnDecl); ok {
			body = fn.Body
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

func fixes(c *corpus, r *report) error {
	s := cache.New(project.Detect(c.root, c.root))
	s.Index([]string{c.root}, func() bool { return true })
	j := &fixing{c: c, r: r, s: s}
	files := slices.Clone(c.files) // the longest take the most time
	slices.SortFunc(files, func(a, b string) int { return cmp.Compare(s.File(b).Len(), s.File(a).Len()) })
	cache.Parallel(len(files), func(i int) {
		start := time.Now()
		j.file(files[i])
		if d := time.Since(start); d > 10*time.Second {
			fmt.Println(c.rel(files[i]), d.Round(time.Second))
		}
	})
	return nil
}

type fixing struct {
	c *corpus
	r *report
	s *cache.Snapshot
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
		if !d.inner {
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
}

// repair does some damage to a file and applies each action that the server offers for the
// problems that come.
func (j *fixing) repair(path, src string, all []damage, before []sema.Diag) {
	var b strings.Builder
	at := 0
	type stretch struct{ from, to int }
	now, decls := make([]stretch, len(all)), make([]stretch, len(all)) // where each damage is, and what it is in
	for i, d := range all {
		decls[i].from = b.Len() + d.in.Pos() - at
		now[i].from = b.Len() + d.edits[0].Span.Pos() - at
		for _, e := range d.edits {
			b.WriteString(src[at:e.Span.P] + e.New)
			at = e.Span.End()
		}
		now[i].to = b.Len()
		decls[i].to = b.Len() + d.in.End() - at
	}
	b.WriteString(src[at:])
	broken := b.String()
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
			i = slices.IndexFunc(decls, func(d stretch) bool { return d.from <= p.Span.Pos() && p.Span.Pos() <= d.to })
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
			same := len(a.Edits) == 1
			for f, edits := range a.Edits {
				same = same && f.Path == path && restores(broken, src, edits, all[i], now[i].from, now[i].to)
			}
			nth := "another action"
			if n == 0 {
				nth = "the first action"
			}
			if same {
				j.r.ok("fixes, "+d.kind+": "+nth+" restores the code", 1)
			} else {
				j.r.miss(d.kind+": "+nth+" is "+generalize(a.Title), where, "%s: %s", p.Msg, a.Title)
			}
		}
	}
	for i, n := range found {
		if n == 0 {
			j.r.skip("fixes, "+all[i].kind+": the server sees no problem", 1)
		}
	}
}

// restores reports whether some edits of the broken text undo a damage, which is between
// from and to there.
func restores(broken, src string, edits []ide.Edit, d damage, from, to int) bool {
	lo, hi := min(from, edits[0].Span.Pos()), max(to, edits[len(edits)-1].Span.End())
	var b strings.Builder
	at := lo
	for _, e := range edits {
		b.WriteString(broken[at:e.Span.P] + e.New)
		at = e.Span.End()
	}
	b.WriteString(broken[at:hi])
	first, last := d.edits[0].Span.Pos(), d.edits[len(d.edits)-1].Span.End()
	if from-lo > first || hi-to > len(src)-last {
		return false
	}
	return b.String() == src[first-(from-lo):last+hi-to]
}
