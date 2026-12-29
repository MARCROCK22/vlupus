package main

import (
	"cmp"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"
	"time"
	"unicode"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// V does not tell what declares some names. It shows it when the declaration that vlupus says
// has another name: then V has to miss it in the places that use it, and there only.

// claim is a name that V tells nothing about, and what declares it for vlupus.
type claim struct {
	f    *listed
	a    *answer
	tree *syntax.File
	decl *declarer // for vlupus, nil if it knows none
	asm  int       // where the assembly or the query that it is in begins, or 0 if V has to look at it
	in   [3]int    // where its line, its statement and its declaration begin
	why  string    // how V shows that this is what declares it
	said string    // what V says when the name is another one that nothing declares
	to   spot      // the declaration that this is
	lost bool      // V says that nothing declares it
	none string    // why nothing declares it, by the list of all that is declared
}

// declarer is what declares a name for vlupus.
type declarer struct {
	name  string
	kind  sema.Kind
	in    string // the function that it is a variable of
	owner string // the type that it is a member of
	dir   string // the folder of a module
	path  string // the first of its places
	at    int
	edits []edit // to give it another name, here and for the other platforms
	uses  []edit // and in the places that use it
}

type edit struct {
	path string
	span
	to string
}

func (d *declarer) isType() bool {
	return d.kind.IsType() || d.kind == sema.TypeParamObj
}

// another returns a name that no code of V has, for the same kind of thing.
func another(name string) string {
	if unicode.IsUpper(rune(name[0])) {
		return "Zq" + name
	}
	return "zq_" + name
}

// declaring returns what declares a name for vlupus.
func (j *uses) declaring(path string, off int) *declarer {
	u := j.snap.Check(path).UseAt(off)
	if u == nil || u.Obj == nil || u.Obj.Magic || u.Obj.Unit == nil || u.Obj.Span == (syntax.Span{}) {
		return nil
	}
	o := u.Obj
	d := &declarer{name: sema.Plain(o.Name), kind: o.Kind, owner: owner(o), path: o.Unit.Path, at: o.Span.Pos()}
	switch o.Kind {
	case sema.ModuleObj:
		im, ok := o.Node.(*syntax.ImportDecl)
		if !ok {
			return nil
		}
		d.dir = o.Import
		if im.Alias == nil {
			end := im.Path[len(im.Path)-1].End()
			d.edits = []edit{{d.path, span{end, end}, " as " + another(d.name)}}
			return d
		}
	case sema.VarObj, sema.ParamObj, sema.TypeParamObj, sema.LabelObj:
		f := o.Unit.File
		if i := slices.IndexFunc(f.Decls, func(s syntax.Stmt) bool { return s.Pos() <= d.at && d.at < s.End() }); i >= 0 {
			if _, ok := f.Decls[i].(*syntax.FnDecl); ok {
				d.in = fmt.Sprint(d.path, ":", f.Decls[i].Pos())
			}
		}
	default:
		for _, r := range ide.References(context.Background(), j.snap, nil, d.path, d.at) {
			if r.Def {
				d.edits = append(d.edits, edit{r.File.Path, span{r.Span.Pos(), r.Span.End()}, another(d.name)})
			}
		}
	}
	if len(d.edits) == 0 {
		d.edits = []edit{{d.path, span{o.Span.Pos(), o.Span.End()}, another(d.name)}}
	}
	return d
}

// owner returns the type that something is a member of.
func owner(o *sema.Object) string {
	if o.Owner != nil {
		return owning(o.Owner.Name)
	}
	if f, ok := o.Node.(*syntax.FnDecl); ok && f.Receiver != nil {
		return owning(o.Unit.File.Src[f.Receiver.Type.Pos():f.Receiver.Type.End()])
	} else if ok && f.Static != nil {
		return f.Static.Name
	}
	return ""
}

// lab is a copy of the code of V, whose files can have other texts.
type lab struct {
	j    *uses
	root string
}

// way is how V looks at a program.
type way struct {
	program
	conds []edit // the conditions of $if that hold here, or do not
	whole bool   // it tells the errors of all the files, not only those of the program itself
}

// complaint is an error of V, in the text without changes.
type complaint struct {
	path string
	span
	text string
}

// ask returns what V says of a program after some changes.
func (l *lab) ask(w *way, changes []edit) (map[complaint]bool, string, error) {
	by := map[string][]edit{}
	for _, e := range slices.Concat(w.conds, changes) {
		by[e.path] = append(by[e.path], e)
	}
	texts := map[string]string{}
	for path, list := range by {
		slices.SortFunc(list, func(a, b edit) int {
			return cmp.Or(cmp.Compare(a.from, b.from), cmp.Compare(a.span.to, b.span.to), strings.Compare(a.to, b.to))
		})
		list = slices.Compact(list)
		var b strings.Builder
		at, src := 0, l.j.source(path)
		list = slices.DeleteFunc(list, func(e edit) bool { was := at; at = max(at, e.span.to); return e.from < was })
		by[path], at = list, 0
		for _, e := range list {
			b.WriteString(src[at:e.from])
			b.WriteString(e.to)
			at = e.span.to
		}
		texts[path] = b.String() + src[at:]
	}
	for {
		var env []string
		if !w.whole {
			env = []string{"V_CHECK_SELECTED_FILES_ONLY=1"}
		}
		out, late, err := runV(l.j.c, l.root, w.program, texts, env, "-json-errors")
		if err != nil || late {
			return nil, "V does not end", err
		}
		if strings.Contains(out, "compile with `v -shared`") && !strings.Contains(w.flags, "-shared") {
			w.flags = strings.TrimSpace(w.flags + " -shared")
			continue
		}
		found, loose := map[complaint]bool{}, ""
		starts := map[string][]int{}
		for line := range strings.Lines(out) {
			var m struct {
				File, Severity, Message string
				Line, Col               int
				EndLine                 int `json:"end_line"`
				EndCol                  int `json:"end_col"`
			}
			if json.Unmarshal([]byte(line), &m) != nil || m.File == "" {
				loose += line
				continue
			}
			if m.Severity != "error" {
				continue
			}
			if !filepath.IsAbs(m.File) {
				m.File = filepath.Join(l.root, m.File)
			}
			rel, err := filepath.Rel(l.root, m.File)
			if err != nil {
				continue
			}
			path := filepath.Join(l.j.c.root, rel)
			if starts[path] == nil {
				text, ok := texts[path]
				if !ok {
					text = l.j.source(path)
				}
				starts[path] = []int{0}
				for i := range len(text) {
					if text[i] == '\n' {
						starts[path] = append(starts[path], i+1)
					}
				}
			}
			if s := starts[path]; m.Line > 0 && m.Line <= len(s) && m.EndLine <= len(s) {
				from := before(by[path], s[m.Line-1]+m.Col-1)
				found[complaint{path, span{from, max(from+1, before(by[path], s[max(m.EndLine, 1)-1]+m.EndCol-1))}, m.Message}] = true
			}
		}
		return found, loose, nil
	}
}

// before returns where a place of the changed text was.
func before(list []edit, off int) int {
	by := 0
	for _, e := range list {
		if e.from+by >= off {
			break
		}
		if more := len(e.to) - (e.span.to - e.from); off < e.from+by+len(e.to) {
			return e.from
		} else {
			by += more
		}
	}
	return off - by
}

// settle finds out about the names of a program. In each question there is only one name of
// each line, and then of each statement and of each function, since what V says of a name can
// hide the others.
func (l *lab) settle(w way, list []*claim) error {
	start := time.Now()
	base, _, err := l.ask(&w, nil)
	if err != nil || base == nil {
		return err
	}
	for _, d := range list {
		d.lost = d.lost || d.decl == nil && d.missed(slices.Collect(maps.Keys(base)), d.a.name)
	}
	// ask goes over the names that are left, until V says nothing of any in a question.
	ask := func(left func(d *claim) bool, change func(picked []*claim) ([]*claim, []edit), judge func(d *claim, found []complaint) bool) error {
		for where := range len(list[0].in) {
			most := len(list)
			for asked := map[*claim]bool{}; time.Since(start) < 100*time.Second; {
				used, picked := map[spot]bool{}, []*claim(nil)
				for _, d := range list {
					if at := (spot{d.f.path, d.in[where]}); len(picked) < most && !asked[d] && !used[at] && left(d) {
						used[at], picked = true, append(picked, d)
					}
				}
				picked, changes := change(picked)
				if len(picked) == 0 {
					break
				}
				found, _, err := l.ask(&w, changes)
				if err != nil {
					return err
				}
				in := map[string][]complaint{}
				for c := range found {
					if !base[c] {
						in[c.path] = append(in[c.path], c)
					}
				}
				some, before := false, len(asked)
				for _, d := range picked {
					if judge(d, in[d.f.path]) {
						some, asked[d] = true, true
					} else if d.here(in[d.f.path]) { // it may be what stops V
						asked[d] = true
					}
				}
				switch {
				case some:
					most = len(list)
					for _, d := range picked {
						asked[d] = true
					}
				case len(in) == 0: // V does not look at any of them
					return nil
				case len(asked) == before: // something in half of them stops V
					most = len(picked) / 2
				}
				if most == 0 {
					break
				}
			}
		}
		return nil
	}
	as := map[*claim]string{}
	err = ask(func(d *claim) bool { return d.why == "" && d.said == "" && d.asm == 0 }, func(picked []*claim) (_ []*claim, changes []edit) {
		for i, d := range picked {
			as[d] = fmt.Sprintf("%s_%d_", another(sema.Plain(d.a.name)), i)
			if d.member() { // for V to tell the type before it
				as[d] = strings.ToLower(as[d])
				changes = append(changes, edit{d.f.path, span{d.a.off, d.a.off}, as[d] + "."})
			} else {
				changes = append(changes, edit{d.f.path, span{d.a.off, d.a.off + len(d.a.name)}, as[d]})
			}
		}
		return picked, changes
	}, func(d *claim, found []complaint) bool {
		if d.said = complaintOf(found, as[d]); d.said == "" {
			return false
		}
		for c := range base { // V says only once what is the same in several places
			d.lost = d.lost || d.decl == nil && strings.HasPrefix(strings.ReplaceAll(c.text, d.a.name, "?"), d.said)
		}
		l.j.prove(d)
		return true
	})
	if err != nil {
		return err
	}
	files := map[string]bool{}
	for _, d := range list {
		files[d.f.path] = true
	}
	for kind := range 3 { // it says little of the rest without some types
		err := ask(func(d *claim) bool {
			return d.why == "" && d.decl != nil && (d.said != "" || d.asm > 0) && d.decl.needed() == kind
		}, func(picked []*claim) (out []*claim, changes []edit) {
			names, decls := map[string]*declarer{}, map[*declarer]bool{} // one with each name, or it is not known which is missed
			for _, d := range picked {
				x := d.decl
				if y := names[x.name]; y != nil && y != x && (y.in == "" || x.in == "") {
					continue
				}
				if y := names[x.in+" "+x.name]; y != nil && y != x { // but variables of two functions are told apart
					continue
				}
				names[x.name], names[x.in+" "+x.name], decls[x] = x, x, true
				out = append(out, d)
			}
			here := map[spot]bool{}
			for _, d := range out {
				here[spot{d.f.path, d.a.off}] = true
				if d.asm > 0 { // V does not look into it, but it does at the same name before it
					changes = append(changes, edit{d.f.path, span{d.asm, d.asm}, "_ = " + d.a.name + "\n"})
				}
			}
			for x := range decls { // what else uses it follows it, for V to miss nothing more
				for _, e := range slices.Concat(x.edits, x.uses) {
					if !here[spot{e.path, e.from}] && (kind == 1 || files[e.path] || e.path == x.path) {
						changes = append(changes, e)
					}
				}
			}
			return out, changes
		}, func(d *claim, found []complaint) bool {
			if d.missed(found, d.decl.name) {
				d.why = "missed when the declaration has another name"
			}
			return d.why != ""
		})
		if err != nil {
			return err
		}
	}
	return nil
}

// word reports whether it is a word of assembly or SQL, or a name that vlupus does not read
// there: only the list of V can tell.
func (d *claim) word() bool { return d.asm > 0 && d.decl == nil }

// needed is 0 for what is not a type, and 2 for the types that V itself needs.
func (d *declarer) needed() int {
	switch {
	case !d.isType():
		return 0
	case !strings.Contains(d.path, "/vlib/builtin/"):
		return 1
	}
	return 2
}

// member reports whether the name is that of a member of what precedes it.
func (d *claim) member() bool {
	return strings.HasPrefix(within(d.tree, d.a.off), "Ident in Selector") && d.f.src[d.a.off-1] == '.' &&
		!d.f.foreign(d.a.off) &&
		(d.decl == nil || d.decl.owner != "")
}

// missed reports whether V misses a name in the place of the claim.
func (d *claim) missed(found []complaint, name string) bool {
	word := regexp.MustCompile(`(^|\W)` + regexp.QuoteMeta(name) + `(\W|$)`)
	return d.here(slices.DeleteFunc(slices.Clone(found), func(c complaint) bool { return !word.MatchString(c.text) }))
}

// here reports whether V says something of the line of the claim.
func (d *claim) here(found []complaint) bool {
	at := cmp.Or(d.asm, d.a.off)
	return slices.ContainsFunc(found, func(c complaint) bool {
		return c.path == d.f.path && (c.from <= at && at < c.to || c.from < len(d.f.src) && !strings.Contains(d.f.src[min(at, c.from):max(at, c.from)], "\n"))
	})
}

// lacking is where V says the type that does not have a member.
var lacking = regexp.MustCompile("^`(.+)` has no (?:property|variant) |^type `(.+)` has no field |^unknown method or field: `(.+)\\.\\?`|^unknown enum field `[^`]+` for `(.+?)`|^unknown (\\w+) member | in struct literal of type `(.+?)`")

// complaintOf returns what V says of a name that is not in the code, the type if it can be.
func complaintOf(found []complaint, name string) string {
	best := ""
	for _, c := range found {
		if strings.Contains(c.text, name) {
			text := strings.ReplaceAll(c.text, name, "?")
			if a, b := lacking.MatchString(text), lacking.MatchString(best); best == "" || a && !b || a == b && text < best {
				best = text
			}
		}
	}
	return best
}

// of returns the type that has the name as a member, for V.
func (d *claim) of() string {
	for i, t := range lacking.FindStringSubmatch(d.said) {
		if i > 0 && t != "" {
			return t
		}
	}
	if strings.HasPrefix(d.said, "wrong field `?`, expecting `len`") {
		return "[]"
	}
	return ""
}

// prove looks at whether what V says is enough to know what declares the name.
func (j *uses) prove(d *claim) {
	switch {
	case d.decl == nil:
	case d.decl.owner != "" && owning(d.decl.owner) == owning(d.of()):
		d.why = "of the type that V says that has it"
	case d.f.foreign(d.a.off) && (d.decl.kind == sema.FnObj || d.decl.kind == sema.StructObj):
		d.why = "of C, which V looks for by its name"
	case d.said == "unknown function: ?" && d.decl.kind == sema.FnObj && inLibrary(j.c.rel(d.decl.path)):
		d.why = "a function that V looks for by its name, of builtin"
	}
}

// listed looks for what a name can stand for in the list of all that is declared.
func (d *claim) listed(n *namesOf) {
	r := newReport("")
	l := *n.lists
	l.r, n.lists = r, &l
	ours := n.ours(d.a.off)[0]
	n.silent(*d.a, ours, func(string) {})
	u := n.s.Check(n.path).UseAt(d.a.off)
	for what := range r.right {
		if ours.path == "" {
			d.none = what
		} else if d.decl == nil && u != nil && u.Obj != nil && u.Obj.Magic || d.decl != nil && ours == (spot{n.c.rel(d.decl.path), d.decl.at}) {
			d.why, d.to = "the only one that it can be, of all that V lists", ours
		}
	}
	if d.decl != nil && d.decl.kind == sema.ModuleObj && ours.path != "" && n.isModule(d.a.name, ours.path) {
		d.why = "the module that the file imports with that name"
	}
}

// owning names the type that declares the members of a type.
func owning(t string) string {
	for was := ""; was != t; {
		was = t
		t = strings.TrimLeft(t, "&?!")
		for _, w := range []string{"mut ", "shared ", "atomic ", "..."} {
			t = strings.TrimPrefix(t, w)
		}
	}
	switch {
	case strings.HasPrefix(t, "["):
		return "array"
	case strings.HasPrefix(t, "map["):
		return "map"
	case strings.HasPrefix(t, "chan "):
		return "chan"
	case strings.HasPrefix(t, "thread"):
		return "thread"
	case t == "byteptr":
		return "u8"
	case t == "charptr":
		return "char"
	}
	t, _, _ = strings.Cut(t, "[")
	return t[strings.LastIndexByte(t, '.')+1:]
}

// conds returns the conditions of $if to change for V to look at the code at the end of a
// path, unless they are about the types of generic code.
func conds(path string, nodes []syntax.Node) (out []edit) {
	for i, n := range nodes {
		f, ok := n.(*syntax.If)
		if !ok || !f.Comptime || i+2 >= len(nodes) {
			continue
		}
		for _, b := range f.Branches {
			here := nodes[i+1] == syntax.Node(b)
			if here && nodes[i+2] != syntax.Node(b.Body) {
				return nil // in a condition
			}
			if b.Cond != nil {
				generic := false
				syntax.Walk(b.Cond, func(n syntax.Node) bool {
					switch n.(type) {
					case *syntax.Selector, *syntax.Binary:
						if b, ok := n.(*syntax.Binary); !ok || b.Op != syntax.AndAnd && b.Op != syntax.OrOr {
							generic = true
						}
					}
					return !generic
				})
				if generic {
					return nil
				}
				out = append(out, edit{path, span{b.Cond.Pos(), b.Cond.End()}, fmt.Sprint(here)})
			}
			if here {
				break
			}
		}
	}
	return out
}

func (j *uses) source(path string) string {
	if f := j.files[path]; f != nil {
		return f.src
	}
	if f := j.snap.File(path); f != nil {
		return f.Text()
	}
	return "" // of the compiler
}

// followed looks for the places where V says that what declares the claims for vlupus is used.
func (j *uses) followed(list []*claim) error {
	of := map[spot]*declarer{}
	for _, d := range list {
		if d.decl == nil {
			continue
		}
		at := spot{j.c.rel(d.decl.path), d.decl.at}
		if of[at] == nil {
			of[at] = d.decl
		}
		d.decl = of[at]
		d.decl.uses = append(d.decl.uses, edit{d.f.path, span{d.a.off, d.a.off + len(d.a.name)}, another(d.decl.name)})
	}
	var mu sync.Mutex
	return eachAnswers(func(string) bool { return true }, func(path string, all []answer) {
		mu.Lock()
		defer mu.Unlock()
		for _, a := range all {
			if x := of[spot{a.def, a.at}]; x != nil && sema.Plain(a.name) == x.name {
				x.uses = append(x.uses, edit{filepath.Join(j.c.root, path), span{a.off, a.off + len(a.name)}, another(x.name)})
			}
		}
	})
}

// settleAll asks V about all the claims, several programs at a time.
func (j *uses) settleAll(list []*claim) error {
	if err := j.followed(list); err != nil {
		return err
	}
	of, err := programs()
	if err != nil {
		return err
	}
	type task struct {
		way
		list []*claim
	}
	round := func(what string, tasks []task) error {
		start := time.Now()
		tasks = slices.DeleteFunc(tasks, func(t task) bool { // V does not end in its minute
			return strings.Contains(t.flags, "ownership") || strings.Contains(t.flags, "-b wasm")
		})
		slices.SortStableFunc(tasks, func(a, b task) int { return cmp.Compare(len(b.list), len(a.list)) })
		work := make(chan task)
		errs := make([]error, runtime.GOMAXPROCS(0))
		var wg sync.WaitGroup
		for i := range errs {
			wg.Go(func() {
				l := &lab{j: j, root: fmt.Sprintf("%s-%d", j.c.root, i)}
				if _, err := os.Stat(l.root); err != nil {
					if out, err := exec.Command("cp", "-al", j.c.root, l.root).CombinedOutput(); err != nil {
						errs[i] = fmt.Errorf("%w: %s", err, out)
					}
				}
				for t := range work {
					if errs[i] == nil {
						errs[i] = l.settle(t.way, t.list)
					}
				}
			})
		}
		for _, t := range tasks {
			work <- t
		}
		close(work)
		wg.Wait()
		fmt.Printf("%s: %d programs in %v\n", what, len(tasks), time.Since(start))
		return errors.Join(errs...)
	}
	by := map[program]*task{}
	for _, d := range list {
		if d.why != "" || d.word() {
			continue
		}
		p := of[j.c.rel(d.f.path)]
		p.flags = strings.ReplaceAll(p.flags, "-ownership", "-d ownership")
		flags := slices.DeleteFunc(flagsAt(d.tree.PathTo(d.a.off)), func(f string) bool { return f == "-d ownership" })
		p.flags = with(p.flags, flags)
		if by[p] == nil {
			by[p] = &task{program: p}
		}
		by[p].list = append(by[p].list, d)
	}
	var tasks []task
	for _, t := range by {
		tasks = append(tasks, *t)
	}
	if err := round("as the program is", tasks); err != nil {
		return err
	}

	tasks = nil
	for _, d := range list {
		if d.why != "" || d.said != "" || d.word() {
			continue
		}
		cond := conds(d.f.path, d.tree.PathTo(d.a.off))
		if cond == nil {
			continue
		}
		p := of[j.c.rel(d.f.path)]
		p.flags = with(strings.ReplaceAll(p.flags, "-ownership", "-d ownership"), slices.DeleteFunc(flagsAt(d.tree.PathTo(d.a.off)), func(f string) bool { return !strings.HasPrefix(f, "-os ") }))
		i := slices.IndexFunc(tasks, func(t task) bool {
			return t.program == p && !slices.ContainsFunc(cond, func(e edit) bool {
				return slices.ContainsFunc(t.conds, func(x edit) bool {
					return x.path == e.path && x.span == e.span && x.to != e.to || x.path == e.path && x.span != e.span && x.from < e.span.to && e.from < x.span.to
				})
			})
		})
		if i < 0 {
			i = len(tasks)
			tasks = append(tasks, task{program: p})
		}
		tasks[i].list = append(tasks[i].list, d)
		for _, e := range cond {
			if !slices.Contains(tasks[i].conds, e) {
				tasks[i].conds = append(tasks[i].conds, e)
			}
		}
	}
	if err := round("with the branches of $if that it does not take", tasks); err != nil {
		return err
	}

	tests := map[*claim][]string{} // generic code is checked when a program uses it
	for _, d := range list {
		if d.why == "" && d.said == "" && !d.word() && !project.IsTest(filepath.Base(d.f.path)) && strings.HasPrefix(unseen(d.tree.PathTo(d.a.off)), "generic") {
			tests[d] = j.testing(d)
		}
	}
	for range 3 {
		tasks = nil
		left := map[*claim]bool{}
		for d, l := range tests {
			left[d] = d.why == "" && d.said == "" && len(l) > 0
		}
		for { // the fewest tests with all of them
			count, best := map[string]int{}, ""
			for d := range left {
				if left[d] {
					for _, p := range tests[d] {
						count[p]++
					}
				}
			}
			for p, n := range count {
				if m := count[best]; n > m || n == m && p < best {
					best = p
				}
			}
			if best == "" {
				break
			}
			t := task{program: of[j.c.rel(best)], whole: true}
			for _, d := range list {
				if left[d] && slices.Contains(tests[d], best) {
					t.list, left[d] = append(t.list, d), false
					tests[d] = slices.DeleteFunc(tests[d], func(p string) bool { return p == best })
				}
			}
			tasks = append(tasks, t)
		}
		if err := round("with a test that uses it", tasks); err != nil {
			return err
		}
	}
	return nil
}

// testing lists the tests that use the function around a claim, or else the generic ones that
// the file gives to others.
func (j *uses) testing(d *claim) []string {
	name := ""
	for _, n := range d.tree.PathTo(d.a.off) {
		if f, ok := n.(*syntax.FnDecl); ok {
			name = f.Name.Name
		}
	}
	key := d.f.path + "\x00" + name
	list, ok := j.tests[key]
	if !ok {
		list = j.testsOf(d.f.path, name)
		for _, s := range d.tree.Decls {
			if f, ok := s.(*syntax.FnDecl); ok && f.Pub && len(f.TypeParams) > 0 && f.Name.Name != name {
				list = append(list, j.testsOf(d.f.path, f.Name.Name)...)
			}
		}
		j.tests[key] = list[:min(len(list), 20)]
	}
	return slices.Clone(j.tests[key])
}

// testsOf lists the tests that use a name of a file, the nearest first.
func (j *uses) testsOf(path, name string) (list []string) {
	dir := filepath.Dir(path)
	for _, p := range j.snap.Naming(context.Background(), []string{j.c.root}, nil, name) {
		if project.IsTest(filepath.Base(p)) && (filepath.Dir(p) == dir || cache.Mentions(j.source(p), filepath.Base(dir))) {
			list = append(list, p)
		}
	}
	slices.SortStableFunc(list, func(a, b string) int {
		return cmp.Or(cmp.Compare(distance(a, dir), distance(b, dir)), cmp.Compare(strings.Count(j.source(b), name), strings.Count(j.source(a), name)))
	})
	return list
}

// distance is 0 for what is under a folder.
func distance(path, dir string) int {
	if strings.HasPrefix(path, dir+"/") {
		return 0
	}
	return 1
}

// claims returns the names of V about which it tells nothing, or something else than vlupus,
// and that can be asked for in this way.
func (j *uses) claims(all map[string][]answer) (out []*claim) {
	for path, list := range all {
		f := j.files[filepath.Join(j.c.root, path)]
		declared, tree := f.declared(), syntax.Parse(f.src)
		in := j.snap.Check(f.path)
		if in == nil {
			continue
		}
		for i := range list {
			a := &list[i]
			if a.def != "" {
				if u := in.UseAt(a.off); u == nil || u.Obj == nil || u.Obj.Magic || u.Obj.Unit == nil || u.Obj.Kind == sema.ModuleObj ||
					j.c.rel(u.Obj.Unit.Path) == a.def && u.Obj.Span.Pos() == a.at {
					continue
				}
			}
			around := within(tree, a.off)
			if a.def == "" && declared[a.off] != "" { // for its parser
				a.def, a.at = path, a.off
				continue
			}
			d := j.declaring(f.path, a.off)
			if a.def == "" && d != nil && d.kind == sema.ModuleObj && d.path == f.path && d.at == a.off {
				if j.imported(f, list, a.off) { // it stands for itself
					a.def, a.at = path, a.off
				}
				continue
			}
			if d == nil && (a.def != "" || f.plain(span{a.off, a.off + len(a.name)}, around) != "") ||
				strings.HasPrefix(around, "Ident in Param in FnType") || strings.HasPrefix(around, "Ident in ImportDecl") && (d == nil || d.kind == sema.ModuleObj) {
				continue
			}
			x := &claim{f: f, a: a, tree: tree, decl: d}
			if d != nil {
				x.to = spot{j.c.rel(d.path), d.at}
				if i+1 < len(list) && d.dir != "" && f.src[a.off+len(a.name):list[i+1].off] == "." && list[i+1].def != "" && filepath.Join(j.c.root, filepath.Dir(list[i+1].def)) == d.dir {
					x.why = "a module, where V finds what follows it"
				}
			}
			x.in[0] = strings.LastIndexByte(f.src[:a.off], '\n')
			for i, n := range tree.PathTo(a.off) {
				if _, ok := n.(*syntax.Asm); ok || d == nil && unread(around) {
					x.asm = n.Pos()
				}
				if _, ok := n.(syntax.Stmt); ok {
					x.in[1] = n.Pos()
				}
				if i == 1 {
					x.in[2] = n.Pos()
				}
			}
			out = append(out, x)
		}
	}
	return out
}

// imported reports whether V finds something that a file uses from an import in the module
// that vlupus says that it is.
func (j *uses) imported(f *listed, list []answer, off int) bool {
	o := j.snap.Check(f.path).UseAt(off).Obj
	im := o.Node.(*syntax.ImportDecl)
	return slices.ContainsFunc(list, func(a answer) bool {
		if a.def == "" || filepath.Join(j.c.root, filepath.Dir(a.def)) != o.Import {
			return false
		}
		if strings.HasSuffix(f.src[:a.off], o.Name+".") {
			return true
		}
		return slices.ContainsFunc(im.Syms, func(id *syntax.Ident) bool { return id.Pos() == a.off })
	})
}
