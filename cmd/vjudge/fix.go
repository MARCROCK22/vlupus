package main

import (
	"context"
	"crypto/sha256"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"runtime/debug"
	"slices"
	"sort"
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
	where syntax.Span    // from the beginning of what it is done to
	in    syntax.Span    // the declaration that it is in
	fn    *syntax.FnDecl // the function whose body it is in, if it is
	names []string       // what may have to change with it, wherever it is named
	far   bool           // it can cause problems in other lines of the function
}

var nearKinds = regexp.MustCompile(`^(remove a [!?]|another sign|remove an or|add an? |remove the mut of an argument|declare)`)

// near reports whether the problems that it causes are in the same lines, so that there can
// be others in the same function at the same time.
func (d *damage) near() bool { return d.fn != nil && !d.far && nearKinds.MatchString(d.kind) }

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
	var names []string
	var node syntax.Node
	add := func(kind string, edits ...ide.Edit) {
		d := damage{kind: kind, edits: edits, in: decl, names: names}
		d.where = syntax.Span{P: edits[0].Span.P, E: edits[len(edits)-1].Span.E}
		if node != nil {
			d.where.P = min(d.where.P, int32(node.Pos()))
		}
		if fn != nil && inBody(fn, edits) {
			d.fn, d.names = fn, nil // unless an action changes more
		}
		out = append(out, d)
	}
	for _, im := range f.Imports {
		decl = im.Span
		from, to := lineOf(src, im.Pos(), im.End())
		add("remove an import", cut(from, to))
	}
	if len(f.Imports) > 0 && unusedImport != "" {
		_, to := roomForImports(f)
		add("import what is not used", put(to, to, "import "+unusedImport+"\n"))
	}
	// What gives an option can be kept in a variable without a word.
	addTo := func(x syntax.Expr, kind string, edits ...ide.Edit) {
		add(kind, edits...)
		_, result := in.World.Under(in.Pkg, in.TypeOf(x)).(*sema.Result)
		out[len(out)-1].far = !result
	}
	handled := map[syntax.Node]bool{} // calls whose failure is dealt with, or that cannot fail there
	misspelled := map[string]bool{}
	visit := func(n syntax.Node) bool {
		node = n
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
				addTo(n.X, "remove a "+src[end-1:end], cut(n.X.End(), end))
				add("another sign for "+src[end-1:end], put(end-1, end, map[string]string{"!": "?", "?": "!"}[src[end-1:end]]))
			}
		case *syntax.OrExpr:
			handled[n.X] = true
			addTo(n.X, "remove an or", cut(n.X.End(), n.End()))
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
					out[len(out)-1].fn, out[len(out)-1].names = nil, nil // whether it is used somewhere else matters
				}
			}
		}
		return true
	}
	for _, d := range f.Decls {
		decl = syntax.Span{P: int32(d.Pos()), E: int32(d.End())}
		names, node = nil, nil
		switch d := d.(type) {
		case *syntax.FnDecl:
			names = []string{sema.Plain(d.Name.Name)}
		case *syntax.StructDecl:
			for _, f := range d.Fields {
				if f.Name != nil {
					names = append(names, sema.Plain(f.Name.Name))
				}
			}
		}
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

// firstDecl returns where the first declaration of a file begins, after its imports.
func firstDecl(f *syntax.File) int {
	for _, d := range f.Decls {
		switch d.(type) {
		case *syntax.ModuleDecl, *syntax.ImportDecl:
		default:
			return d.Pos()
		}
	}
	return len(f.Src)
}

// roomForImports returns where there can be more imports: after the first and the last that
// are not in a $if, which could be for something else.
func roomForImports(f *syntax.File) (first, last int) {
	first, last = -1, -1
	for _, d := range f.Decls {
		if _, ok := d.(*syntax.ImportDecl); ok {
			if _, last = lineOf(f.Src, d.Pos(), d.End()); first < 0 {
				first = last
			}
		}
	}
	if first < 0 {
		first, _ = lineOf(f.Src, firstDecl(f), firstDecl(f))
		last = first
	}
	return first, last
}

// near reports whether two edits are in the same line.
func near(src string, a, b ide.Edit) bool {
	if a.Span.P > b.Span.P {
		a, b = b, a
	}
	return a.Span.E >= b.Span.P || !strings.Contains(src[a.Span.E:b.Span.P], "\n")
}

// renewed returns the names of the functions whose declaration some edits change, and not only
// the body.
func renewed(f *syntax.File, edits []ide.Edit) (names []string) {
	for _, d := range f.Decls {
		if fn, ok := d.(*syntax.FnDecl); ok && slices.ContainsFunc(edits, func(e ide.Edit) bool {
			return fn.P <= e.Span.P && e.Span.E <= fn.E && !inBody(fn, []ide.Edit{e})
		}) {
			names = append(names, sema.Plain(fn.Name.Name))
		}
	}
	return names
}

var (
	nameToCopy = regexp.MustCompile(`^[@\w]`)
	ofTests    = regexp.MustCompile(`^(testsuite_|(before|after)_(each|all)$)`)
)

// copyable reports whether V says the same about a copy of a function with another name. It
// does not look at a generic one that nobody calls, and knows some of the tests by theirs.
func copyable(src string, fn *syntax.FnDecl) bool {
	generic := len(fn.TypeParams) > 0
	if fn.Receiver != nil {
		syntax.Walk(fn.Receiver.Type, func(n syntax.Node) bool {
			_, args := n.(*syntax.Index)
			generic = generic || args
			return true
		})
	}
	exported := slices.ContainsFunc(fn.Attrs, func(a *syntax.Attr) bool { return strings.Contains(a.Text(src), "export") })
	return !generic && !exported && !fn.Comptime && fn.Lang == "" && nameToCopy.MatchString(fn.Name.Name) && !ofTests.MatchString(fn.Name.Name)
}

func fixes(c *corpus, r *report) error {
	c.files = share(c, c.all, func(p string) int { // a few folders have most of the code
		if i, err := os.Stat(p); err == nil {
			return int(i.Size())
		}
		return 0
	})
	debug.SetGCPercent(400) // there is memory to spare, and what a round takes is garbage soon
	s := cache.New(project.Detect(c.root, c.root))
	s.Index([]string{c.root}, func() bool { return true })
	j := &fixing{c: c, r: r, s: s}
	began := time.Now()
	c.each(j.file)
	for len(j.rounds)+len(j.trials) > 0 {
		for rounds := j.rounds; len(rounds) > 0; rounds = j.rounds {
			slices.SortFunc(rounds, func(a, b *round) int { return b.size - a.size }) // the longest first
			j.rounds = nil
			cache.Parallel(len(rounds), func(i int) { j.repair(rounds[i]) })
			fmt.Printf("%d rounds in %v\n", len(rounds), time.Since(began).Round(time.Second))
		}
		trials := j.trials
		j.trials = nil
		if err := try(c, r, s, trials); err != nil {
			return err
		}
	}
	return nil
}

// apart tells whether a problem comes from other damage than d, that was done to the file at the
// same time. If so, d is to be judged alone.
func (j *fixing) apart(path string, d damage, p sema.Diag) bool {
	broken, _ := revised(j.s.File(path).Text(), d.edits)
	if slices.ContainsFunc(ide.Diagnostics(j.s.WithEdits(map[string]string{path: broken}), path), func(o sema.Diag) bool {
		return o.Code == p.Code && o.Msg == p.Msg
	}) {
		return false
	}
	j.later(&round{path: path, all: []damage{d}})
	return true
}

type fixing struct {
	c *corpus
	r *report
	s *cache.Snapshot

	undamaged sync.Map // what the server says of each text, by its hash
	foreign   sync.Map // what each folder declares of C

	mu     sync.Mutex
	rounds []*round    // to do
	trials []*proposal // for V to judge
}

// round is some damage that is done to a file at the same time.
type round struct {
	path string
	all  []damage
	near bool // there can be several in a function, with their problems in the same lines
	full bool // nothing is taken out of the file
	size int
}

// later adds a round.
func (j *fixing) later(x *round) {
	f := j.s.File(x.path)
	for _, d := range f.Unit().File.Decls {
		if fn, ok := d.(*syntax.FnDecl); !ok || x.needs(fn, f.Text()) {
			x.size += d.End() - d.Pos()
		}
	}
	j.mu.Lock()
	j.rounds = append(j.rounds, x)
	j.mu.Unlock()
}

// needs reports whether the problems could be in a function.
func (x *round) needs(fn *syntax.FnDecl, src string) bool {
	return x.full || fn.Body == nil || slices.ContainsFunc(x.all, func(d damage) bool {
		return d.in.P == fn.P || slices.ContainsFunc(d.names, func(name string) bool { return cache.Mentions(src[fn.Body.P:fn.Body.E], name) })
	})
}

// text returns that of the file with only the functions that are needed. The others do
// nothing, and all is where it was.
func (x *round) text(f *syntax.File) string {
	text := []byte(f.Src)
	for _, d := range f.Decls {
		if fn, ok := d.(*syntax.FnDecl); ok && !x.needs(fn, f.Src) && fn.Body.RBrace > 0 {
			for i := fn.Body.P + 1; i < fn.Body.RBrace; i++ {
				if text[i] != '\n' && text[i] != '\r' {
					text[i] = ' '
				}
			}
		}
	}
	return string(text)
}

// unused picks a module that a file does not name, and that declares nothing of C that the
// file uses: for the server it would be the one that has it.
func (j *fixing) unused(path, src string) string {
	all := j.s.Modules(strings.TrimSuffix(path[:strings.LastIndexByte(path, '/')], "/"))
	for i := range all {
		m := all[(i+len(src))%len(all)]
		if !cache.Mentions(src, m.Name()) && !strings.HasPrefix(path, m.Dir+"/") &&
			!slices.ContainsFunc(j.ofC(m.Dir), func(name string) bool { return cache.Mentions(src, name) }) {
			return m.Path
		}
	}
	return ""
}

var declaresC = regexp.MustCompile(`(?m)^\s*(?:pub\s+)?(?:fn|struct|union|type|const|enum|__global)\s+C\.(\w+)`)

// ofC lists what the files of a folder declare of C.
func (j *fixing) ofC(dir string) (names []string) {
	if known, ok := j.foreign.Load(dir); ok {
		return known.([]string)
	}
	files, _ := filepath.Glob(filepath.Join(dir, "*.v"))
	for _, f := range files {
		text, _ := os.ReadFile(f)
		for _, m := range declaresC.FindAllSubmatch(text, -1) {
			names = append(names, string(m[1]))
		}
	}
	slices.Sort(names)
	names = slices.Compact(names)
	j.foreign.Store(dir, names)
	return names
}

func (j *fixing) file(path string) {
	in := j.s.Check(path)
	if in == nil || len(in.Unit.File.Errors()) > 0 {
		j.r.skip("fixes: the file has syntax errors", 1)
		return
	}
	for _, d := range ide.Diagnostics(j.s, path) {
		if d.Severity == sema.Error {
			j.r.miss("a problem of the code as it is", place(j.c, path, j.s.File(path).Lines(), d.Span.Pos()), "%s", d.Msg)
		}
	}
	src := in.Unit.File.Src
	near, others := map[*syntax.FnDecl]*layers{}, map[*syntax.FnDecl]int{}
	var together, apart []*round
	put := func(list *[]*round, n int, d damage, near bool) {
		for len(*list) <= n {
			*list = append(*list, &round{path: path, near: near})
		}
		(*list)[n].all = append((*list)[n].all, d)
	}
	for _, d := range damages(in, j.unused(path, src)) {
		switch {
		case d.near():
			if near[d.fn] == nil {
				near[d.fn] = &layers{}
			}
			put(&together, near[d.fn].add(linesOf(src, d.where)), d, true)
		case d.fn != nil:
			put(&apart, others[d.fn], d, false)
			others[d.fn]++
		default:
			j.later(&round{path: path, all: []damage{d}, full: d.names == nil})
		}
	}
	for _, x := range append(together, apart...) {
		j.later(x)
	}
	j.organize(path, in.Unit.File)
}

var template = regexp.MustCompile(`\$(tmpl|html|v?w?eb\.html)\(`)

// organize lets the server put the imports of a file in order: as they are, without any
// and with some more. What comes out has to be in order, with the same comments.
func (j *fixing) organize(path string, f *syntax.File) {
	var none, more []ide.Edit
	for _, im := range f.Imports {
		from, to := lineOf(f.Src, im.Pos(), im.End())
		if n := len(none); n == 0 || none[n-1].Span.End() <= from {
			none = append(none, cut(from, to))
		}
	}
	if other := j.unused(path, f.Src); len(f.Imports) > 0 && other != "" {
		first, last := roomForImports(f)
		more = []ide.Edit{put(first, first, "import "+other+"\n")}
		if last > first {
			more = append(more, put(last, last, "import "+other+" as vj_other\n"))
		}
	}
	wrong := func(s *cache.Snapshot) bool {
		return slices.ContainsFunc(ide.Diagnostics(s, path), func(d sema.Diag) bool { return d.Severity == sema.Error })
	}
	broken := wrong(j.s)
	quiet := !wrong(j.s.WithEdits(map[string]string{path: f.Src + control})) // because it is for another platform
	for what, damage := range map[string][]ide.Edit{"as they are": nil, "without them": none, "with more": more} {
		if damage == nil && what != "as they are" {
			continue
		}
		what = "organize imports, " + what
		where := j.c.rel(path) + ":1:1"
		text, _ := revised(f.Src, damage)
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
		after, _ := revised(text, list)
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
		now := syntax.Parse(after)
		lacks := importsOf(f)
		var extra []string
		for _, text := range importsOf(now) {
			if i := slices.Index(lacks, text); i >= 0 {
				lacks = slices.Delete(lacks, i, i+1)
			} else {
				extra = append(extra, text)
			}
		}
		switch {
		case len(extra) > 0 && broken: // the server does not say then what is not used
			j.r.skip(what+": the file has a problem as it is", 1)
			continue
		case len(extra) > 0 && quiet:
			j.r.skip(what+": the server says nothing about the file", 1)
			continue
		case len(extra) > 0 && template.MatchString(f.Src):
			j.r.skip(what+": a template of the file could use them", 1)
			continue
		case len(extra) > 0 && what != "organize imports, without them":
			j.r.bad(what+": it leaves what is not used", where, "%s", strings.Join(extra, ", "))
			continue
		case len(lacks) > 0 && what != "organize imports, as they are":
			j.r.miss(what+": some are not there", where, "%s", strings.Join(lacks, ", "))
			continue
		case sameCode(now, f):
			j.r.ok(what+": they are the same", 1)
			continue
		}
		j.mu.Lock()
		j.trials = append(j.trials, &proposal{what: what, where: where, path: path, edits: map[string][]ide.Edit{path: left}})
		j.mu.Unlock()
	}
}

// importsOf returns the imports of a file in order.
func importsOf(f *syntax.File) (all []string) {
	for _, im := range f.Imports {
		all = append(all, strings.Join(strings.Fields(im.Text(f.Src)), " "))
	}
	slices.Sort(all)
	return all
}

// sameCode reports whether two files only differ in the order of their imports, and in blanks.
func sameCode(a, b *syntax.File) bool {
	return slices.Equal(importsOf(a), importsOf(b)) && withoutImports(a) == withoutImports(b)
}

// withoutImports returns the words of a file that are not in its imports.
func withoutImports(f *syntax.File) string {
	src := f.Src
	for _, im := range slices.Backward(f.Imports) {
		src = src[:im.Pos()] + src[im.End():]
	}
	return strings.Join(strings.Fields(src), " ")
}

var member = regexp.MustCompile(`^[@\w]*(\.[@\w]+)?`)

// before counts what the server says of a file with some text. Many rounds have the same one.
func (j *fixing) before(path, text string) map[string]int {
	said, _ := j.undamaged.LoadOrStore(sha256.Sum256([]byte(path+"\x00"+text)), sync.OnceValue(func() map[string]int {
		s := j.s
		if text != s.File(path).Text() {
			s = s.WithEdits(map[string]string{path: text})
		}
		known := map[string]int{}
		for _, d := range ide.Diagnostics(s, path) {
			known[d.Code+d.Msg]++
		}
		return known
	}))
	return said.(func() map[string]int)()
}

// repair does some damage to a file and applies each action that the server offers for the
// problems that come.
func (j *fixing) repair(x *round) {
	f := j.s.File(x.path)
	src := f.Text()
	slices.SortFunc(x.all, func(a, b damage) int { return a.edits[0].Span.Pos() - b.edits[0].Span.Pos() })
	var edits []ide.Edit
	own := map[ide.Edit]int{} // whose damage each one is, as compose writes them
	for i, d := range x.all {
		edits = append(edits, d.edits...)
		for _, e := range compose(src, d.edits, nil) {
			own[e] = i
		}
	}
	text := src
	if !x.full {
		text = x.text(f.Unit().File)
	}
	broken, moved := revised(text, edits)
	s := j.s.WithEdits(map[string]string{x.path: broken})
	known := maps.Clone(j.before(x.path, text))
	// Which damage causes a problem? One in the same lines, or in the same function.
	places := make([]rows, len(x.all))
	for i, d := range x.all {
		places[i] = rows{d.in.Pos(), d.in.End() + 1}
		if x.near {
			places[i] = linesOf(src, d.where)
		}
		places[i] = rows{moved(places[i].from), moved(places[i].to)}
	}
	cause := func(p sema.Diag) (i int, sure bool) {
		if len(x.all) == 1 && !x.near {
			return 0, true
		}
		at := p.Span.Pos()
		i = sort.Search(len(places), func(i int) bool { return places[i].from > at }) - 1
		switch {
		case i >= 0 && at < places[i].to:
			return i, true
		case i < 0 || !x.near || at > moved(x.all[i].in.End()):
			return -1, false
		}
		return i, false
	}
	found, again := make([]int, len(x.all)), make([]bool, len(x.all))
	full := make([]bool, len(x.all)) // it takes the whole file to tell
	errors := make([]int, len(x.all))
	trials := make([][]*proposal, len(x.all))
	seen := map[string]bool{}
	for _, p := range ide.Diagnostics(s, x.path) {
		if known[p.Code+p.Msg]--; known[p.Code+p.Msg] >= 0 {
			continue
		}
		i, sure := cause(p)
		if i < 0 {
			j.r.miss("a problem elsewhere", place(j.c, x.path, s.File(x.path).Lines(), p.Span.Pos()), "%s", p.Msg)
			continue
		}
		if !sure {
			again[i] = true // to see it without the others
			continue
		}
		unused := 0
		if p.Code == "unused-import" {
			if text != src { // what was taken out could use it
				again[i], full[i] = true, true
				continue
			}
			line, _ := s.File(x.path).Lines().Position(p.Span.Pos())
			unused = int(line) + 1
		}
		found[i]++
		if p.Severity == sema.Error {
			errors[i]++
		}
		d := &x.all[i]
		if key := fmt.Sprint(i, p.Code, p.Msg, member.FindString(broken[p.Span.Pos():])); seen[key] {
			j.r.skip("fixes, "+d.kind+": the same problem again", 1)
			continue
		} else {
			seen[key] = true
		}
		where := place(j.c, x.path, f.Lines(), d.edits[0].Span.Pos())
		actions := slices.DeleteFunc(ide.Fixes(context.Background(), s, []string{j.c.root}, x.path, p.Span), func(a ide.Action) bool {
			return !slices.Contains(a.Solves, p) // but some other problem that is there too
		})
		if len(actions) == 0 {
			j.r.miss(d.kind+": nothing for "+p.Code, where, "%s", p.Msg)
			continue
		}
		for n, a := range actions {
			t := &proposal{what: "fixes, " + d.kind + ": " + generalize(a.Title), where: where, note: p.Msg + ": " + a.Title, path: x.path, damage: d.edits, at: sort.Search(len(src), func(off int) bool { return moved(off) >= p.Span.Pos() }), edits: map[string][]ide.Edit{}, first: n == 0, partial: p.Severity != sema.Error, unused: unused}
			if len(x.all) > 1 {
				t.misplaced = func() bool { return j.apart(x.path, x.all[i], p) }
			}
			var here []ide.Edit
			var others []string // the functions that are not called as before
			for f, list := range a.Edits {
				if f.Path == x.path {
					here = list
				} else {
					t.edits[f.Path] = compose(f.Text(), nil, list)
					others = append(others, renewed(f.Unit().File, list)...)
				}
			}
			here = compose(src, edits, here)
			if slices.ContainsFunc(here, func(e ide.Edit) bool { // it changes a line with some other damage
				_, whole := own[e]
				return !whole && slices.ContainsFunc(edits, func(o ide.Edit) bool { return own[o] != i && near(src, o, e) })
			}) {
				again[i] = true
				break
			}
			here = slices.DeleteFunc(here, func(e ide.Edit) bool { // the rest of the damage stays as it was
				k, ok := own[e]
				return ok && k != i
			})
			if len(here) > 0 {
				t.edits[x.path] = here
			}
			if d.fn != nil && len(here) > 0 && len(t.edits) == 1 && inBody(d.fn, here) && copyable(src, d.fn) {
				t.fn = d.fn
			}
			// Who calls them may have to change too, and could have been taken out of the file or
			// have some other damage.
			for _, name := range append(others, renewed(f.Unit().File, here)...) {
				if (text != src || len(x.all) > 1) && !slices.Contains(d.names, name) {
					again[i] = true
					d.names = append(slices.Clone(d.names), name)
				}
			}
			if slices.ContainsFunc(trials[i], func(o *proposal) bool { return maps.EqualFunc(o.edits, t.edits, slices.Equal) }) {
				j.r.skip("fixes, "+d.kind+": the same change again", 1)
				continue
			}
			trials[i] = append(trials[i], t)
		}
	}
	for i, d := range x.all {
		if again[i] {
			j.later(&round{path: x.path, all: []damage{d}, full: full[i]})
			continue
		}
		if found[i] == 0 {
			j.r.skip("fixes, "+d.kind+": the server sees no problem", 1)
		}
		for _, t := range trials[i] {
			nth := map[bool]string{true: "the first action", false: "another action"}[t.first]
			if len(t.edits) == 0 {
				j.r.ok("fixes, "+d.kind+": "+nth+" restores the code", 1)
				continue
			}
			if here := t.edits[x.path]; len(here) > 0 && len(t.edits) == 1 && here[len(here)-1].Span.End() <= firstDecl(f.Unit().File) {
				if after, _ := revised(src, here); sameCode(syntax.Parse(after), f.Unit().File) {
					j.r.ok("fixes, "+d.kind+": "+nth+" restores the code with the imports in another order", 1)
					continue
				}
			}
			t.partial = errors[i] > 1 || t.partial && errors[i] > 0
			j.r.miss(d.kind+": "+nth+" is "+t.what, t.where, "%s", t.note)
			j.mu.Lock()
			j.trials = append(j.trials, t)
			j.mu.Unlock()
		}
	}
}
