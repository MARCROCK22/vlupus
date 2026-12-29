package ide

import (
	"cmp"
	"context"
	"maps"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Action is a change that solves problems of a file.
type Action struct {
	Title     string
	Solves    []sema.Diag
	Preferred bool // the one to make without asking
	Edits     map[*cache.File][]Edit
}

// changes are edits by the path of the file they are for.
type changes map[string][]Edit

func (c changes) add(path string, edits ...Edit) { c[path] = append(c[path], edits...) }

func (c changes) join(o changes) {
	for path, list := range o {
		c.add(path, list...)
	}
}

func (c changes) count() (n int) {
	for _, list := range c {
		n += len(list)
	}
	return n
}

func insert(at int, text string) Edit {
	return Edit{syntax.Span{P: int32(at), E: int32(at)}, text}
}

func replace(from, to int, text string) Edit {
	return Edit{syntax.Span{P: int32(from), E: int32(to)}, text}
}

// fixer looks for the changes that solve a problem. It tries each of them, and
// keeps those after which the problem is gone and no other has come.
type fixer struct {
	*view
	ctx    context.Context
	roots  []string
	target sema.Diag
	before map[string][]sema.Diag // the problems of the files as they are
	tries  int                    // how many more changes can be tried
	out    []Action
}

const (
	maxTries   = 40 // changes tried for a request
	maxRounds  = 8  // how far a change is followed through the callers
	maxChanges = 30 // edits in a change that nobody asked to be that large
)

// Fixes lists the changes that solve the problems of a file that touch span.
func Fixes(ctx context.Context, s *cache.Snapshot, roots []string, path string, span syntax.Span) []Action {
	far := func(d sema.Diag) bool { return d.Span.P > span.E || d.Span.E < span.P }
	list := slices.DeleteFunc(Diagnostics(s, path), far)
	if len(list) == 0 {
		return nil
	}
	s = s.Exact()
	x := newFixer(ctx, s, roots, path)
	if x == nil {
		return nil
	}
	for _, d := range list {
		if ctx.Err() != nil {
			break
		}
		x.target = d
		if fix := fixes[d.Code]; fix != nil {
			fix(x)
		}
	}
	return x.out
}

func newFixer(ctx context.Context, s *cache.Snapshot, roots []string, path string) *fixer {
	v := open(s, path)
	if v == nil {
		return nil
	}
	return &fixer{view: v, ctx: ctx, roots: roots, before: map[string][]sema.Diag{}, tries: maxTries}
}

var fixes = map[string]func(*fixer){
	"undefined":     (*fixer).undefined,
	"unused-import": (*fixer).unusedImport,
	"unhandled":     (*fixer).unhandled,
	"mismatch":      (*fixer).unhandled,
	"operand":       (*fixer).unhandled,
	"propagate":     (*fixer).propagate,
	"or":            (*fixer).uselessOr,
	"immutable":     (*fixer).immutable,
	"mut-argument":  (*fixer).immutable,
	"exhaustive":    (*fixer).exhaustive,
	"required":      (*fixer).required,
	"capture":       (*fixer).capture,
	"redefined":     (*fixer).redefined,
}

// trial tells how a change is judged.
type trial uint8

const (
	strict  trial = iota // nothing else may be wrong afterwards
	reveals              // it may uncover problems that could not be seen before
	follows              // what it breaks in the callers is changed as well
	typed                // it may uncover the problems of what had no type before
)

// offer adds a change if it turns out well, and reports whether it does. What more has
// comes with it.
func (x *fixer) offer(title string, preferred bool, how trial, edits changes, more ...*step) bool {
	for i := range x.out { // the same change may solve several problems
		if a := &x.out[i]; a.Title == title && len(a.Edits) == 1 && slices.Equal(a.Edits[x.file], edits[x.file.Path]) {
			a.Solves = append(a.Solves, x.target)
			return true
		}
	}
	own := edits.count()
	var touches []string
	for _, do := range more {
		edits.join(do.calls)
		touches = append(touches, do.touches...)
	}
	edits, ok := x.try(how, edits, touches)
	if !ok {
		return false
	}
	if n := edits.count() - own; n == 1 {
		title += " (and 1 more change)"
	} else if n > 1 {
		title += " (and " + strconv.Itoa(n) + " more changes)"
		preferred = false
	}
	a := Action{Title: title, Solves: []sema.Diag{x.target}, Preferred: preferred, Edits: map[*cache.File][]Edit{}}
	for path, list := range edits {
		a.Edits[x.s.File(path)] = list
	}
	x.out = append(x.out, a)
	return true
}

// try makes a change and looks at the problems of the files it has to do with. The
// change it returns has what follows from it too.
func (x *fixer) try(how trial, edits changes, others []string) (changes, bool) {
	files := append(slices.Collect(maps.Keys(edits)), others...)
	files = append(files, x.file.Path)
	for range maxRounds {
		if x.tries--; x.tries < 0 || x.ctx.Err() != nil {
			return nil, false
		}
		byFile := map[*cache.File][]Edit{}
		for path, list := range edits {
			f := x.s.File(path)
			if f == nil {
				return nil, false
			}
			byFile[f] = list
		}
		after, moved := retouch(x.s, byFile)
		for f, list := range byFile {
			edits[f.Path] = list // in order now
		}
		slices.Sort(files)
		files = slices.Compact(files)
		more := changes{}
		var touched []string
		for _, path := range files {
			now := Diagnostics(after, path)
			if path == x.file.Path && count(now, x.target) >= count(x.problems(path), x.target) {
				return nil, false
			}
			for _, d := range x.fresh(path, now, moved[path]) {
				switch {
				case d.Severity != sema.Error:
				case how == reveals && d.Code != "syntax":
				case how == typed && path == x.file.Path && x.untyped(open(after, path), d, moved[path]):
				case how == follows:
					next := x.consequence(after, path, d)
					if next == nil {
						return nil, false
					}
					more.join(next.edits)
					more.join(next.calls)
					touched = append(touched, next.touches...)
				default:
					return nil, false
				}
			}
		}
		if len(more) == 0 {
			return edits, true
		}
		for path, list := range more {
			for _, e := range list {
				p, ok := moved[path].back(e.Span.P)
				if !ok {
					return nil, false
				}
				e.Span = syntax.Span{P: p, E: p + e.Span.E - e.Span.P}
				if !slices.Contains(edits[path], e) {
					edits.add(path, e)
				}
			}
		}
		files = append(append(files, slices.Collect(maps.Keys(more))...), touched...)
		if edits.count() > maxChanges {
			return nil, false
		}
	}
	return nil, false
}

// untyped reports whether d, a problem that comes with a change, is in a statement with
// something whose type could not be known before. now is the file after the change.
func (x *fixer) untyped(now *view, d sema.Diag, moved shift) (found bool) {
	from, old := moved.back(d.Span.P)
	if to, _ := moved.back(d.Span.E); !old || from == to { // it is what the change writes that is wrong
		return false
	}
	isName := func(e syntax.Expr) bool { _, ok := e.(*syntax.Ident); return ok }
	for _, s := range slices.Backward(now.in.Unit.File.PathTo(d.Span.Pos())) {
		if _, ok := s.(syntax.Stmt); !ok {
			continue
		}
		syntax.Walk(s, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.Block:
				return false
			case *syntax.Postfix:
				if isName(n.X) { // which was meant to be an option or a result
					return false
				}
			case *syntax.OrExpr:
				return !isName(n.X)
			}
			if e, ok := n.(syntax.Expr); ok && now.in.TypeOf(e) != nil {
				from, _ := moved.back(int32(e.Pos()))
				to, _ := moved.back(int32(e.End()))
				if old, _ := x.exprAt(syntax.Span{P: from, E: to}); old != nil {
					t := x.in.TypeOf(old)
					_, result := t.(*sema.Result) // V has no variables with one
					found = found || t == nil || result && isName(old)
				}
			}
			return !found
		})
		break
	}
	return found
}

// problems returns those of a file as it is.
func (x *fixer) problems(path string) []sema.Diag {
	list, ok := x.before[path]
	if !ok {
		list = Diagnostics(x.s, path)
		x.before[path] = list
	}
	return list
}

func same(a, b sema.Diag) bool { return a.Code == b.Code && a.Msg == b.Msg && a.Severity == b.Severity }

func count(list []sema.Diag, d sema.Diag) (n int) {
	for _, o := range list {
		if same(o, d) {
			n++
		}
	}
	return n
}

// fresh returns the problems of a file that were not there before.
func (x *fixer) fresh(path string, now []sema.Diag, moved shift) (out []sema.Diag) {
	old := x.problems(path)
	kind := func(d sema.Diag) sema.Diag { return sema.Diag{Severity: d.Severity, Code: d.Code, Msg: d.Msg} }
	more := map[sema.Diag]int{} // than there were, wherever they are
	for _, d := range now {
		more[kind(d)]++
	}
	for _, d := range old {
		more[kind(d)]--
	}
	for _, d := range now {
		if more[kind(d)] > 0 && !slices.ContainsFunc(old, func(o sema.Diag) bool { return same(o, d) && moved.of(o.Span.P) == d.Span.P }) {
			out = append(out, d)
		}
	}
	return out
}

// step is a change that may bring others.
type step struct {
	edits   changes
	calls   changes  // to the calls of the function that it changes
	touches []string // the files where it can cause problems
	also    string   // what else it does, for its title
}

// asked returns the word that a "mut-argument" lacks.
func asked(d sema.Diag) string {
	if strings.Contains(d.Msg, "as `shared ") {
		return "shared "
	}
	return "mut "
}

func at(path string, edits ...Edit) *step { return &step{edits: changes{path: edits}} }

// consequence returns what solves a problem that another change caused.
func (x *fixer) consequence(s *cache.Snapshot, path string, d sema.Diag) *step {
	v := open(s, path)
	if v == nil {
		return nil
	}
	switch d.Code {
	case "immutable":
		return x.mutable(v, d)
	case "mut-argument":
		if e, _ := v.exprAt(d.Span); isPlace(e) {
			return at(path, insert(d.Span.Pos(), asked(d)))
		}
	case "propagate":
		if e, in := v.exprAt(syntax.Span{P: -1, E: d.Span.E}); e != nil {
			return x.fallible(v, in, v.file.Text()[d.Span.P:d.Span.E])
		}
	}
	return nil
}

// surroundings is where an expression is.
type surroundings struct {
	fn       syntax.Node // the *syntax.FnDecl or *syntax.FnLit, nil outside of functions
	ret      syntax.Expr
	lambda   bool // in a |x| f(x)
	deferred bool
}

// exprAt returns the expression that takes up span, the call if there are several. A
// span that starts at -1 only has an end.
func (v *view) exprAt(span syntax.Span) (syntax.Expr, surroundings) {
	at := span.Pos()
	if at < 0 {
		at = span.End() - 1
	}
	var best syntax.Expr
	var in, found surroundings
	for _, n := range v.in.Unit.File.PathTo(at) {
		if e, ok := n.(syntax.Expr); ok && e.End() == span.End() && (span.P < 0 || e.Pos() == span.Pos()) {
			_, isCall := n.(*syntax.Call)
			_, isPostfix := n.(*syntax.Postfix)
			if best == nil || isCall && span.P >= 0 || isPostfix && span.P < 0 {
				best, found = e, in
			}
		}
		in = in.within(n)
	}
	return best, found
}

// within returns the surroundings of what is in n.
func (in surroundings) within(n syntax.Node) surroundings {
	switch n := n.(type) {
	case *syntax.FnDecl:
		return surroundings{fn: n, ret: n.Ret}
	case *syntax.FnLit:
		return surroundings{fn: n, ret: n.Ret}
	case *syntax.Lambda:
		in.lambda = true
	case *syntax.Defer:
		in.deferred = true
	}
	return in
}

// sign returns the one that propagates what x returns, "" if it returns neither an
// option nor a result.
func (v *view) sign(x syntax.Expr) string {
	if _, query := x.(*syntax.Sql); query { // which has the type of its value by itself
		return "!"
	}
	switch v.in.World.Under(v.in.Pkg, v.in.TypeOf(x)).(type) {
	case *sema.Option:
		return "?"
	case *sema.Result:
		return "!"
	}
	return ""
}

// isError reports whether x is the lack of a value itself: an error or none.
func (v *view) isError(x syntax.Expr) bool {
	t := v.in.TypeOf(x)
	o := v.in.World.DeclOf(v.in.Pkg, t)
	return t == sema.None || o != nil && o.Name == "IError" && o.Pkg == v.in.World.Builtin
}

// Imports.

func (x *fixer) undefined() {
	path := x.in.Unit.File.PathTo(x.target.Span.Pos())
	if len(path) < 2 {
		return
	}
	id, ok := path[len(path)-1].(*syntax.Ident)
	if !ok || id.Span != x.target.Span {
		return
	}
	switch p := path[len(path)-2].(type) {
	case *syntax.Selector:
		if p.X == syntax.Expr(id) {
			found, clear := x.modules(sema.Plain(id.Name), p.Sel.Name)
			offer := func(m string, preferred bool, how trial) bool {
				return x.offer("Import `"+m+"`", preferred, how, changes{x.file.Path: {importEdit(x.in.Unit.File, m)}})
			}
			if len(found) > 1 && clear && offer(found[0], true, strict) { // the others could be wrong for the files around
				return
			}
			if len(found) > 1 { // the one that goes with the rest of the code
				n := len(x.out)
				good := slices.DeleteFunc(slices.Clone(found), func(m string) bool { return !offer(m, clear && m == found[0], strict) })
				if len(good) == 1 && len(x.out) == n+1 {
					x.out[n].Preferred = true
				}
				if len(good) > 0 {
					return
				}
			}
			for i, m := range found {
				offer(m, clear && i == 0, reveals)
			}
		}
	case *syntax.AssignStmt:
		x.declare(p)
	}
}

// modules lists those called name that have the public name member, or all if none
// has it. It is clear which one is meant if there is no other, or if the first is the
// only one that the files next to this one use.
func (x *fixer) modules(name, member string) (paths []string, clear bool) {
	type candidate struct {
		path string
		used bool
	}
	var all, with []candidate
	used := x.importsNearby(name)
	named := map[string]string{} // by directory: in the code of V, net is vlib.net too
	var dirs []string
	for _, m := range x.s.Modules(x.in.Pkg.Dir) {
		if m.Path != name && !strings.HasSuffix(m.Path, "."+name) {
			continue
		}
		if path, seen := named[m.Dir]; !seen {
			dirs = append(dirs, m.Dir)
		} else if len(path) < len(m.Path) {
			continue
		}
		named[m.Dir] = m.Path
	}
	if dir := x.in.World.Resolve(x.in.Unit, name); dir != "" && named[dir] == "" { // next to a test, and only for it
		if p := x.in.World.Package(dir); p != nil && p.Name == name {
			dirs = append(dirs, dir)
			named[dir] = name
		}
	}
	for _, dir := range dirs {
		c := candidate{named[dir], false}
		if path := used[dir]; path != "" {
			c = candidate{path, true}
		}
		p := x.in.World.Package(dir)
		own := p != nil && dir == x.in.Pkg.Dir && p.Name == x.in.Unit.Module // a test can be outside of it
		if p == nil || own || x.reaches(p, map[*sema.Package]bool{}) {
			continue
		}
		all = append(all, c)
		o := p.Lookup(sema.Plain(member))
		if o == nil {
			o = p.Function(sema.Plain(member))
		}
		if member == "" || o != nil && o.Pub {
			with = append(with, c)
		}
	}
	if len(with) == 0 {
		with = all
	}
	slices.SortStableFunc(with, func(a, b candidate) int {
		if a.used != b.used {
			if a.used {
				return -1
			}
			return 1
		}
		return cmp.Compare(strings.Count(a.path, "."), strings.Count(b.path, "."))
	})
	for _, c := range with[:min(len(with), 5)] {
		paths = append(paths, c.path)
	}
	return paths, len(with) == 1 || len(with) > 1 && with[0].used && !with[1].used
}

// importsNearby returns how the other files of the folder write the import of the
// modules called name, by the directory of each. There can be several ways.
func (x *fixer) importsNearby(name string) map[string]string {
	out := map[string]string{}
	dir := filepath.Dir(x.file.Path)
	for _, n := range x.s.List(dir) {
		path := filepath.Join(dir, n)
		if path == x.file.Path || !cache.IsSource(path) {
			continue
		}
		f := x.s.File(path)
		if f == nil || !mentions(f.Text(), name) {
			continue
		}
		u := f.Unit()
		for _, im := range u.Imports {
			if im.Path[strings.LastIndexByte(im.Path, '.')+1:] != name {
				continue
			}
			if to := x.in.World.Resolve(u, im.Path); to != "" && out[to] == "" {
				out[to] = im.Path
			}
		}
	}
	return out
}

// reaches reports whether p imports the package of the file, which then cannot
// import p. Only what is in the project can do that.
func (x *fixer) reaches(p *sema.Package, done map[*sema.Package]bool) bool {
	if p == nil || done[p] || !inside(x.roots, p.Dir) {
		return false
	}
	done[p] = true
	for _, u := range p.Units {
		for _, im := range u.Imports {
			dir := x.in.World.Resolve(u, im.Path)
			if dir == x.in.Pkg.Key || x.reaches(x.in.World.Package(dir), done) {
				return true
			}
		}
	}
	return false
}

// importEdit adds imports below the others.
func importEdit(f *syntax.File, paths ...string) Edit {
	text := "import " + strings.Join(paths, "\nimport ") + "\n"
	at := 0
	if last := lastImport(f); last != nil {
		at = lineAfter(f.Src, last.End())
	} else if f.Module != nil {
		at = lineAfter(f.Src, f.Module.End())
		text = "\n" + text
	} else {
		at = heading(f)
		text += "\n"
	}
	if at == len(f.Src) && at > 0 && f.Src[at-1] != '\n' {
		text = "\n" + text
	}
	return insert(at, text)
}

// lastImport returns the last one that is not only for a branch of a $if.
func lastImport(f *syntax.File) *syntax.ImportDecl {
	for _, im := range slices.Backward(f.Imports) {
		if _, ok := slices.BinarySearchFunc(f.Decls, im.Pos(), func(d syntax.Stmt, off int) int { return d.Pos() - off }); ok {
			return im
		}
	}
	return nil
}

// heading returns where the comments about the whole file end: a line such as
// #!/usr/bin/env v, and those that an empty line follows.
func heading(f *syntax.File) int {
	at := 0
	if strings.HasPrefix(f.Src, "#!") {
		at = lineAfter(f.Src, 0)
	}
	line := at
	for _, c := range f.Comments() {
		if int(c.Pos) < line {
			continue
		}
		if strings.TrimSpace(f.Src[line:c.Pos]) != "" {
			break
		}
		line = lineAfter(f.Src, int(c.End))
		if next := lineAfter(f.Src, line); next > line && strings.TrimSpace(f.Src[line:next]) == "" {
			at = next
		}
	}
	return at
}

func lineAfter(src string, off int) int {
	if i := strings.IndexByte(src[off:], '\n'); i >= 0 {
		return off + i + 1
	}
	return len(src)
}

func (x *fixer) unusedImport() {
	for _, im := range x.in.Unit.File.Imports {
		if im.Contains(x.target.Span.Pos()) {
			x.offer("Remove the import of `"+importPath(im)+"`", true, strict, changes{x.file.Path: x.without([]*syntax.ImportDecl{im}, true)})
		}
	}
}

// without removes imports with their lines. If an empty line stays at each side,
// tidy removes one of them too.
func (x *fixer) without(list []*syntax.ImportDecl, tidy bool) (out []Edit) {
	src := x.file.Text()
	for _, im := range list {
		from, to := im.Pos(), im.End()
		start, end := strings.LastIndexByte(src[:from], '\n')+1, lineAfter(src, to)
		if rest := strings.TrimSpace(src[to:end]); strings.TrimSpace(src[start:from]) == "" && (rest == "" || strings.HasPrefix(rest, "//")) {
			from, to = start, end
		}
		if n := len(out); n > 0 && out[n-1].Span.End() == from {
			out[n-1].Span.E = int32(to)
			continue
		}
		out = append(out, replace(from, to, ""))
	}
	blank := func(line string) bool { return strings.TrimSpace(line) == "" }
	for i := range out {
		if sp := &out[i].Span; tidy && sp.End() < len(src) && (sp.P == 0 || src[sp.P-1] == '\n') {
			above := strings.LastIndexByte(src[:max(sp.P-1, 0)], '\n') + 1
			if next := lineAfter(src, sp.End()); blank(src[above:sp.P]) && blank(src[sp.E:next]) {
				sp.E = int32(next)
			}
		}
	}
	return out
}

// OrganizeImports returns the change that removes the imports a file does not use
// and adds those it lacks, as long as there is only one module it can mean. It is
// nil if there is nothing to change.
func OrganizeImports(ctx context.Context, s *cache.Snapshot, roots []string, path string) *Action {
	s = s.Exact()
	x := newFixer(ctx, s, roots, path)
	if x == nil || len(x.in.Unit.File.Errors()) > 0 {
		return nil
	}
	known := map[string]string{}
	missing, solved := x.missing(known)
	var unused []*syntax.ImportDecl
	for _, d := range x.problems(path) {
		for _, im := range x.in.Unit.File.Imports {
			if d.Code == "unused-import" && im.Contains(d.Span.Pos()) {
				unused, solved = append(unused, im), append(solved, d)
			}
		}
	}
	if len(solved) == 0 {
		return nil
	}
	slices.SortFunc(unused, func(a, b *syntax.ImportDecl) int { return a.Pos() - b.Pos() })
	edits := x.without(unused, len(missing) == 0)
	// What an import brings lets the server see what else is not there.
	for more := missing; len(more) > 0; {
		slices.Sort(missing)
		all := append(slices.Clone(edits), importEdit(x.in.Unit.File, missing...))
		after, _ := retouch(s, map[*cache.File][]Edit{x.file: all})
		next := newFixer(ctx, after, roots, path)
		if more = nil; next != nil && ctx.Err() == nil {
			more, _ = next.missing(known)
		}
		if missing = append(missing, more...); len(more) == 0 {
			edits = all
		}
	}
	x.target = solved[0]
	if !x.offer("Organize imports", false, reveals, changes{path: edits}) {
		return nil
	}
	x.out[0].Solves = solved
	return &x.out[0]
}

// missing lists the modules that a file names and does not import, as long as it is clear
// which ones they are, and the problems that come from it. known has the names looked for.
func (x *fixer) missing(known map[string]string) (paths []string, solved []sema.Diag) {
	for _, d := range x.problems(x.file.Path) {
		nodes := x.in.Unit.File.PathTo(d.Span.Pos())
		if d.Code != "undefined" || len(nodes) < 2 {
			continue
		}
		sel, _ := nodes[len(nodes)-2].(*syntax.Selector)
		id, _ := nodes[len(nodes)-1].(*syntax.Ident)
		if sel == nil || id == nil || sel.X != syntax.Expr(id) || id.Span != d.Span {
			continue
		}
		if _, tried := known[id.Name]; !tried {
			known[id.Name] = ""
			if found, clear := x.modules(sema.Plain(id.Name), sel.Sel.Name); clear {
				known[id.Name] = found[0]
				paths = append(paths, found[0])
			}
		}
		if known[id.Name] != "" {
			solved = append(solved, d)
		}
	}
	return paths, solved
}

// Errors and options.

func (x *fixer) unhandled() {
	e, in := x.exprAt(x.target.Span)
	if e == nil {
		return
	}
	sign := x.sign(e)
	if b, ok := e.(*syntax.Binary); ok && sign == "" { // one side of it may lack a value
		if e, sign = b.Y, x.sign(b.Y); sign == "" {
			e, sign = b.X, x.sign(b.X)
		}
	}
	if sign == "" {
		return
	}
	if from, around := x.given(e); from == nil || !x.handle(from, around, sign) && sign == "?" {
		x.handle(e, in, sign)
	}
}

// given returns the option that a variable is declared with, if none of its uses expects
// it to be one: it was meant to have the value.
func (x *fixer) given(e syntax.Expr) (from syntax.Expr, in surroundings) {
	id, ok := e.(*syntax.Ident)
	if !ok {
		return nil, in
	}
	u := x.in.UseAt(id.Pos())
	if u == nil || u.Obj == nil || u.Obj.Kind != sema.VarObj {
		return nil, in
	}
	for _, n := range x.in.Unit.File.PathTo(u.Obj.Span.Pos()) {
		if s, ok := n.(*syntax.DefineStmt); ok && len(s.Vars) == 1 && len(s.Rhs) == 1 && s.Vars[0].Name.Span == u.Obj.Span {
			from = s.Rhs[0]
			break
		}
		in = in.within(n)
	}
	if from == nil || x.sign(from) == "" {
		return nil, in
	}
	if call, ok := from.(*syntax.Call); ok {
		if _, cast := call.Fn.(*syntax.PrefixType); cast { // ?int(1) has to be an option
			return nil, in
		}
	}
	for _, r := range References(x.ctx, x.s, x.roots, x.file.Path, id.Pos()) {
		path := x.in.Unit.File.PathTo(r.Span.Pos())
		if n := len(path); !r.Def && n > 1 && x.expectsOption(path[n-2], path[n-1]) {
			return nil, in
		}
	}
	if before, around := x.given(from); before != nil { // it is another variable
		return before, around
	}
	return from, in
}

// expectsOption reports whether a variable is used in n as something that may have no value.
func (x *fixer) expectsOption(n, variable syntax.Node) bool {
	switch n := n.(type) {
	case *syntax.Postfix, *syntax.OrExpr, *syntax.Guard:
		return true
	case *syntax.Unary:
		return n.Op == syntax.Amp
	case *syntax.AssignStmt:
		i := slices.IndexFunc(n.Lhs, func(l syntax.Expr) bool { return syntax.Node(l) == variable })
		if i < 0 || len(n.Lhs) != len(n.Rhs) {
			return i >= 0
		}
		t := x.in.TypeOf(n.Rhs[i])
		return t == nil || t == sema.None || x.sign(n.Rhs[i]) != ""
	case *syntax.Binary:
		return x.in.TypeOf(n.X) == sema.None || x.in.TypeOf(n.Y) == sema.None
	}
	return false
}

// handle offers what can be done with an option or a result, and reports whether there is
// something.
func (x *fixer) handle(e syntax.Expr, in surroundings, sign string) (found bool) {
	var ends []int // V wants it in each branch
	for _, v := range values(e) {
		if x.sign(v) == sign {
			ends = append(ends, v.End())
		} else if x.isError(v) { // which cannot be next to a value
			ends = nil
			break
		}
	}
	one := func(text string) changes {
		var edits []Edit
		for _, end := range ends {
			edits = append(edits, insert(end, text))
		}
		return changes{x.file.Path: edits}
	}
	if !in.deferred {
		if found = x.offer("Propagate it with `"+sign+"`", true, typed, one(sign)); !found {
			with := one(sign)
			if sign == "?" && x.returned(e) { // which passes the option on by itself
				with = nil
			}
			found = x.offerFallible(in, sign, with)
		}
	}
	if x.target.Severity == sema.Warning && !x.givesValue(e) && x.offer("Ignore it with `or {}`", false, typed, one(" or {}")) {
		found = true
	}
	for _, block := range blocks(in, sign) {
		if x.offer("Handle it with `"+block+"`", false, typed, one(" "+block)) {
			found = true
		}
	}
	return found
}

// values returns what x can be: the last expression of each branch of an `if` or a `match`.
func values(x syntax.Expr) (out []syntax.Expr) {
	var blocks []*syntax.Block
	switch x := x.(type) {
	case *syntax.If:
		for _, b := range x.Branches {
			blocks = append(blocks, b.Body)
		}
	case *syntax.Match:
		for _, b := range x.Branches {
			blocks = append(blocks, b.Body)
		}
	default:
		return []syntax.Expr{x}
	}
	for _, b := range blocks {
		if n := len(b.Stmts); n > 0 {
			if s, ok := b.Stmts[n-1].(*syntax.ExprStmt); ok {
				out = append(out, values(s.X)...)
			}
		}
	}
	return out
}

// givesValue reports whether e ends the block of an `or`, whose value V takes from it.
func (x *fixer) givesValue(e syntax.Expr) bool {
	path := x.in.Unit.File.PathTo(e.Pos())
	last := true // that e does, in the innermost block, and this one in that around
	for i, n := range slices.Backward(path[:max(0, slices.Index(path, syntax.Node(e)))]) {
		switch n := n.(type) {
		case *syntax.Block:
			last = last && syntax.Node(n.Stmts[len(n.Stmts)-1]) == path[i+1]
		case *syntax.OrExpr:
			void := false
			switch t := x.in.World.Under(x.in.Pkg, x.in.TypeOf(n.X)).(type) {
			case *sema.Option:
				void = t.Elem == sema.Void
			case *sema.Result:
				void = t.Elem == sema.Void
			}
			return last && !void
		case *syntax.FnDecl, *syntax.FnLit, *syntax.For, *syntax.ForIn:
			return false
		}
	}
	return false
}

// returned reports whether e is all that a statement returns.
func (x *fixer) returned(e syntax.Expr) bool {
	return slices.ContainsFunc(x.in.Unit.File.PathTo(e.Pos()), func(n syntax.Node) bool {
		r, ok := n.(*syntax.Return)
		return ok && len(r.Results) == 1 && r.Results[0] == e
	})
}

// blocks lists the ways to handle the lack of a value.
func blocks(in surroundings, sign string) []string {
	out := []string{"or { panic(err) }"}
	if sign == "?" {
		out[0] = "or { panic('no value') }"
	}
	if in.fn == nil || in.deferred || in.lambda {
		return out
	}
	ret, _ := in.ret.(*syntax.PrefixType)
	switch {
	case in.ret == nil:
		out = append(out, "or { return }")
	case ret != nil && ret.Op == syntax.Not && sign == "?":
		out = append(out, "or { return error('no value') }")
	case ret != nil && ret.Op == syntax.Question && sign == "!":
		out = append(out, "or { return none }")
	}
	return out
}

func (x *fixer) propagate() {
	src := x.file.Text()
	at := x.target.Span.End() - 1
	e, in := x.exprAt(syntax.Span{P: -1, E: x.target.Span.E})
	p, ok := e.(*syntax.Postfix)
	if !ok || p.End() != at+1 {
		return
	}
	sign := x.sign(p.X)
	if call, ok := p.X.(*syntax.Call); ok {
		if _, cast := call.Fn.(*syntax.PrefixType); cast { // ?int(x) was not going to fail
			sign = ""
		}
	}
	one := func(text string) changes { return changes{x.file.Path: {replace(at, at+1, text)}} }
	old := src[at : at+1]
	switch {
	case sign == "":
		x.offer("Remove the `"+old+"`", true, strict, one(""))
	case sign != old:
		if !x.offer("Propagate it with `"+sign+"`", true, strict, one(sign)) {
			x.offerFallible(in, sign, one(sign))
		}
	default:
		// What a function returns can be an option as it is.
		if sign == "?" && x.returned(p) && x.offer("Remove the `?`", true, strict, one("")) {
			return
		}
		x.offerFallible(in, sign, changes{})
	}
	if sign != "" {
		for _, block := range blocks(in, sign) {
			x.offer("Handle it with `"+block+"`", false, strict, one(" "+block))
		}
	}
}

// offerFallible proposes to let the function around return an error, or nothing.
func (x *fixer) offerFallible(in surroundings, sign string, with changes) bool {
	d, _ := in.fn.(*syntax.FnDecl)
	do := x.fallible(x.view, in, sign)
	if do == nil {
		return false
	}
	do.edits.join(with)
	ret := ""
	if d.Ret != nil {
		ret = x.file.Text()[d.Ret.Pos():d.Ret.End()]
	}
	return x.offer("Make `"+d.Name.Name+"` return `"+sign+ret+"`", false, follows, do.edits, do)
}

// fallible makes the function around return an error too, or an option, and those that
// call it pass that on.
func (x *fixer) fallible(v *view, in surroundings, sign string) *step {
	d, ok := in.fn.(*syntax.FnDecl)
	if !ok || in.lambda || in.deferred || d.Comptime {
		return nil
	}
	if t, ok := d.Ret.(*syntax.PrefixType); ok && (t.Op == syntax.Not || t.Op == syntax.Question) {
		return nil
	}
	calls, ok := x.callers(v, d, nil)
	if !ok {
		return nil
	}
	e := insert(d.Sig.End(), " "+sign)
	if d.Ret != nil {
		e = insert(d.Ret.Pos(), sign)
	}
	do := at(v.file.Path, e)
	do.calls = changes{}
	for path, list := range calls {
		for _, c := range list {
			n := len(c.path)
			switch c.path[n-1].(type) {
			case *syntax.Postfix, *syntax.OrExpr, *syntax.Guard: // it was thought to be so
				continue
			case *syntax.Spawn: // which gives something else if it is not a statement
				if _, ok := c.path[n-2].(*syntax.ExprStmt); !ok {
					return nil
				}
				continue
			}
			var around surroundings
			for _, n := range c.path {
				around = around.within(n)
			}
			if around.fn == nil || around.lambda || around.deferred {
				return nil
			}
			do.calls.add(path, insert(c.End(), sign))
		}
	}
	return do
}

// call is one of a function, with the nodes that it is in, from the outside.
type call struct {
	*syntax.Call
	path []syntax.Node
}

// callers lists the calls of a function, by file. It is false if something else than a
// call depends on its type: an interface, a variable that holds it, V itself or
// another declaration for some platform. What the calls give for the parameter mut,
// if there is one, has to be a variable or be part of one.
func (x *fixer) callers(v *view, d *syntax.FnDecl, mut *syntax.Param) (map[string][]call, bool) {
	if d.Body == nil || d.Lang != "" || d.Name == nil || d.Name.Name == "" || !isWord(d.Name.Name[0]) {
		return nil, false
	}
	u := v.in.UseAt(d.Name.Pos())
	if u == nil || u.Obj == nil || u.Obj.Unit == nil || mut == nil && (special(v.in.World, u.Obj, u.Obj.Name) || u.Obj.HasAttr("if") || u.Obj.HasAttr("noreturn")) {
		return nil, false
	}
	twins := withTwins(v.s, u.Obj)
	for _, twin := range twins[1:] {
		other, ok := twin.Node.(*syntax.FnDecl)
		if ok && mut != nil { // it may be `mut` there already
			i := slices.Index(d.Params, mut)
			ok = i < 0 && other.Receiver != nil && other.Receiver.Mut || i >= 0 && i < len(other.Params) && other.Params[i].Mut
		}
		if !ok || mut == nil {
			return nil, false
		}
	}
	if o := u.Obj; o.Kind == sema.MethodObj && slices.ContainsFunc(links(x.ctx, v.s, x.roots, related(v.s, x.roots, o), o.Name), func(l link) bool {
		return slices.ContainsFunc(twins, l.iface.Same) || slices.ContainsFunc(twins, l.impl.Same)
	}) {
		return nil, false
	}
	calls := map[string][]call{v.file.Path: nil}
	for _, r := range References(x.ctx, v.s, x.roots, v.file.Path, d.Name.Pos()) {
		if r.Def {
			continue
		}
		// Where nothing is reported, what follows from the change would not be seen either.
		if r.File.Path != v.file.Path && !inside(x.roots, r.File.Path) || v.s.Check(r.File.Path).SilentAt(r.Span.Pos()) {
			return nil, false
		}
		called := false
		path := r.File.Unit().File.PathTo(r.Span.Pos())
		for i, n := range path {
			c, ok := n.(*syntax.Call)
			if !ok {
				continue
			}
			fn := c.Fn
			if ix, ok := fn.(*syntax.Index); ok { // f[int](x)
				fn = ix.X
			}
			if fn.End() != r.Span.End() {
				continue
			}
			called = true
			if i := slices.Index(d.Params, mut); i >= 0 {
				called = i < len(c.Args) && c.Args[i].Name == nil && isPlace(c.Args[i].X) && !slices.ContainsFunc(c.Args[:i+1], func(a *syntax.Arg) bool { return a.Spread })
			} else if mut != nil {
				sel, ok := fn.(*syntax.Selector)
				called = ok && isPlace(sel.X)
			}
			calls[r.File.Path] = append(calls[r.File.Path], call{c, path[:i]})
		}
		if !called {
			return nil, false
		}
	}
	return calls, x.ctx.Err() == nil
}

func isPlace(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Paren:
		return isPlace(x.X)
	case *syntax.Selector:
		return isPlace(x.X)
	case *syntax.Index:
		return isPlace(x.X)
	case *syntax.Ident:
		return true
	}
	return false
}

func (x *fixer) uselessOr() {
	for _, n := range x.in.Unit.File.PathTo(x.target.Span.End()) {
		if or, ok := n.(*syntax.OrExpr); ok && or.X.End() == x.target.Span.Pos() {
			x.offer("Remove the `or` block", true, strict, changes{x.file.Path: {replace(or.X.End(), or.End(), "")}})
		}
	}
}

// Variables.

func (x *fixer) immutable() {
	d := x.target
	name := ""
	if u := x.in.UseAt(d.Span.Pos()); u != nil && u.Obj != nil {
		name = u.Obj.Name
	}
	do := x.consequence(x.s, x.file.Path, d)
	if do == nil {
		return
	}
	title := "Declare `" + name + "` with `mut`"
	if d.Code == "mut-argument" {
		title = "Pass it as `" + asked(d) + d.Span.Text(x.file.Text()) + "`"
	} else if u := x.in.UseAt(d.Span.Pos()); u != nil && u.Obj != nil && u.Obj.Kind == sema.FieldObj {
		title = "Make the field `" + name + "`" + do.also + " mutable"
	}
	x.offer(title, true, follows, do.edits, do)
}

// mutable makes what a problem of a view is about mutable: a variable, a parameter
// or a field.
func (x *fixer) mutable(v *view, d sema.Diag) *step {
	u := v.in.UseAt(d.Span.Pos())
	if u == nil || u.Obj == nil || u.Obj.Unit == nil {
		return nil
	}
	o := u.Obj
	switch o.Kind {
	case sema.FieldObj:
		return x.mutableField(v, o)
	case sema.VarObj, sema.ParamObj:
	default:
		return nil
	}
	one := func(off int) *step { return at(v.file.Path, insert(off, "mut ")) }
	file := v.in.Unit.File
	for _, n := range slices.Backward(file.PathTo(d.Span.Pos())) {
		// What a function captures is a variable of its own.
		if lit, ok := n.(*syntax.FnLit); ok && lit.Body != nil && lit.Body.Contains(d.Span.Pos()) && !lit.Contains(o.Span.Pos()) {
			for _, b := range lit.Captures {
				if sema.Plain(b.Name.Name) == o.Name && !b.Mut {
					return one(b.Pos())
				}
			}
		}
	}
	path := file.PathTo(o.Span.Pos())
	for i, n := range path {
		if i == 0 {
			continue
		}
		switch n := n.(type) {
		case *syntax.Binding:
			if n.Name.Span == o.Span && !n.Mut && n.Kind == 0 && canChange(path[i-1], n) {
				return one(n.Pos())
			}
		case *syntax.Param:
			fn, ok := path[i-1].(*syntax.FnDecl)
			if !ok || n.Name == nil || n.Name.Span != o.Span || n.Mut || !v.byReference(n, o.Type) {
				continue
			}
			calls, ok := x.callers(v, fn, n)
			if !ok {
				return nil
			}
			return &step{edits: changes{v.file.Path: {insert(n.Pos(), "mut ")}}, touches: slices.Collect(maps.Keys(calls))}
		}
	}
	return nil
}

var header = regexp.MustCompile(`^[ \t]*(pub[ \t]+mut|mut|pub|module|__global)[ \t]*:[ \t]*(//.*)?\r?\n?$`)

// mutableField declares a field in the section of its struct for those that can
// change. If a literal gives the values of the fields without their names, they have
// to stay in order, and those below become mutable too.
func (x *fixer) mutableField(v *view, o *sema.Object) *step {
	if o.Owner == nil || o.Unit.Path != x.file.Path && !inside(x.roots, o.Unit.Path) {
		return nil
	}
	d, ok := o.Owner.Node.(*syntax.StructDecl)
	if !ok || d.Name == nil {
		return nil
	}
	nth := slices.IndexFunc(d.Fields, func(f *syntax.Field) bool { return f.Name != nil && f.Name.Span == o.Span })
	src := o.Unit.File.Src
	brace := d.End() - 1
	line := strings.LastIndexByte(src[:brace], '\n') + 1
	if nth < 0 || src[brace] != '}' || strings.TrimSpace(src[line:brace]) != "" {
		return nil
	}
	if at := d.Fields[nth].Pos(); strings.TrimSpace(src[strings.LastIndexByte(src[:at], '\n')+1:at]) != "" {
		return nil // it says itself who can change it, as in `pub n int`
	}
	margin := src[line:brace]

	// The lines of each field, with the comments above, and the headers.
	type section struct {
		header      syntax.Span // empty for the first one
		word        string
		first, last int // the fields in it
	}
	sections := []section{{last: -1}}
	lines := make([]syntax.Span, len(d.Fields))
	from := lineAfter(src, d.Name.End())
	in := 0
	for i, f := range d.Fields {
		start := strings.LastIndexByte(src[:f.Pos()], '\n') + 1
		if start < from { // it shares its line with something
			return nil
		}
		above := start
		for from < start {
			next := lineAfter(src, from)
			text := src[from:next]
			if m := header.FindStringSubmatch(text); m != nil {
				word := strings.Join(strings.Fields(m[1]), " ")
				sections = append(sections, section{syntax.Span{P: int32(from), E: int32(next)}, word, i, i - 1})
				above = start
			} else if comment := strings.HasPrefix(strings.TrimSpace(text), "//"); !comment {
				above = start
			} else if above == start {
				above = from
			}
			from = next
		}
		from = lineAfter(src, f.End())
		if from > line {
			return nil
		}
		lines[i] = syntax.Span{P: int32(above), E: int32(from)}
		sections[len(sections)-1].last = i
		if i == nth {
			in = len(sections) - 1
		}
	}
	word := "mut"
	if d.Fields[nth].Pub {
		word = "pub mut"
	}
	head := margin + word + ":\n"
	sec, own := sections[in], lines[nth]
	path := o.Unit.Path
	switch {
	case sec.first == sec.last && sec.word != "":
		text := src[sec.header.P:sec.header.E]
		p := int(sec.header.P) + strings.Index(text, sec.word[:3])
		return at(path, replace(p, p+strings.IndexByte(src[p:], ':'), word))
	case nth == sec.last && in+1 < len(sections) && sections[in+1].word == word && !strings.Contains(sections[in+1].header.Text(src), "//"):
		next := sections[in+1].header
		return at(path, insert(own.Pos(), head), replace(next.Pos(), next.End(), ""))
	case nth == sec.last:
		return at(path, insert(own.Pos(), head))
	}
	for _, r := range References(x.ctx, v.s, x.roots, path, o.Owner.Span.Pos()) {
		for _, n := range r.File.Unit().File.PathTo(r.Span.Pos()) {
			if lit, ok := n.(*syntax.StructLit); ok && lit.Type != nil && lit.Type.Pos() <= r.Span.Pos() && r.Span.End() <= lit.Type.End() &&
				len(lit.Fields) > 0 && lit.Fields[0].Name == nil && !lit.Fields[0].Spread {
				do := at(path, insert(own.Pos(), head))
				do.also = " and those below"
				return do
			}
		}
	}
	text := own.Text(src)
	to := lines[len(lines)-1].End()
	if i := slices.IndexFunc(sections, func(s section) bool { return s.word == word && s.last >= s.first }); i >= 0 {
		to = lines[sections[i].last].End()
	} else {
		text = head + text
	}
	return at(path, replace(own.Pos(), own.End(), ""), insert(to, text))
}

// canChange reports whether V lets a variable declared in a statement be `mut`.
func canChange(in syntax.Node, b *syntax.Binding) bool {
	switch in := in.(type) {
	case *syntax.ForIn:
		_, isRange := in.X.(*syntax.Range)
		_, isList := in.X.(*syntax.ArrayLit)
		return !isRange && !isList && !in.Comptime && in.Vars[len(in.Vars)-1] == b
	case *syntax.DefineStmt, *syntax.Guard:
		return true
	}
	return false
}

// byReference reports whether V accepts a `mut` parameter of a type.
func (v *view) byReference(p *syntax.Param, t sema.Type) bool {
	if prefix, ok := p.Type.(*syntax.PrefixType); ok && prefix.Op != syntax.Amp {
		return false
	}
	switch v.in.World.Under(v.in.Pkg, t).(type) {
	case nil, *sema.Basic, *sema.Option, *sema.Result, *sema.Pointer:
		return false
	}
	return true
}

func (x *fixer) declare(s *syntax.AssignStmt) {
	src := x.file.Text()
	from, to := s.Lhs[len(s.Lhs)-1].End(), s.Rhs[0].Pos()
	op := strings.IndexByte(src[from:to], '=')
	if s.Op != syntax.Assign || op < 0 || strings.TrimSpace(src[from:to]) != "=" {
		return
	}
	var names []string
	for _, l := range s.Lhs {
		id, ok := l.(*syntax.Ident)
		if !ok || id.Name != "_" && !slices.ContainsFunc(x.problems(x.file.Path), func(d sema.Diag) bool { return d.Code == "undefined" && d.Span == id.Span }) {
			return
		}
		names = append(names, id.Name)
	}
	define := replace(from+op, from+op+1, ":=")
	what := "`" + strings.Join(names, "`, `") + "`"
	// The variable may change below.
	if edits := (changes{x.file.Path: {insert(s.Pos(), "mut "), define}}); x.changesLater(s, names) {
		x.offer("Declare "+what+" with `mut` and `:=`", true, reveals, edits)
		return
	}
	x.offer("Declare "+what+" with `:=`", true, reveals, changes{x.file.Path: {define}})
}

// changesLater reports whether one of the variables that s would declare could not
// be immutable.
func (x *fixer) changesLater(s *syntax.AssignStmt, names []string) bool {
	path := x.in.Unit.File.PathTo(s.Pos())
	if slices.ContainsFunc(path, func(n syntax.Node) bool { f, ok := n.(*syntax.For); return ok && f.Init == syntax.Stmt(s) }) {
		return false // what a loop counts with can always change
	}
	if writes(path, s.End(), names) {
		return true
	}
	from, to := s.Lhs[len(s.Lhs)-1].End(), s.Rhs[0].Pos()
	after, moved := retouch(x.s, map[*cache.File][]Edit{x.file: {replace(from, to, " := ")}})
	if in := after.Check(x.file.Path); in != nil && writes(path, s.End(), lent(in, s.Pos(), names)) {
		return true
	}
	return slices.ContainsFunc(x.fresh(x.file.Path, Diagnostics(after, x.file.Path), moved[x.file.Path]), func(d sema.Diag) bool {
		return slices.ContainsFunc(names, func(n string) bool {
			return d.Code == "immutable" && strings.HasPrefix(d.Msg, "`"+n+"` ") || d.Code == "alias" && strings.Contains(d.Msg, " immutable `"+n+"`")
		})
	})
}

// lent returns the variables that get a reference from a method of one of those with some
// names, as in `mut b := a.first()`: what changes through them could be a part of a.
func lent(in *sema.Info, at int, names []string) (out []string) {
	path := in.Unit.File.PathTo(at)
	i := slices.IndexFunc(path, func(n syntax.Node) bool { _, ok := n.(*syntax.Block); return ok })
	if i < 0 {
		return nil
	}
	syntax.Walk(path[i], func(n syntax.Node) bool {
		if s, ok := n.(*syntax.DefineStmt); ok && len(s.Vars) == 1 && s.Vars[0].Mut {
			if call, ok := s.Rhs[0].(*syntax.Call); ok {
				if sel, ok := call.Fn.(*syntax.Selector); ok {
					of, variable := sel.X.(*syntax.Ident)
					if _, ref := in.TypeOf(call).(*sema.Pointer); ref && variable && slices.Contains(names, of.Name) {
						out = append(out, s.Vars[0].Name.Name)
					}
				}
			}
		}
		return true
	})
	return out
}

// writes reports whether the function around, after a place, assigns to one of the variables
// or passes it as `mut`. The server says nothing of that where the code depends on types that
// it does not know, as in a `$for`.
func writes(path []syntax.Node, after int, names []string) (found bool) {
	var of func(x syntax.Expr)
	of = func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.Index:
			of(x.X)
		case *syntax.Selector:
			of(x.X)
		case *syntax.Paren:
			of(x.X)
		case *syntax.Postfix:
			of(x.X)
		case *syntax.OrExpr:
			of(x.X)
		case *syntax.Call: // a.last()[0] = 1
			if sel, ok := x.Fn.(*syntax.Selector); ok {
				of(sel.X)
			}
		case *syntax.If, *syntax.Match:
			for _, v := range values(x) {
				of(v)
			}
		case *syntax.Ident:
			found = found || x.Pos() >= after && slices.Contains(names, x.Name)
		}
	}
	var block syntax.Node // where the variables are seen
	for _, n := range path {
		if b, ok := n.(*syntax.Block); ok {
			block = b
		}
	}
	if block == nil {
		return false
	}
	syntax.Walk(block, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.AssignStmt:
			for _, l := range n.Lhs {
				of(l)
			}
		case *syntax.ExprStmt:
			switch e := n.X.(type) {
			case *syntax.Binary:
				if e.Op == syntax.Shl {
					of(e.X)
				}
			case *syntax.Postfix:
				if e.Op == syntax.Inc || e.Op == syntax.Dec {
					of(e.X)
				}
			}
		case *syntax.ForIn:
			if slices.ContainsFunc(n.Vars, func(b *syntax.Binding) bool { return b.Mut }) {
				of(n.X)
			}
		case *syntax.Match:
			if n.Mut {
				of(n.Subject)
			}
		case *syntax.MutExpr:
			of(n.X)
		case *syntax.Asm:
			for _, x := range n.Args[:n.Out] {
				of(x)
			}
		case *syntax.Arg:
			if n.Mut {
				of(n.X)
			}
		}
		return !found
	})
	return found
}

func (x *fixer) redefined() {
	nodes := x.in.Unit.File.PathTo(x.target.Span.Pos())
	for _, n := range slices.Backward(nodes) {
		s, ok := n.(*syntax.DefineStmt)
		if !ok {
			continue
		}
		from, to := s.Vars[0].Pos(), s.Rhs[0].Pos()
		op := strings.Index(x.file.Text()[from:to], ":=")
		if len(s.Vars) != 1 || s.Vars[0].Name.Span != x.target.Span || op < 0 {
			return
		}
		name := s.Vars[0].Name
		edits := changes{x.file.Path: {replace(from+op, from+op+2, "=")}}
		if from < name.Pos() {
			edits.add(x.file.Path, replace(from, name.Pos(), ""))
		}
		x.offer("Assign to `"+name.Name+"` with `=`", true, follows, edits)
		return
	}
}

func isShared(o *sema.Object) bool {
	switch n := o.Node.(type) {
	case *syntax.Binding:
		return n.Kind == syntax.KwShared
	case *syntax.Param:
		return n.Kind == syntax.KwShared
	}
	return false
}

func (x *fixer) capture() {
	u := x.in.UseAt(x.target.Span.Pos())
	if u == nil || u.Obj == nil {
		return
	}
	name := u.Obj.Name
	words := []string{"", "mut "}
	if isShared(u.Obj) {
		words = []string{"shared "}
	}
	for _, mut := range words {
		var edits []Edit
		for _, n := range x.in.Unit.File.PathTo(x.target.Span.Pos()) {
			lit, ok := n.(*syntax.FnLit)
			if !ok || lit.Contains(u.Obj.Span.Pos()) || lit.Body == nil || !lit.Body.Contains(x.target.Span.Pos()) ||
				slices.ContainsFunc(lit.Captures, func(b *syntax.Binding) bool { return sema.Plain(b.Name.Name) == name }) {
				continue
			}
			if n := len(lit.Captures); n > 0 {
				edits = append(edits, insert(lit.Captures[n-1].End(), ", "+mut+name))
			} else {
				edits = append(edits, insert(lit.Pos()+len("fn"), " ["+mut+name+"]"))
			}
		}
		if len(edits) == 0 || x.offer("Capture `"+mut+name+"`", true, follows, changes{x.file.Path: edits}) {
			return
		}
	}
}

// Literals and matches.

func (x *fixer) exhaustive() {
	gaps := x.in.Gaps()
	i := slices.IndexFunc(gaps, func(g sema.Gap) bool { return g.Match.Pos() == x.target.Span.Pos() })
	if i < 0 {
		return
	}
	g := gaps[i]
	title := "Add a branch for `" + g.Missing[0] + "`"
	if g.Missing[0] == "else" {
		title = "Add an `else` branch"
	}
	if n := len(g.Missing); n > 1 {
		title = "Add the " + strconv.Itoa(n) + " missing branches"
	}
	_, in := x.exprAt(g.Match.Span)
	valued := g.Valued || in.fn != nil && slices.ContainsFunc(x.problems(x.file.Path), func(d sema.Diag) bool {
		return d.Code == "missing-return" && in.fn.Pos() <= d.Span.Pos() && d.Span.End() <= in.fn.End()
	})
	add := func(title string, preferred bool, patterns []string) {
		// An empty branch may be one without the value or the return that is needed.
		for _, body := range []string{" {}", " { panic('not implemented') }"} {
			if valued && body == " {}" {
				continue
			}
			var branches []string
			for _, p := range patterns {
				branches = append(branches, p+body)
			}
			if x.offer(title, preferred, strict, changes{x.file.Path: {x.within(g.Match, branches, " ")}}) {
				return
			}
		}
	}
	add(title, true, g.Missing)
	if len(g.Match.Branches) > 0 && g.Missing[0] != "else" { // V wants another one before it
		add("Add an `else` branch", false, []string{"else"})
	}
}

// within adds items at the end of what is between the braces of n, each in its line
// unless n has only one. between separates them there.
func (x *fixer) within(n syntax.Node, items []string, between string) Edit {
	src := x.file.Text()
	brace := n.End() - 1
	line := strings.LastIndexByte(src[:brace], '\n') + 1
	margin := src[line:brace]
	if line > n.Pos() && strings.TrimSpace(margin) == "" {
		var b strings.Builder
		for _, it := range items {
			b.WriteString(margin)
			b.WriteString("\t")
			b.WriteString(it)
			b.WriteString("\n")
		}
		return insert(line, b.String())
	}
	text := strings.Join(items, between) + " "
	if c := src[brace-1]; c != ' ' && c != '\t' && c != '\n' {
		text = " " + text
	}
	return insert(brace, text)
}

func (x *fixer) required() {
	var lit *syntax.StructLit
	for _, n := range x.in.Unit.File.PathTo(x.target.Span.Pos()) {
		if s, ok := n.(*syntax.StructLit); ok && s.Type != nil && s.Type.Pos() == x.target.Span.Pos() && s.Type.End() == x.target.Span.End() {
			lit = s
		}
	}
	src := x.file.Text()
	if lit == nil || lit.LBrace < 0 || src[lit.End()-1] != '}' {
		return
	}
	given := map[string]bool{}
	for _, f := range lit.Fields {
		if f.Name != nil {
			given[sema.Plain(f.Name.Name)] = true
		}
	}
	items, ok := x.fields(x.in.TypeOf(lit), given, 0)
	if !ok || len(items) == 0 {
		return
	}
	name, _, _ := strings.Cut(items[0], ":")
	title := "Give the field `" + name + "`"
	if n := len(items); n > 1 {
		title = "Give the " + strconv.Itoa(n) + " required fields"
	}
	open := int(lit.LBrace) + 1
	end := lit.End() - 1
	last := src[strings.LastIndexByte(src[:end], '\n')+1 : end]
	var e Edit
	switch {
	case len(lit.Fields) == 0 && strings.TrimSpace(src[open:end]) == "":
		if len(items) <= 3 {
			e = replace(open, end, " "+strings.Join(items, ", ")+" ")
			break
		}
		start := strings.LastIndexByte(src[:lit.Pos()], '\n') + 1
		margin := src[start : start+len(src[start:])-len(strings.TrimLeft(src[start:], " \t"))]
		e = replace(open, end, "\n"+margin+"\t"+strings.Join(items, "\n"+margin+"\t")+"\n"+margin)
	case len(lit.Fields) > 0 && strings.TrimSpace(last) != "":
		e = insert(lit.Fields[len(lit.Fields)-1].End(), ", "+strings.Join(items, ", "))
	default:
		e = x.within(lit, items, ", ")
	}
	x.offer(title, true, strict, changes{x.file.Path: {e}})
}

// fields writes the fields that a literal of type t cannot leave out, with an empty
// value.
func (x *fixer) fields(t sema.Type, given map[string]bool, depth int) (out []string, ok bool) {
	for _, m := range x.in.World.Fields(x.in.Pkg, t) {
		if m.Obj == nil || m.Obj.Kind != sema.FieldObj || given[m.Name] || !m.Obj.HasAttr("required") {
			continue
		}
		value := x.zero(m.Type, depth)
		if value == "" {
			return nil, false
		}
		out = append(out, m.Name+": "+value)
	}
	return out, true
}

// zero writes the empty value of a type, "" if it is not known.
func (x *fixer) zero(t sema.Type, depth int) string {
	w, pkg := x.in.World, x.in.Pkg
	const null = "unsafe { nil }"
	switch u := w.Under(pkg, t).(type) {
	case *sema.Basic:
		switch u {
		case sema.Bool:
			return "false"
		case sema.String:
			return "''"
		case sema.Voidptr, sema.Byteptr, sema.Charptr:
			return null
		case sema.Void, sema.Nil, sema.None:
			return ""
		}
		return "0"
	case *sema.Pointer, *sema.Fn:
		return null
	case *sema.Option:
		return "none"
	case *sema.Array, *sema.Map, *sema.Fixed, *sema.Chan:
		return x.fmt(t) + "{}"
	case *sema.Named:
		o := w.DeclOf(pkg, u)
		if o == nil || o.Lang != "" {
			return ""
		}
		switch o.Kind {
		case sema.EnumObj:
			if o.HasAttr("flag") {
				return x.fmt(t) + ".zero()"
			}
			if all := w.MembersOf(o); len(all) > 0 {
				return "." + all[0].Name
			}
		case sema.InterfaceObj:
			if o.Name == "IError" && o.Pkg == w.Builtin {
				return "error('')"
			}
			return null
		case sema.SumObj:
			return x.fmt(t) + "{}"
		case sema.StructObj:
			if depth > 3 {
				return ""
			}
			inner, ok := x.fields(t, nil, depth+1)
			if !ok {
				return ""
			}
			if len(inner) == 0 {
				return x.fmt(t) + "{}"
			}
			return x.fmt(t) + "{ " + strings.Join(inner, ", ") + " }"
		}
	}
	return ""
}
