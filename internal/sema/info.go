package sema

import (
	"fmt"
	"iter"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"slices"
	"sort"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Info is everything known about a file. Each of its declarations is checked by itself,
// the first time that something about it is asked.
type Info struct {
	World *World
	Pkg   *Package
	Unit  *Unit

	parts []*part // by position
	scope *Scope  // the file
	mute  int     // nothing is reported about all of the file
	// was is the function of base that this one was before an edit. The rest of the
	// file is not here.
	was  *syntax.FnDecl
	base *Unit

	read    instances
	whole   atomic.Bool // all the parts have been checked
	once    sync.Once
	sum     sum
	globals globals
}

// sum is what all the parts of a file have to say together.
type sum struct {
	wrong []*part                    // those with something wrong
	asks  []*part                    // those that call generic functions of the file
	users map[*syntax.ImportDecl]int // how many parts use each import
}

// part is what is known about one declaration, or about all of them in a file with
// statements outside of functions, where each sees the variables of those before.
type part struct {
	in    *Info
	once  sync.Once
	done  atomic.Bool
	only  int32 // the place that matters, if it is not zero
	plain bool  // without what `$if T is Shape` tells of T
	span  syntax.Span
	stmts []syntax.Stmt

	uses   []Use // by position
	shared []shared
	ties   [][2]*Object
	kept   atomic.Value
	scopes []region
	diags  []Diag // by position
	gaps   []Gap
	types  []typed
	wants  []wanted
	calls  []CallInfo
	tpars  []tparamRange
	asks   []request
	// imports are the ones used, and pending those that the file only checks when it
	// has no syntax errors.
	imports []*syntax.ImportDecl // the ones used

	told *told // nil if no $if tells what a type parameter is

	miscounted bool // some call has more arguments than its function, or less: what these should be is not known
}

// region is a scope and its place, which is asked often for all those of a function.
type region struct {
	at    syntax.Span
	scope *Scope
}

// wanted is the type that is expected where a name is.
type wanted struct {
	at syntax.Span
	t  Type
}

// buffer is where the longest lists of a part grow, for the next one to use it too.
type buffer struct {
	uses  []Use
	types []typed
	wants []wanted
}

var buffers = sync.Pool{New: func() any { return new(buffer) }}

// keep returns a copy of a list, with no room left over, and the list empty.
func keep[T any](list []T) (kept, empty []T) {
	kept = append(kept, list...)
	clear(list)
	return kept, list[:0]
}

type tparamRange struct {
	span  syntax.Span
	names []string
}

// Check returns what is known about one file of a package. The functions of the file may
// have nothing inside until they are checked, or until its Fill is called.
func (w *World) Check(pkg *Package, u *Unit) *Info {
	f := u.File
	in := &Info{World: w, Pkg: pkg, Unit: u, scope: &Scope{Span: syntax.Span{P: 0, E: int32(len(f.Src))}}}
	if strings.HasSuffix(u.Path, ".js.v") || strings.HasSuffix(u.Path, ".wasm.v") {
		in.mute++ // compiled with another set of modules
	}
	if m := f.Module; m != nil && hasAttr(m.Attrs, f.Src, "translated") {
		in.mute++ // C code, which V checks by the rules of C
	}
	if !builtHere(f, w.Target) {
		in.mute++
	}
	if !u.Split() {
		in.parts = []*part{{in: in, span: in.scope.Span, stmts: f.Decls}}
		return in
	}
	parts := make([]part, len(f.Decls))
	in.parts = make([]*part, len(parts))
	for i, d := range f.Decls {
		parts[i] = part{in: in, span: syntax.Span{P: int32(d.Pos()), E: int32(d.End())}, stmts: f.Decls[i : i+1]}
		in.parts[i] = &parts[i]
	}
	return in
}

// Silent reports whether nothing is said about the file, whatever it has: V compiles it with
// other rules, or not at all here.
func (in *Info) Silent() bool { return in.mute > 0 }

// Split reports whether each declaration of the file can be understood without the
// others: no statement is outside of a function.
func (u *Unit) Split() bool { return !slices.ContainsFunc(u.File.Decls, loose) }

// loose reports whether a statement at the top level of a file can declare variables
// for those below.
func loose(s syntax.Stmt) bool {
	switch d := s.(type) {
	case *syntax.ModuleDecl, *syntax.ImportDecl, *syntax.HashStmt, *syntax.EmptyStmt, *syntax.BadStmt, *syntax.FnDecl,
		*syntax.StructDecl, *syntax.InterfaceDecl, *syntax.EnumDecl, *syntax.TypeDecl, *syntax.ConstDecl, *syntax.GlobalDecl:
		return false
	case *syntax.ComptimeIfDecl:
		for _, b := range d.If.Branches {
			if slices.ContainsFunc(b.Body.Stmts, loose) {
				return true
			}
		}
		return false
	case *syntax.ExprStmt:
		if syntax.Compiled(d.X) {
			return false
		}
		if m, ok := d.X.(*syntax.Match); ok && m.Comptime {
			for _, b := range m.Branches {
				if slices.ContainsFunc(b.Body.Stmts, loose) {
					return true
				}
			}
			return false
		}
	}
	return true
}

// Again returns what is known about a function of the file whose body has been written
// again. u has nothing else, as syntax.File.Again gives it.
func (in *Info) Again(was *syntax.FnDecl, u *Unit) *Info {
	out := &Info{World: in.World, Pkg: in.Pkg, Unit: u, mute: in.mute, scope: &Scope{Span: syntax.Span{P: 0, E: int32(len(u.File.Src))}}, was: was, base: in.Unit}
	d := u.File.Decls[0]
	out.parts = []*part{{in: out, span: syntax.Span{P: int32(d.Pos()), E: int32(d.End())}, stmts: u.File.Decls}}
	return out
}

// get checks the declaration if nobody has. If that fails once it always does: with half of
// what is known, something that is used would seem not to be.
func (p *part) get() *part {
	p.once.Do(func() {
		in := p.in
		in.Unit.File.FillIn(p.span)
		c := &checker{info: p, scope: in.scope, mute: in.mute, only: p.only}
		c.env = &env{w: in.World, pkg: in.Pkg, unit: in.Unit, c: c}
		c.fn = &fnInfo{name: "main", ret: Void, main: true, body: p.stmts}
		b := buffers.Get().(*buffer)
		p.uses, p.types, p.wants = b.uses, b.types, b.wants
		c.topLevel(p.stmts)
		if len(in.scope.Vars) > 0 { // only when this part is all of the file
			c.unused(in.scope)
		}
		p.imports = c.imports
		slices.SortStableFunc(p.uses, func(a, b Use) int { return int(a.Span.P - b.Span.P) })
		slices.SortStableFunc(p.diags, func(a, b Diag) int { return int(a.Span.P - b.Span.P) })
		p.uses, b.uses = keep(p.uses)
		p.types, b.types = keep(p.types)
		p.wants, b.wants = keep(p.wants)
		buffers.Put(b)
		p.done.Store(true)
	})
	if !p.done.Load() {
		panic(fmt.Sprintf("checking a declaration of %s failed before", p.in.Unit.Path))
	}
	return p
}

// Near returns an Info to ask about the code at off alone: the types of what is there,
// the names that can be used and the calls that it is in. In a function that has not
// been checked, only what they depend on will be.
func (in *Info) Near(off int) *Info {
	out := &Info{World: in.World, Pkg: in.Pkg, Unit: in.Unit, scope: &Scope{Span: in.scope.Span}, mute: in.mute, was: in.was, base: in.base}
	some := false
	i := sort.Search(len(in.parts), func(i int) bool { return in.parts[i].span.End() >= off })
	for ; i < len(in.parts) && in.parts[i].span.Pos() <= off; i++ {
		p := in.parts[i]
		if len(p.stmts) == 1 && (!p.done.Load() || p.miscounted) {
			in.Unit.File.FillIn(p.span)
			if d, ok := p.stmts[0].(*syntax.FnDecl); ok && d.Body != nil && !d.Body.Types {
				p = &part{in: out, only: int32(off), span: p.span, stmts: p.stmts}
				some = true
			}
		}
		out.parts = append(out.parts, p)
	}
	if !some {
		return in
	}
	return out
}

// all returns the parts, all of them checked.
func (in *Info) all() []*part {
	if !in.whole.Load() {
		checked(in.parts)
		in.whole.Store(true)
	}
	return in.parts
}

// checked checks what is left of some parts.
func checked(parts []*part) []*part {
	left := 0
	for _, p := range parts {
		if !p.done.Load() {
			left++
		}
	}
	var next atomic.Int64
	var failure atomic.Value
	var wg sync.WaitGroup
	work := func() {
		for i := next.Add(1) - 1; i < int64(len(parts)); i = next.Add(1) - 1 {
			parts[i].get()
		}
	}
	for range min(left/4, runtime.GOMAXPROCS(0)-1) {
		wg.Go(func() {
			defer func() {
				if r := recover(); r != nil {
					failure.CompareAndSwap(nil, fmt.Sprintf("%v\n%s", r, debug.Stack()))
				}
			}()
			work()
		})
	}
	work()
	wg.Wait()
	if r := failure.Load(); r != nil {
		panic(r) // where the caller can recover
	}
	return parts
}

// summed returns the sum of the parts.
func (in *Info) summed() *sum {
	parts := in.all()
	in.once.Do(func() {
		in.sum.users = map[*syntax.ImportDecl]int{}
		for _, p := range parts {
			if len(p.diags) > 0 {
				in.sum.wrong = append(in.sum.wrong, p)
			}
			if len(p.asks) > 0 {
				in.sum.asks = append(in.sum.asks, p)
			}
			for _, im := range p.imports {
				in.sum.users[im]++
			}
		}
	})
	return &in.sum
}

// around calls f with the declarations that off lies in or at the edge of.
func (in *Info) around(off int, f func(*part) bool) {
	i := sort.Search(len(in.parts), func(i int) bool { return in.parts[i].span.End() >= off })
	for ; i < len(in.parts) && in.parts[i].span.Pos() <= off; i++ {
		if !f(in.parts[i].get()) {
			return
		}
	}
}

// UseAt returns the use of the name at off.
func (in *Info) UseAt(off int) (found *Use) {
	in.around(off, func(p *part) bool {
		i := sort.Search(len(p.uses), func(i int) bool { return p.uses[i].Span.End() >= off })
		for ; i < len(p.uses) && p.uses[i].Span.Pos() <= off; i++ {
			if p.uses[i].Span.Contains(off) {
				found = &p.uses[i]
				return false
			}
		}
		return true
	})
	return found
}

// SharedAt returns what the name at off can be, where a branch of a match for several types
// uses what all of them have.
func (in *Info) SharedAt(off int) (objs []*Object) {
	in.around(off, func(p *part) bool {
		for _, s := range p.shared {
			if s.span.Contains(off) {
				objs = s.objs
			}
		}
		return objs == nil
	})
	return objs
}

// Ties calls f with the members called name that two types have to go on calling the same:
// V makes one of the other, as in A{...b}, or takes it for the other, as one of another module
// for an interface.
func (in *Info) Ties(name string, f func(a, b *Object)) {
	for _, p := range in.all() {
		for _, t := range p.ties {
			if t[0].Name == name {
				f(t[0], t[1])
			}
		}
	}
}

// Uses calls f with the occurrences of names in each declaration of the file, by
// position. Those of a function that has been written again come with its Info. With a
// name, the declarations that cannot have it are left out. kept is a place to store
// what is made out of the uses, for the next time.
func (in *Info) Uses(again []*Info, name string, f func(again *Info, uses []Use, kept *atomic.Value)) {
	parts := in.parts
	if len(again) > 0 || name != "" {
		parts = in.naming(again, name)
	}
	for _, p := range checked(parts) {
		var a *Info
		if slices.Contains(again, p.in) {
			a = p.in
		}
		f(a, p.uses, &p.kept)
	}
}

// naming returns the parts with a name in their text, those written again included.
func (in *Info) naming(again []*Info, name string) (parts []*part) {
	src := in.Unit.File.Src
	next := -1 // where the name comes, as far as it was looked for
	for _, p := range in.parts {
		if a := in.replaced(p, again); a != nil {
			if p = a.parts[0]; strings.Contains(p.span.Text(a.Unit.File.Src), name) {
				parts = append(parts, p)
			}
			continue
		}
		if next < p.span.Pos() {
			if next = strings.Index(src[p.span.P:], name); next < 0 {
				next = len(src)
			} else {
				next += p.span.Pos()
			}
		}
		if next+len(name) <= p.span.End() {
			parts = append(parts, p)
		}
	}
	return parts
}

// About returns the names in the declarations that have one of some words in their text,
// and what is wrong there. Nothing changes in the others when one of the words takes the
// place of another. With soft, it is also what a file with syntax errors keeps to itself.
// They are only those of within if it is not empty.
func (in *Info) About(words []string, soft bool, within syntax.Span) (uses []Use, wrong []Diag) {
	var parts []*part
	for _, p := range in.parts {
		if within.E > 0 && (p.span.E <= within.P || within.E <= p.span.P) {
			continue
		}
		if text := p.span.Text(in.Unit.File.Src); slices.ContainsFunc(words, func(w string) bool { return strings.Contains(text, w) }) {
			parts = append(parts, p)
		}
	}
	for _, p := range checked(parts) {
		uses = append(uses, p.uses...)
		for _, d := range p.diags {
			if soft || !d.soft {
				wrong = append(wrong, d)
			}
		}
	}
	if in.mute == 0 {
		in.twice(nil, func(_ *Unit, d Diag) { wrong = append(wrong, d) })
	}
	return uses, wrong
}

// replaced returns the one of again that has what p was.
func (in *Info) replaced(p *part, again []*Info) *Info {
	for _, a := range again {
		if p.stmts[0] == syntax.Stmt(a.was) {
			return a
		}
	}
	return nil
}

// part returns what is known about a function of the file.
func (in *Info) part(d *syntax.FnDecl) *part {
	i := sort.Search(len(in.parts), func(i int) bool { return in.parts[i].span.End() >= d.End() })
	if i < len(in.parts) && in.parts[i].stmts[0] == syntax.Stmt(d) {
		return in.parts[i]
	}
	return nil
}

// All calls f for the occurrences of names in the file, by position.
func (in *Info) All() iter.Seq[*Use] {
	return func(yield func(*Use) bool) {
		for _, p := range in.all() {
			for i := range p.uses {
				if !yield(&p.uses[i]) {
					return
				}
			}
		}
	}
}

// Scopes returns the regions of the functions of the file.
func (in *Info) Scopes() []*Scope {
	out := []*Scope{in.scope}
	for _, p := range in.all() {
		for _, r := range p.scopes {
			out = append(out, r.scope)
		}
	}
	return out
}

// Gaps returns the matches that do not cover every case.
func (in *Info) Gaps() (out []Gap) {
	for _, p := range in.all() {
		out = append(out, p.gaps...)
	}
	return out
}

// TypeOf returns the type of an expression of the file.
func (in *Info) TypeOf(x syntax.Expr) (t Type) {
	in.around(x.Pos(), func(p *part) bool {
		t = p.typeOf(x)
		return t == nil
	})
	return t
}

// Expected returns the type that what is around the name at off asks for, as the code has to write
// it, nil if anything can be there. The name can be the one after a dot.
func (in *Info) Expected(off int) Type {
	t := in.wantedAt(off)
	if told := in.written(off); told != nil {
		if w := told.plain.wantedAt(off); told.hides(t, w) {
			return w
		}
	}
	return t
}

func (in *Info) wantedAt(off int) (t Type) {
	in.around(off, func(p *part) bool {
		for i := len(p.wants) - 1; i >= 0; i-- {
			if w := &p.wants[i]; int(w.at.P) <= off && off <= int(w.at.E) {
				t = w.t
				return false
			}
		}
		return true
	})
	return t
}

// Number returns the value of a number that is written, or that of a constant.
func (in *Info) Number(x syntax.Expr) (int64, bool) {
	return (&env{w: in.World, pkg: in.Pkg, unit: in.Unit}).evalInt(x, 0)
}

// Macro returns the type of C.NAME, a value that nothing declares.
func (in *Info) Macro(x *syntax.Selector) (t Type) {
	in.around(x.Pos(), func(p *part) bool {
		if slices.ContainsFunc(p.types, func(v typed) bool { return v.x == x }) { // and not a type
			t = (&env{w: in.World, pkg: in.Pkg, unit: in.Unit}).macro(x)
		}
		return t == nil
	})
	return t
}

func (p *part) typeOf(x syntax.Expr) Type {
	if p == nil { // only the type of an expression is wanted
		return nil
	}
	for _, e := range slices.Backward(p.types) {
		if e.x == x {
			return e.t
		}
	}
	return nil
}

// CallAt returns the innermost call whose arguments contain off.
func (in *Info) CallAt(off int) (best *CallInfo) {
	in.around(off, func(p *part) bool {
		for i := range p.calls {
			c := &p.calls[i]
			end := c.Call.End()
			if c.Call.RParen >= 0 {
				end = int(c.Call.RParen)
			}
			if int(c.Call.LParen) < off && off <= end && (best == nil || c.Call.LParen > best.Call.LParen) {
				best = c
			}
		}
		return true
	})
	return best
}

// Variants returns what x, a name or a path of them, can be in a branch for several
// variants of a sum type.
func (in *Info) Variants(x syntax.Expr) []Type {
	path, off := path(x), int32(x.Pos())
	root := path[:max(0, strings.IndexAny(path+".", ".["))]
	for s := in.ScopeAt(x.Pos()); s != nil && path != ""; s = s.Parent {
		for _, k := range slices.Backward(s.casts) {
			if k.path == path && k.from <= off {
				return k.any
			}
		}
		if slices.ContainsFunc(s.Vars, func(o *Object) bool { return o.Name == root && o.Span.P < off }) {
			break
		}
	}
	if i, ok := x.(*syntax.Index); ok { // those of its elements
		var list []Type
		lists := in.Variants(i.X)
		if p, ok := in.TypeOf(i.X).(*Pointer); ok && isFixed(in.World.Under(in.Pkg, p.Elem)) { // or it is all of the array
			lists = []Type{p.Elem}
		}
		for _, t := range lists {
			elem := elemOf(deref(in.World.Under(in.Pkg, t)))
			if elem == nil {
				return nil
			}
			list = append(list, elem)
		}
		return list
	}
	return nil
}

// ScopeAt returns the innermost scope at off.
func (in *Info) ScopeAt(off int) *Scope {
	best := region{in.scope.Span, in.scope}
	in.around(off, func(p *part) bool {
		for _, r := range p.scopes {
			if r.at.Contains(off) && r.at.P >= best.at.P && r.at.E <= best.at.E {
				best = r
			}
		}
		return true
	})
	return best.scope
}

// TypeParamsAt lists the type parameters in scope at off.
func (in *Info) TypeParamsAt(off int) (out []string) {
	in.around(off, func(p *part) bool {
		for _, r := range p.tpars {
			if r.span.Contains(off) {
				for _, n := range r.names {
					if n != "" {
						out = append(out, n)
					}
				}
			}
		}
		return true
	})
	return out
}

// Diags returns what is wrong in the file, by position, besides its syntax.
func (in *Info) Diags() []Diag {
	var out []Diag
	in.Problems(nil, func(_ *Unit, d Diag) { out = append(out, d) })
	slices.SortStableFunc(out, func(a, b Diag) int { return int(a.Span.P - b.Span.P) })
	return out
}

// Problems calls f for each thing that is wrong in a file when some of its functions
// have been written again, as again has them. The places are those of the unit that f
// gets.
func (in *Info) Problems(again []*Info, f func(*Unit, Diag)) {
	errs := 0
	for _, e := range in.Unit.File.Errors() {
		if !slices.ContainsFunc(again, func(a *Info) bool { return a.was.P <= e.Pos && e.Pos < a.was.E }) {
			errs++
		}
	}
	for _, a := range again {
		errs += len(a.Unit.File.Errors())
	}
	tell := func(p *part) {
		for _, d := range p.diags {
			if errs == 0 || !d.soft {
				f(p.in.Unit, d)
			}
		}
	}
	sum := in.summed()
	for _, p := range sum.wrong {
		if in.replaced(p, again) == nil {
			tell(p)
		}
	}
	for _, a := range again {
		tell(a.parts[0].get())
	}
	if in.mute > 0 {
		return
	}
	in.twice(again, f)
	in.exports(f)
	if errs > 0 {
		return
	}
	in.called(again, f)
	in.untested(f)
	for i, im := range in.Unit.Imports {
		users := sum.users[im.Decl]
		for _, a := range again {
			if slices.Contains(a.parts[0].imports, im.Decl) {
				users++
			}
			if p := in.part(a.was); p != nil && slices.Contains(p.imports, im.Decl) {
				users--
			}
		}
		if users != 0 || im.Name == "_" || slices.ContainsFunc(im.guards, func(g guard) bool {
			return g.x == nil || BranchTruth(g.x, g.branch, in.World.Target) != project.Yes
		}) {
			continue // it may be for what is not looked at here
		}
		// The first has the uses of the one of each branch of a $if.
		if !slices.ContainsFunc(in.Unit.Imports[:i], func(o Import) bool { return o.Path == im.Path && o.Name == im.Name }) {
			f(in.Unit, Diag{Span: im.span(), Severity: Warning, Code: "unused-import", Msg: "module `" + im.Path + "` is imported but never used"})
		}
	}
}

// twice calls f for what the file declares although it exists already.
func (in *Info) twice(again []*Info, f func(*Unit, Diag)) {
	for _, d := range in.Pkg.dups {
		o, old := d[0], d[1]
		if o.Unit != in.Unit || o.Lang != "" && !in.World.otherView(o, old) {
			continue
		}
		if i := slices.IndexFunc(again, func(a *Info) bool { return o.Node == syntax.Node(a.was) }); i >= 0 {
			if len(again[i].Unit.File.Errors()) > 0 {
				continue
			}
		} else if bad, _ := in.Unit.File.Damaged(o.Node); bad {
			continue
		}
		where := ""
		if old.Unit != o.Unit {
			where = " in " + filepath.Base(old.Unit.Path)
		}
		msg := "`" + o.Full() + "` is already declared" + where
		if o.Lang != "" {
			msg = "`" + o.Lang + "." + o.Name + "` is already declared" + where + " with other fields"
		}
		f(in.Unit, Diag{Span: o.Span, Severity: Error, Code: "redefined", Msg: msg})
	}
}

// span is where the path of the module is written.
func (im *Import) span() syntax.Span {
	return syntax.Span{P: im.Decl.Path[0].P, E: im.Decl.Path[len(im.Decl.Path)-1].E}
}

// Dormant tells which declarations there are for the code at off, which has path around it, if it
// is for another platform or flag than the ones here: it returns what gives, for each one, the
// declaration of the same thing that the code has, nil if none. For any other code it is nil.
func (in *Info) Dormant(path []syntax.Node, off int) func(*Object) *Object {
	if !slices.ContainsFunc(path, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Match:
			return n.Comptime && asksPlatform(n.Subject)
		case *syntax.If:
			return slices.ContainsFunc(branchesAt(n, off), func(g guard) bool {
				return BranchTruth(g.x, g.branch, in.World.Target) != project.Yes &&
					slices.ContainsFunc(g.x.Branches[:g.branch+1], func(b *syntax.IfBranch) bool { return asksPlatform(b.Cond) })
			})
		}
		return false
	}) {
		return nil
	}
	var around []guard
	asked := map[string]bool{} // the flags that the code is for
	js := strings.HasSuffix(in.Unit.Path, ".js.v")
	for _, n := range path {
		for _, g := range branchesAt(n, off) {
			around = append(around, g)
			for _, b := range g.x.Branches[:g.branch+1] {
				if b.Cond != nil {
					syntax.Walk(b.Cond, func(n syntax.Node) bool {
						if id, ok := n.(*syntax.Ident); ok {
							asked[id.Name] = true
							js = js || strings.HasPrefix(id.Name, "js")
						}
						return true
					})
				}
			}
		}
	}
	targets := []project.Target{in.World.Target} // with a flag
	if !mayBuild(around, in.World.Target) {
		targets = nil
		for t := range in.World.Target.Others() {
			if t.Fits(filepath.Base(in.Unit.Path)) && mayBuild(around, t) {
				targets = append(targets, t)
			}
		}
	}
	given := in.World.Target.Usual()
	given.Builtin = true
	if other := given; !mayBuild(around, given) {
		if other.Define = project.OtherCollector; mayBuild(around, other) {
			given = other
		}
	}
	files := map[*Unit][]project.Target{} // those of targets that compile each file
	there := func(o *Object) bool {
		u := o.Unit
		of, ok := files[u]
		if !ok {
			name := filepath.Base(u.Path)
			flag, absent := project.Define(name)
			lacks := flag != "" && !absent && !asked[flag] && given.Defined(flag) != project.Yes ||
				!js && strings.HasSuffix(name, ".js.v") || name == "map.v" && o.Pkg.hasBackend()
			of = slices.DeleteFunc(slices.Clone(targets), func(t project.Target) bool { return lacks || !t.Fits(name) })
			files[u] = of
		}
		if u.Program && u.Path != in.Unit.Path && programs(o.Pkg.Units) > 1 {
			return false
		}
		guards := u.guards(o.Span.P)
		return len(targets) == 0 || slices.ContainsFunc(of, func(t project.Target) bool { return mayBuild(guards, t) })
	}
	return func(o *Object) *Object {
		if o.Unit == nil || o.Pkg == nil || there(o) {
			return o
		}
		if o.twin {
			for _, x := range o.Pkg.further(o) {
				if there(x) {
					return x
				}
			}
		}
		return nil
	}
}

// hasBackend reports whether p is builtin with files for the backend that V has, one of which is
// there instead of map.v.
func (p *Package) hasBackend() bool {
	names := make([]string, len(p.Units))
	for i, u := range p.Units {
		names[i] = filepath.Base(u.Path)
	}
	return project.HasBackend(names)
}

// guards returns the branches of $if that the declaration at p is in.
func (u *Unit) guards(p int32) []guard {
	i := sort.Search(len(u.decls), func(i int) bool { return int32(u.decls[i].stmt.End()) >= p })
	if i == len(u.decls) {
		return nil
	}
	return u.decls[i].guards
}

// branchesAt returns the branch that n, a $if, has at off.
func branchesAt(n syntax.Node, off int) []guard {
	if x, ok := n.(*syntax.If); ok && x.Comptime {
		for i, b := range x.Branches {
			if b.Body != nil && b.Body.Contains(off) {
				return []guard{{x, i}}
			}
		}
	}
	return nil
}

// mayBuild reports whether t can be a platform for which V compiles what is in all of these
// branches.
func mayBuild(all []guard, t project.Target) bool {
	return !slices.ContainsFunc(all, func(g guard) bool { return g.x != nil && BranchTruth(g.x, g.branch, t) == project.No })
}

// asksPlatform reports whether what $if or $match ask is about the platform or a flag, and
// not only about types and what they have.
func asksPlatform(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Ident, *syntax.Postfix: // windows, @OS, debug ?
		return true
	case *syntax.Paren:
		return asksPlatform(x.X)
	case *syntax.Unary:
		return asksPlatform(x.X)
	case *syntax.Binary:
		switch x.Op {
		case syntax.AndAnd, syntax.OrOr:
			return asksPlatform(x.X) || asksPlatform(x.Y)
		}
		id, ok := x.X.(*syntax.Ident)
		return ok && strings.HasPrefix(id.Name, "@")
	}
	return false
}

// SilentAt reports whether nothing is said about the code at off, whatever it has. It is so too
// in a branch of a $if that may be left out here, and in a statement that lacks a mark or has
// a variable of one that does.
func (in *Info) SilentAt(off int) bool {
	var last syntax.Stmt
	doubt := in.Silent() || slices.ContainsFunc(in.branches(off), func(g guard) bool { return BranchTruth(g.x, g.branch, in.World.Target) != project.Yes })
	for _, n := range in.Unit.File.PathTo(off) {
		if s, ok := n.(syntax.Stmt); ok {
			last = s
			bad, _ := in.Unit.File.Damaged(s)
			doubt = doubt || bad
		}
	}
	if last == nil || doubt {
		return doubt
	}
	_, loose := in.Unit.File.Damaged(last)
	syntax.Walk(last, func(n syntax.Node) bool {
		if id, ok := n.(*syntax.Ident); ok {
			u := in.UseAt(id.Pos())
			doubt = doubt || u != nil && u.Obj != nil && u.Obj.Pkg == nil && u.Obj.Unsure
		}
		return !doubt
	})
	return doubt || len(loose) > 0
}

// branches lists those of a $if that the code at off is in.
func (in *Info) branches(off int) (all []guard) {
	for _, n := range in.Unit.File.PathTo(off) {
		all = append(all, branchesAt(n, off)...)
	}
	return all
}

// Foreign returns a platform that compiles the code at off, if that of in leaves it out.
func (in *Info) Foreign(off int) (t project.Target, ok bool) {
	// This is asked everywhere, and there is hardly ever such a $if before.
	f := in.Unit.File
	i := sort.Search(len(f.Decls), func(i int) bool { return f.Decls[i].End() >= off })
	if i == len(f.Decls) || f.Decls[i].Pos() > off {
		return t, false
	}
	for _, src, found := strings.Cut(f.Src[f.Decls[i].Pos():off], "$if"); ; _, src, found = strings.Cut(src, "$if") {
		if !found {
			return t, false
		}
		if cond, _, _ := strings.Cut(src, "{"); !ofTypes(cond) {
			break
		}
	}
	all := in.branches(off)
	if mayBuild(all, in.World.Target) {
		return t, false
	}
	for t := range in.World.Target.Others() {
		if mayBuild(all, t) {
			return t, true
		}
	}
	return t, false
}
