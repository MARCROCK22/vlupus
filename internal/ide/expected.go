package ide

import (
	"cmp"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// What comes before anything else, in this order.
const (
	toHandle  = -11 + iota // what to do when a value is not there
	toSet                  // the fields of a literal, or of the options of a call
	asTyped                // what has the very name that is typed
	toWrite                // what a value of the expected type looks like
	toLack                 // none
	ofLocal                // a variable that has that type, or a member of what is before the dot
	ofField                // a field of a parameter
	ofName                 // a constant, or a function that returns it
	ofModule               // those of the module that declares the type
	oneOfMany              // the types that a sum type or an interface can hold, when they are many
)

// hope is what is known of the value that is expected at a place.
type hope struct {
	typ       sema.Type // nil if it can be anything
	exact     bool      // V converts nothing there: only what has that very type can come
	short     bool      // V knows there which type [], {}, none and nil have
	read      bool      // V reads through a reference there
	fresh     bool      // it has to be made there: a variable needs a clone, or its value is not known
	kept      bool      // it stays in a field
	listed    bool      // it is an element of a list
	given     bool      // a function that is not `@[unsafe]` returns it
	untold    bool      // V does not know there which enum .value is of
	compared  bool      // with ==
	asked     bool      // it is a condition
	changed   bool      // the function changes it, so it needs a variable
	others    []string  // what makes no sense there: x = x
	hidden    []string  // the names of the locals, which hide those of the module
	qualifier string    // what is written before the name: `mod.`
}

// expecting finds out what is expected of the name at the place.
func (c *completer) expecting() {
	in, off, path := c.in, c.off, c.path
	if c.prefix == "" && (c.start == 0 || c.src[c.start-1] != '.' || c.ahead()) {
		if n := len(path); n > 0 && strings.TrimSpace(c.src[strings.LastIndexByte(c.src[:off], '\n')+1:off]) == "" {
			if _, ok := path[n-1].(*syntax.Block); ok { // a statement begins
				return
			}
		}
		if !c.inBody() { // to read the rest again takes longer
			return
		}
		// Nothing is written: a name that nothing can have there tells it.
		at := c.here(syntax.Span{P: int32(off), E: int32(off)})
		edited := c.s.WithEdited(c.file.Edited(at.Pos(), at.End(), "_a"), c.file.Version)
		v, there := near(edited, c.file.Path, at.Pos()+1)
		if v == nil {
			return
		}
		in, off, path = v.in, there, v.in.Unit.File.PathTo(there)
		c.late = defining(path, off, c.off+1-off)
	}
	if unused(path) { // to find that out takes longer
		return
	}
	if c.hope.typ = in.Expected(off); c.hope.typ != nil {
		c.hope.around(in, path, off)
	}
}

// unused reports whether path leads to a name that is a whole statement and has others after it.
func unused(path []syntax.Node) bool {
	for i, n := range slices.Backward(path) {
		switch n.(type) {
		case *syntax.Ident, *syntax.Selector:
			continue
		case *syntax.ExprStmt:
			b, ok := path[max(0, i-1)].(*syntax.Block)
			return ok && b.Stmts[len(b.Stmts)-1] != n
		}
		return false
	}
	return false
}

// ahead reports whether the name after the dot at the place, of which nothing is written, is taken
// from the next line. It does not matter where a statement begins, as nothing is expected there.
func (c *completer) ahead() bool {
	for i, n := range slices.Backward(c.path) {
		if s, ok := n.(*syntax.Selector); ok && s.X.End() < c.start && c.start < s.Sel.Pos() {
			return !opens(c.path[:i+1])
		}
	}
	return false
}

// around finds out what the code does with the value at off, which path leads to.
func (h *hope) around(in *sema.Info, path []syntax.Node, off int) {
	if apart(path, off) {
		h.typ = nil
		return
	}
	src := in.Unit.File.Src
	other := func(x syntax.Expr) {
		if x.End() < off || off < x.Pos() {
			h.others = append(h.others, src[x.Pos():x.End()])
		}
	}
	for i, n := range slices.Backward(path) {
		switch n := n.(type) {
		case *syntax.Ident, *syntax.Selector, *syntax.Paren:
			continue
		case *syntax.Arg:
			h.changed = n.Mut
			if i > 1 && n.Mut {
				if _, ok := path[i-2].(*syntax.Spawn); ok { // it only takes references
					h.typ = nil
					return
				}
			}
			call, ok := path[max(0, i-1)].(*syntax.Call)
			if h.kept = n.Name != nil || !ok; ok {
				h.argument(in, call, n, off)
			} else {
				h.short = true
			}
		case *syntax.MutExpr:
			h.changed, h.exact = true, true
		case *syntax.Binary:
			other(n.X)
			h.asked = n.Op == syntax.AndAnd || n.Op == syntax.OrOr
			h.compared = n.Op == syntax.Eq || n.Op == syntax.Ne
			h.exact = n.Op != syntax.Shl && n.Op != syntax.Arrow
			if adds := !h.exact && in.TypeOf(n) == sema.Void; !adds && !operates(in.World, in.Pkg, n.Op.String(), h.typ) {
				h.typ = nil
			}
		case *syntax.AssignStmt:
			for _, x := range n.Lhs {
				other(x)
				if borrows(in, x) {
					h.typ = nil
					return
				}
			}
			if h.short = n.Op == syntax.Assign; !h.short {
				if h.exact = true; !operates(in.World, in.Pkg, strings.TrimSuffix(n.Op.String(), "="), h.typ) {
					h.typ = nil
					return
				}
			}
			switch in.World.Under(in.Pkg, h.typ).(type) {
			case *sema.Array, *sema.Map:
				h.fresh = true
			}
		case *syntax.Return:
			if n.Bare() { // the values of a branch: V finds out their types from them
				h.typ = nil
				return
			}
			h.short = len(n.Results) == 1
			h.given = !surroundingsOf(path[:i]).unsafe(src)
		case *syntax.Field, *syntax.ConstSpec, *syntax.GlobalSpec:
			h.short = true
		case *syntax.MatchBranch: // which value a constant has is not known here, and V wants each one once
			if o := in.World.DeclOf(in.Pkg, h.typ); o == nil || o.Kind != sema.EnumObj {
				h.typ = nil
			} else if m, ok := path[max(0, i-1)].(*syntax.Match); ok {
				for _, b := range m.Branches {
					for _, x := range b.Conds {
						other(x)
					}
				}
			}
			h.exact, h.compared, h.fresh = true, true, true
		case *syntax.Unary:
			h.asked, h.exact = n.Op == syntax.Not, true
			if n.Op == syntax.Star {
				h.typ = nil
			}
		case *syntax.If, *syntax.IfBranch, *syntax.For, *syntax.Assert:
			h.asked, h.exact = i > 0, true
		case *syntax.ArrayLit:
			h.exact, h.listed = true, true
			h.untold = len(n.Elems) > 0 && off <= n.Elems[0].End() && defines(path[:i])
			for _, x := range n.Elems { // another one can tell something else
				if t := cmp.Or(in.WrittenType(x), in.TypeOf(x)); (x.End() < off || off < x.Pos()) && sema.Known(t) && !alike(in, h.typ, t) {
					h.typ = nil
					return
				}
			}
		default:
			h.exact = true
		}
		return
	}
}

// defines reports whether path leads to the value of a variable, or to that of a branch of it. In
// a list that is one V does not look at what the other branches have.
func defines(path []syntax.Node) bool {
	for _, n := range slices.Backward(path) {
		switch n.(type) {
		case *syntax.DefineStmt:
			return true
		case *syntax.ExprStmt, *syntax.Block, *syntax.If, *syntax.IfBranch, *syntax.Match, *syntax.MatchBranch, *syntax.Paren:
		default:
			return false
		}
	}
	return false
}

// alike reports whether a list for values of type t can have one of type other: two numbers may
// need a conversion, which is not looked at here.
func alike(in *sema.Info, t, other sema.Type) bool {
	_, plain := in.World.Under(in.Pkg, t).(*sema.Basic)
	_, also := in.World.Under(in.Pkg, sema.Settled(other)).(*sema.Basic)
	return plain && also || other == sema.None || other == sema.Nil || in.World.Fits(in.Pkg, t, other)
}

// borrows reports whether V may ask for a reference where the target x of an assignment is of the
// type that a reference holds.
func borrows(in *sema.Info, x syntax.Expr) bool {
	star, ok := x.(*syntax.Unary)
	if ok = ok && star.Op == syntax.Star; ok {
		x = star.X
	}
	id, _ := x.(*syntax.Ident)
	if id == nil {
		return false
	}
	u := in.UseAt(id.Pos())
	if u == nil || u.Obj == nil {
		return false
	}
	if ok { // of a parameter that is a reference to one
		return u.Obj.Refers()
	}
	_, fixed := in.World.Under(in.Pkg, u.Obj.Type).(*sema.Fixed)
	return fixed && u.Obj.Rebinds()
}

// operates reports whether V takes op between two values of type t.
func operates(w *sema.World, pkg *sema.Package, op string, t sema.Type) bool {
	if op == "<<" || op == ">>" || op == ">>>" { // of another type, even if it is a number
		return false
	}
	equals := op == "==" || op == "!="
	switch t := w.Under(pkg, t).(type) {
	case *sema.Result:
		return false
	case *sema.Pointer: // p + 1
		return equals
	case *sema.Basic:
		switch t {
		case sema.Voidptr, sema.Byteptr, sema.Charptr:
			return equals
		case sema.Bool:
			return equals || op == "&&" || op == "||"
		case sema.F32, sema.F64:
			return op != "%"
		}
	}
	return true
}

// apart reports whether V takes there only something that no list of names can tell: what a
// channel gives in a select, how to compare a and b in a sort, and what does not change for a
// static variable or the condition of a $if.
func apart(path []syntax.Node, off int) bool {
	for _, n := range slices.Backward(path) {
		switch n := n.(type) {
		case *syntax.Block:
			return false
		case *syntax.SelectBranch:
			return true
		case *syntax.If:
			if n.Comptime {
				return true
			}
		case *syntax.DefineStmt:
			return slices.ContainsFunc(n.Vars, func(v *syntax.Binding) bool { return v.Kind == syntax.KwStatic })
		case *syntax.Call:
			if s, ok := n.Fn.(*syntax.Selector); ok && int(n.LParen) < off && (s.Sel.Name == "sort" || s.Sel.Name == "sorted") {
				return true
			}
		}
	}
	return false
}

// argument is around for an argument of a call.
func (h *hope) argument(in *sema.Info, call *syntax.Call, arg *syntax.Arg, off int) {
	w := in.World
	ci := in.CallAt(off)
	if ci == nil || ci.Call != call { // a cast, which is for what has another type
		if o, ok := w.Under(in.Pkg, h.typ).(*sema.Option); ok { // V gives it no other option
			h.typ = o.Elem
		}
		if o := w.DeclOf(in.Pkg, h.typ); o == nil || o.Kind != sema.SumObj && o.Kind != sema.InterfaceObj {
			h.typ = nil
		}
		return
	}
	if i := slices.Index(call.Args, arg); ci.Fn != nil && i < len(ci.Fn.Shown().Params) && ci.Fn.Shown().Params[i].Kind == syntax.KwShared {
		h.typ = nil // it needs the word too
		return
	}
	if m, ok := call.Fn.(*syntax.Selector); ok && (ci.Obj == nil || ci.Obj.Pkg == w.Builtin) {
		if h.typ == sema.Bool {
			h.asked = slices.Contains([]string{"filter", "any", "all", "count"}, m.Sel.Name)
		}
		if m.Sel.Name == "map" { // what it gives tells the type of the list
			h.exact, h.untold = true, true
			return
		}
	}
	if _, ok := w.Under(in.Pkg, h.typ).(*sema.Fn); ok && ci.Obj != nil && ci.Obj.Lang != "" {
		h.typ = nil // C has other sizes for the numbers
		return
	}
	open := generic(w, ci.Obj)
	h.exact, h.short, h.read = open, !open && !rest(ci.Fn, slices.Index(call.Args, arg)), arg.Name == nil && !open
}

// rest reports whether the argument i of f is one of those that f takes any number of.
func rest(f *sema.Fn, i int) bool {
	return f != nil && f.Variadic && i >= len(f.Shown().Params)-1
}

// generic reports whether V finds out from the arguments of the function o what it works with.
func generic(w *sema.World, o *sema.Object) bool {
	if o == nil {
		return false
	}
	f := w.Signature(o)
	return len(o.TypeParams()) > 0 || f != nil && slices.ContainsFunc(f.Params, func(p sema.Param) bool { return !sema.Known(p.Type) })
}

var (
	truth  = fixed(KindKeyword, "", "false", "true")
	absent = fixed(KindKeyword, "", "none")
)

// fitting offers what a value of the expected type looks like, and the names that have it. The
// locals have been offered already.
func (c *completer) fitting() {
	h := &c.hope
	if h.typ == nil {
		return
	}
	for i, l := range c.loose { // the values of a big enum would leave no room for it
		if l.Label == c.prefix {
			c.loose[i].rank = min(l.rank, asTyped)
		}
	}
	if next := c.src[c.off:]; !h.changed && (next == "" || !isWord(next[0]) && !strings.ContainsRune("({[.", rune(next[0]))) {
		c.write(h.typ)
	}
	if h.qualifier != "" || h.changed || h.compared && h.fresh {
		return
	}
	want := h.typ
	if r, ok := want.(*sema.Result); ok {
		want = r.Elem
	}
	key, ok := sema.KeyOf(want)
	if !ok || sema.NameOf(want) == "" {
		return
	}
	clones := h.fresh // a constant with a list needs it in a field too
	switch c.in.World.Under(c.in.Pkg, want).(type) {
	case *sema.Array, *sema.Map:
		clones = clones || h.kept
	}
	keep := func(o *sema.Object) bool {
		return !(clones && o.Kind == sema.ConstObj || h.fresh && o.Kind == sema.GlobalObj)
	}
	c.offer(c.having(c.in.Pkg, want, key, ""), ofName, func(o *sema.Object) bool {
		return keep(o) && !c.reserved(o) && !c.inside(o) && !slices.Contains(h.hidden, o.Name) && !slices.Contains(h.others, o.Name)
	})
	if p := c.home(want); p != nil && !p.SameModule(c.in.Pkg) {
		for _, im := range c.in.Unit.Imports {
			if im.Name != "_" && c.in.World.Package(c.in.World.Resolve(c.in.Unit, im.Path)) == p {
				c.offer(c.having(p, want, key, im.Name+"."), ofModule, func(o *sema.Object) bool { return o.Pub && keep(o) })
			}
		}
	}
}

// inside reports whether the place is in the declaration of o, a function or a constant.
func (c *completer) inside(o *sema.Object) bool {
	return slices.ContainsFunc(c.path, func(n syntax.Node) bool {
		switch d := n.(type) {
		case *syntax.FnDecl:
			return d.Receiver == nil && d.Static == nil && d.Name != nil && d.Name.Name == o.Name
		case *syntax.ConstSpec:
			return d.Name.Name == o.Name
		}
		return false
	})
}

// home returns the package that declares a type, nil if none does.
func (c *completer) home(t sema.Type) *sema.Package {
	if o := c.in.World.DeclOf(c.in.Pkg, t); o != nil && o.Pkg != c.in.World.Builtin {
		return o.Pkg
	}
	return nil
}

// takes reports whether what has type t can be given at the place.
func (c *completer) takes(t sema.Type) bool {
	w, h := c.in.World, &c.hope
	if h.typ == nil || h.fresh {
		return false
	}
	if h.exact || h.changed {
		return sema.Same(h.typ, t)
	}
	if p, ok := w.Under(c.in.Pkg, t).(*sema.Pointer); ok && h.read {
		if _, number := w.Under(c.in.Pkg, p.Elem).(*sema.Basic); !number && w.Fits(c.in.Pkg, h.typ, p.Elem) {
			return true
		}
	}
	return w.Fits(c.in.Pkg, h.typ, t)
}

// localFits reports whether the variable o, of type t, can be given at the place. known is the type
// that V knows it to have there.
func (c *completer) localFits(o *sema.Object, t, known sema.Type) bool {
	if c.hope.changed && (!o.Mut || !sema.Same(o.Type, known)) || c.hope.listed && o.Refers() {
		return false
	}
	return c.hope.typ != nil && !o.Kind.IsType() && !slices.Contains(c.hope.others, o.Name) && c.takes(t) &&
		!(c.hope.kept && c.lent(c.path, o, known)) && (!o.Shared() || c.locked(o.Name, c.path))
}

// fields offers those of the parameter o, of type t, that have the expected type.
func (c *completer) fields(o *sema.Object, t sema.Type) {
	switch u := c.in.World.Under(c.in.Pkg, t).(type) {
	case *sema.Named:
	case *sema.Pointer:
		if _, ok := c.in.World.Under(c.in.Pkg, u.Elem).(*sema.Named); !ok {
			return
		}
	default:
		return
	}
	for _, m := range c.in.World.Fields(c.in.Pkg, t) {
		label := o.Name + "." + m.Name
		if m.Obj == nil || m.Obj.Kind != sema.FieldObj || slices.Contains(c.hope.others, label) ||
			!c.in.Unit.Sees(c.in.World, c.in.Pkg, t, m.Obj) || m.Obj.Shared() && !c.locked(label, c.path) {
			continue
		}
		if score, ok := c.either(m.Name, label); ok && c.takes(m.Type) && !c.in.ScopeAt(c.off).Narrowed(label, c.off) {
			it := &Item{Label: label, Insert: o.Spelled() + "." + m.Obj.Spelled(), Kind: KindField, obj: m.Obj}
			c.typed(it, m.Type)
			rank := ofField
			if own, ok := c.fits(m.Name, strings.ToLower(m.Name)); !ok || own > score {
				rank = 1 // what is typed is the name of o, which comes first
			}
			if it.Snippet == "" {
				c.loose = append(c.loose, loose{Choice{Item: it}, rank, score})
			}
		}
	}
}

// either scores a name that can also be found by all of what comes with it.
func (q *query) either(name, whole string) (score int, ok bool) {
	score, ok = q.fits(name, strings.ToLower(name))
	if other, also := q.fits(whole, strings.ToLower(whole)); also && (!ok || other < score) {
		return other, true
	}
	return score, ok
}

// memberFits offers first what has the expected type after a dot.
func (c *completer) memberFits() {
	if c.expecting(); c.hope.typ == nil {
		return
	}
	c.front()
	for _, n := range slices.Backward(c.path) {
		if s, ok := n.(*syntax.Selector); ok {
			if id, ok := s.X.(*syntax.Ident); ok {
				c.hope.qualifier = id.Name + "."
				c.fitting()
			}
			return
		} else if _, ok := n.(*syntax.Ident); !ok {
			return
		}
	}
}

// front offers first the members among those that are offered which have the expected type.
func (c *completer) front() {
	name := sema.NameOf(c.hope.typ)
	var fields map[*sema.Object]sema.Type // those of a Box[int] do not have the type of their declaration
	if n, ok := c.in.World.Under(c.in.Pkg, sema.Strip(c.owns)).(*sema.Named); ok && len(n.Args) > 0 {
		fields = map[*sema.Object]sema.Type{}
		for _, m := range c.in.World.Members(c.in.Pkg, c.in.Unit, c.owns) {
			if !m.Method && m.Obj != nil && !m.Obj.Shared() {
				fields[m.Obj] = m.Type
			}
		}
	}
	for _, s := range slices.Clone(c.sources) {
		c.offer(s.shelf, ofLocal, func(o *sema.Object) bool {
			if o == nil || s.keep != nil && !s.keep(o) {
				return false
			}
			if fields != nil && o.Kind == sema.FieldObj {
				return c.takes(fields[o])
			}
			return (o.Kind == sema.FieldObj || about(o, name)) && c.gives(o, c.takes)
		}, s.edits...)
	}
}

// gives reports whether o, which is not a type, has a type that fits, or returns it.
func (m *maker) gives(o *sema.Object, fits func(sema.Type) bool) bool {
	switch o.Kind {
	case sema.FnObj, sema.MethodObj:
		if len(o.TypeParams()) > 0 { // V may not find them out
			return false
		}
		f, ok := m.world.TypeOf(o).(*sema.Fn)
		return ok && f != nil && fits(f.Ret)
	case sema.ConstObj, sema.GlobalObj, sema.FieldObj:
		return !o.Shared() && fits(m.world.TypeOf(o))
	}
	return false
}

// about reports whether the declaration of o may be about the type called name, without
// finding out which types it has.
func about(o *sema.Object, name string) bool {
	in := func(x syntax.Expr) bool {
		return x != nil && strings.Contains(o.Unit.File.Src[x.Pos():x.End()], name)
	}
	value := func(typ, x syntax.Expr) bool {
		if typ != nil {
			return in(typ)
		}
		switch x := x.(type) {
		case *syntax.StringLit:
			return name == "string"
		case *syntax.Lit:
			return name != "string"
		case *syntax.StructLit:
			return in(x.Type)
		case *syntax.If: // V does not know the type of a $if
			return !x.Comptime
		}
		return x != nil
	}
	if o.Unit == nil || o.Unsure {
		return false
	}
	switch d := o.Node.(type) {
	case *syntax.FnDecl:
		return in(d.Ret)
	case *syntax.ConstSpec:
		return value(d.Type, d.Value)
	case *syntax.GlobalSpec:
		return value(d.Type, d.Value)
	}
	return false
}

// having returns the shelf of the constants of p that have type t, and of the functions that
// return it, also those of the type itself. word is what a file writes before their names.
func (c *completer) having(p *sema.Package, t sema.Type, key, word string) *shelf {
	type havingKey struct {
		p               *sema.Package
		from, typ, word string
		exact           bool
	}
	m, exact := c.maker, c.hope.exact
	return m.world.Keep(havingKey{p, m.from.Key, key, word, exact}, func() any {
		fits := func(x sema.Type) bool { return exact && sema.Same(t, x) || !exact && m.world.Fits(m.from, t, x) }
		name := sema.NameOf(t)
		var objs []*sema.Object
		add := func(o *sema.Object) {
			if (word != "" || !sema.IsBasic(o.Name)) && about(o, name) && m.gives(o, fits) {
				objs = append(objs, o)
			}
		}
		p.Names(add)
		plain := len(objs)
		p.Statics(name, add)
		static := map[*sema.Object]bool{}
		for _, o := range objs[plain:] {
			static[o] = true
		}
		l := listObjects(objs)
		words := make([]string, len(objs))
		for i, o := range l.objs {
			if words[i] = word; static[o] {
				words[i] += name + "."
			}
			if words[i] != "" { // it can be found by what comes before too
				l.lower[i] = strings.ToLower(words[i] + o.Name)
				l.sets[i] = characters(l.lower[i])
			}
		}
		return newShelf(l, func(i int) *Item {
			it := m.object(l.objs[i], nil)
			if words[i] == "" {
				return it
			}
			it.Insert = words[i] + cmp.Or(it.Insert, it.Label)
			if it.Snippet != "" {
				it.Snippet = words[i] + it.Snippet
			}
			it.Label = words[i] + it.Label
			return it
		})
	}).(*shelf)
}

// form offers a text that writes a value, which label shows. It can be found by name too.
func (c *completer) form(kind ItemKind, label, name, detail string, rank int, write func(*pen, *draft) bool) {
	q := c.hope.qualifier
	if !strings.HasPrefix(label, q) {
		return
	}
	score, ok := c.either(name, label[len(q):])
	if !ok {
		return
	}
	d, p := &draft{}, c.pen(c.off)
	if !write(p, d) || p.stuck {
		return
	}
	it := &Item{Label: label[len(q):], Kind: kind, Detail: detail}
	d.into(it)
	it.Insert, it.Snippet = strings.TrimPrefix(it.Insert, q), strings.TrimPrefix(it.Snippet, q)
	c.loose = append(c.loose, loose{Choice{Item: it, Edits: p.edits()}, rank, score})
}

// text writes something with the cursor where the ¦ is.
func text(s string) func(*pen, *draft) bool {
	return func(_ *pen, d *draft) bool {
		before, after, _ := strings.Cut(s, "¦")
		d.add(before)
		d.stop("")
		d.add(after)
		return true
	}
}

// write offers what a value of type t looks like.
func (c *completer) write(t sema.Type) {
	w, pkg, h := c.in.World, c.in.Pkg, &c.hope
	empty := func(short string, u sema.Type) {
		if h.short && short != "" {
			c.form(KindVariable, short, short, c.fmt(u), toWrite, text(short[:1]+"¦"+short[1:]))
		}
		if !h.compared {
			c.empty(u, toWrite)
		}
	}
	switch u := w.Under(pkg, t).(type) {
	case *sema.Result:
		c.write(u.Elem)
	case *sema.Option:
		if t == sema.Type(u) && (h.short || h.compared) && h.qualifier == "" {
			c.offer(absent, toLack, nil)
		}
		if h.exact {
			return
		}
		if ref, ok := w.Under(pkg, u.Elem).(*sema.Pointer); !ok {
			c.write(u.Elem)
		} else if _, alias := u.Elem.(*sema.Named); !alias { // as in pen.value, and V does not take nil
			c.literal(ref.Elem, "&", toWrite)
		}
	case *sema.Basic:
		if u == sema.Bool && !h.asked && !h.compared && h.qualifier == "" {
			c.offer(truth, toWrite, nil)
		}
	case *sema.Pointer:
		_, alias := t.(*sema.Named)
		if _, ok := w.Under(pkg, u.Elem).(*sema.Named); ok && !(alias && h.exact) {
			c.literal(u.Elem, "&", toWrite)
		}
		if h.compared || h.short && (!h.given || c.in.Unit.ReturnsNull(w, pkg, t)) {
			c.form(KindKeyword, null, "nil", c.fmt(t), toWrite, func(_ *pen, d *draft) bool { d.add(null); return true })
		}
	case *sema.Array:
		empty("[]", u)
	case *sema.Map:
		empty("{}", u)
	case *sema.Fixed:
		empty("", t)
	case *sema.Chan, *sema.TypeParam:
		empty("", u)
	case *sema.Fn:
		if !h.exact {
			c.form(KindFunction, "fn {}", "fn", c.fmt(u), toWrite, func(p *pen, d *draft) bool { return p.function(d, u) })
		}
	case *sema.Named:
		o := w.DeclOf(pkg, u)
		if o == nil {
			return
		}
		switch o.Kind {
		case sema.StructObj:
			c.literal(t, "", toWrite)
		case sema.EnumObj:
			if h.qualifier == "" && !h.untold {
				c.offer(c.short(o), toWrite, func(v *sema.Object) bool {
					return !slices.ContainsFunc(h.others, func(x string) bool { return x == "."+v.Spelled() || x == o.Name+"."+v.Spelled() })
				})
			}
		case sema.SumObj, sema.InterfaceObj:
			switch {
			case h.exact:
			case o.Kind == sema.SumObj:
				if all := w.MembersOf(o); len(all) > 0 {
					c.variants(t, all)
				} else {
					c.holding(w.Variants(o))
				}
			case o.Name == "IError" && o.Pkg == w.Builtin:
				c.form(KindFunction, "error('')", "error", "IError", toWrite, text("error('¦')"))
			default:
				all := c.implementers(o)
				if len(u.Args) > 0 { // those of Gen[int] are not all of Gen
					all = slices.DeleteFunc(slices.Clone(all), func(x sema.Type) bool { return !w.Fits(pkg, t, x) })
				}
				c.holding(all)
			}
		}
	}
}

// many is how many types something can hold before they are no hint of what to write.
const many = 8

// holding offers what values look like of the types that a sum type or an interface can hold.
func (c *completer) holding(types []sema.Type) {
	rank := toWrite
	if len(types) > many {
		rank = oneOfMany
	}
	for _, t := range types {
		switch u := c.in.World.Under(c.in.Pkg, t).(type) {
		case *sema.Named:
			c.literal(t, "", rank)
		case *sema.Pointer:
			c.literal(u.Elem, "&", rank)
		case *sema.Array, *sema.Map:
			c.empty(t, rank)
		}
	}
}

// variants offers those of the sum type t, which have names.
func (c *completer) variants(t sema.Type, all []*sema.Object) {
	typ, rank := c.pen(c.off).typ(t), toWrite
	if len(all) > many {
		rank = oneOfMany
	}
	for _, v := range all {
		c.form(KindEnumMember, typ+"."+v.Name, v.Name, "", rank, func(p *pen, d *draft) bool {
			d.add(p.typ(t) + "." + v.Spelled())
			if v.Type != sema.Void {
				d.add("(")
				d.stop("")
				d.add(")")
			}
			return typ != ""
		})
	}
}

// literal offers one of the struct t, with something before it.
func (c *completer) literal(t sema.Type, before string, rank int) {
	name := sema.NameOf(t)
	if _, ok := c.either(name, name); !ok && c.hope.qualifier != "" || c.hope.compared { // it takes longer to know more
		return
	}
	if o := c.in.World.DeclOf(c.in.Pkg, c.in.World.Under(c.in.Pkg, t)); o == nil || o.Kind != sema.StructObj || c.hope.exact && o.Name == "struct" {
		return // another struct without a name is of another type
	}
	if typ := c.pen(c.off).typ(t); typ != "" {
		c.form(KindStruct, before+typ+"{}", name, "struct", rank, func(p *pen, d *draft) bool {
			d.add(before)
			return p.literal(d, t, 0)
		})
	}
}

// empty offers a value of type t without anything in it.
func (c *completer) empty(t sema.Type, rank int) {
	if typ := c.pen(c.off).opened(t); typ != "" {
		c.form(KindVariable, typ+"}", sema.NameOf(t), "", rank, func(p *pen, d *draft) bool {
			d.add(p.opened(t))
			d.stop("")
			d.add("}")
			return true
		})
	}
}

// short returns the shelf of the values of an enum, as they are written where it is expected.
func (m *maker) short(enum *sema.Object) *shelf {
	type shortKey struct{ enum *sema.Object }
	return m.world.Keep(shortKey{enum}, func() any {
		var objs []*sema.Object
		for _, o := range m.world.MembersOf(enum) {
			if o.Kind == sema.EnumValueObj {
				objs = append(objs, o)
			}
		}
		return newShelf(listObjects(objs), func(i int) *Item {
			return &Item{Label: "." + objs[i].Spelled(), Kind: KindEnumMember, Detail: enum.Name, obj: objs[i]}
		})
	}).(*shelf)
}

// implementers lists the structs of the package that implement an interface.
func (m *maker) implementers(iface *sema.Object) []sema.Type {
	type implementersKey struct {
		from  *sema.Package
		iface *sema.Object
	}
	return m.world.Keep(implementersKey{m.from, iface}, func() any {
		var out []sema.Type
		if len(m.world.MembersOf(iface)) == 0 { // anything does
			return out
		}
		m.from.Types(func(o *sema.Object) {
			if o.Kind == sema.StructObj && o.Lang == "" && len(o.TypeParams()) == 0 && m.world.Implements(m.from, o, iface) {
				out = append(out, m.world.TypeOf(o))
			}
		})
		return out
	}).([]sema.Type)
}

// function writes one of type f, with names for its parameters and an empty value to return.
func (p *pen) function(d *draft, f *sema.Fn) bool {
	f = f.Shown()
	d.add("fn (")
	var names []string
	for i := range f.Params {
		x := &f.Params[i]
		typ := p.typ(x.Type)
		if typ == "" {
			return false
		}
		if i > 0 {
			d.add(", ")
		}
		name := x.Name
		if name == "" {
			name = called(x.Type)
		}
		for n, base := 2, name; slices.Contains(names, name) || p.reserves(name); n++ {
			name = base + strconv.Itoa(n)
		}
		names = append(names, name)
		if f.Variadic && i == len(f.Params)-1 {
			typ = "..." + typ
		}
		d.add(x.Prefix() + name + " " + typ)
	}
	d.add(") ")
	ret := f.Ret
	if ret == nil {
		return false
	}
	fails := false
	if ret != sema.Void {
		typ := p.typ(ret)
		if typ == "" {
			return false
		}
		d.add(typ + " ")
		if r, ok := ret.(*sema.Result); ok {
			ret, fails = r.Elem, true
		}
	}
	if o, ok := ret.(*sema.Option); ok && o.Elem == sema.Void {
		ret = sema.Void
	}
	if ret == sema.Void {
		d.add("{ ")
		d.stop("")
		d.add(" }")
		return true
	}
	values := p.returned(ret, false)
	if values == nil {
		if fails {
			d.add("{ return error('")
			d.stop("")
			d.add("') }")
		}
		return fails
	}
	d.add("{ return ")
	d.each(values)
	d.add(" }")
	return true
}

// called returns a name for a parameter of type t.
func called(t sema.Type) string {
	name := sema.NameOf(t)
	switch t := sema.Strip(t).(type) {
	case *sema.Basic:
		switch t {
		case sema.String:
			return "s"
		case sema.Bool:
			return "ok"
		case sema.Voidptr:
			return "ptr"
		}
		return "n"
	case *sema.Named:
		switch name {
		case "Context":
			return "ctx"
		case "IError":
			return "err"
		case "struct":
			return "value"
		}
		return snake(name)
	case *sema.Array, *sema.Fixed:
		return "list"
	case *sema.Map:
		return "items"
	}
	return "arg"
}

// snake writes the name of a type as V wants those of variables: http_request for HTTPRequest.
func snake(name string) string {
	upper := func(i int) bool { return i >= 0 && i < len(name) && name[i] >= 'A' && name[i] <= 'Z' }
	var b strings.Builder
	for i := range len(name) {
		if upper(i) && i > 0 && name[i-1] != '_' && (!upper(i-1) || i+1 < len(name) && !upper(i+1)) {
			b.WriteByte('_')
		}
		if upper(i) {
			b.WriteByte(name[i] | 0x20)
		} else {
			b.WriteByte(name[i])
		}
	}
	if len(name) == 1 {
		return b.String()
	}
	return strings.TrimLeft(b.String(), "_")
}
