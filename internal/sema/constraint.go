package sema

import (
	"maps"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file tells what the constraint of a type parameter, Named in fn f[T Named](x T), lets it
// be, and whether what a call or a type gives for it is one of those.

// limit is what a type parameter can be.
type limit struct {
	by    Type   // its constraint
	face  *Named // the interface to implement, nil if the constraint is something else
	types []Type // otherwise, each of the types that it can be
	// family is the struct that the constraint is. Those that embed it are as good, but they do
	// not have its operators.
	family *Named
	// endless is of a sum type that holds itself with ever bigger arguments, so that all of its
	// types cannot be told.
	endless bool
}

type limitsKey struct{ of *Object }

// limits returns what each type parameter of a declaration can be, nil for those without a
// constraint, and for all if there is none.
func (w *World) limits(o *Object) []*limit {
	_, ids := heading(o.Node)
	list := constraintsOf(o.Node)
	if len(list) == 0 {
		return nil
	}
	return w.Keep(limitsKey{o}, func() any {
		e := w.envOf(o)
		e.tparams = o.TypeParams()
		out := make([]*limit, len(ids))
		for _, x := range list {
			out[constrained(ids, x)] = e.limit(e.typ(x))
		}
		return out
	}).([]*limit)
}

// constraintsOf returns the constraints that a declaration has.
func constraintsOf(n syntax.Node) []syntax.Expr {
	switch d := n.(type) {
	case *syntax.StructDecl:
		return d.Constraints
	case *syntax.InterfaceDecl:
		return d.Constraints
	case *syntax.TypeDecl:
		return d.Constraints
	case *syntax.FnDecl:
		return d.Constraints
	}
	return nil
}

// constrained returns which of some type parameters x is the constraint of: the one before it.
func constrained(ids []*syntax.Ident, x syntax.Expr) int {
	i := slices.IndexFunc(ids, func(id *syntax.Ident) bool { return id.Pos() > x.Pos() })
	if i < 0 {
		i = len(ids)
	}
	return max(i-1, 0)
}

// limit returns what a type parameter with the constraint t can be, nil if t is not known.
func (e *env) limit(t Type) *limit {
	if t == nil {
		return nil
	}
	l := &limit{by: t}
	named, o := e.declOf(t)
	for range maxLevels {
		if o == nil || o.Kind != AliasObj {
			break
		}
		of := e.w.unaliased(e.pkg, named)
		inner, d := e.declOf(of)
		if d == nil || d.Kind != AliasObj && d.Kind != InterfaceObj && d.Kind != SumObj {
			break
		}
		named, o = inner, d
	}
	switch {
	case o != nil && o.Kind == InterfaceObj:
		l.face = named
	case o != nil && o.Kind == SumObj:
		l.gather(e, named, o, nil)
	default:
		l.types = []Type{t}
		if o != nil && o.Kind == StructObj {
			l.family = named
		}
	}
	if l.face == nil && len(l.types) == 0 && !l.endless { // it is still being written
		return nil
	}
	return l
}

// Allowed returns the types that a type parameter with the constraint t can be, nil if it can be
// any that implements an interface.
func (w *World) Allowed(pkg *Package, t Type) []Type {
	if l := (&env{w: w, pkg: pkg}).limit(t); l != nil && !l.endless {
		return l.types
	}
	return nil
}

// declOf returns the declaration of t, if it has one.
func (e *env) declOf(t Type) (*Named, *Object) {
	n, ok := t.(*Named)
	if !ok {
		return nil, nil
	}
	return n, e.w.decl(e.pkg, n)
}

// gather adds the variants of the sum type n, and those of the ones that are sum types in their
// place. open are the sum types that n is in.
func (l *limit) gather(e *env, n *Named, o *Object, open []*Named) {
	if slices.ContainsFunc(open, func(x *Named) bool { return same(x, n) }) {
		return
	}
	bigger, last := 0, n
	for _, x := range slices.Backward(open) {
		if x.Name == n.Name && samePackage(x.Pkg, n.Pkg) && x.size < last.size {
			bigger, last = bigger+1, x
		}
	}
	if bigger > 1 || len(open) > maxLevels {
		l.endless = true
		return
	}
	open = append(open, n)
	args := typeArgs(o.TypeParams(), n.Args)
	for _, v := range e.w.info(o).variants {
		v = subst(v, args)
		if inner, d := e.declOf(e.under(v)); d != nil && d.Kind == SumObj {
			l.gather(e, inner, d, open)
		} else if !slices.ContainsFunc(l.types, func(t Type) bool { return same(t, v) }) {
			l.types = append(l.types, v)
		}
	}
}

// with returns l where the type parameters that its constraint names are what m says.
func (l *limit) with(m map[string]Type) *limit {
	if l == nil || len(m) == 0 || !has(l.by, isParam) && !slices.ContainsFunc(l.types, func(t Type) bool { return has(t, isParam) }) {
		return l
	}
	out := *l
	out.by, out.types = subst(l.by, m), substAll(l.types, m)
	if l.face != nil {
		out.face, _ = subst(l.face, m).(*Named)
	}
	if l.family != nil {
		out.family, _ = subst(l.family, m).(*Named)
	}
	return &out
}

// only returns l for a type parameter that is known to be one of some types.
func (l *limit) only(types []Type) *limit {
	return &limit{by: l.by, types: types, family: l.family}
}

// same reports whether a and b are the same type for sure, as identical does not when there is
// something in them that is not known.
func same(a, b Type) bool { return identical(a, b) && Spell(a, bareNames{}) == Spell(b, bareNames{}) }

type bareNames struct{}

func (bareNames) Module(*Named) string { return "" }

// kin reports whether v, one of the types of l, is the struct that those which embed it can stand
// for.
func (l *limit) kin(v Type) bool { return l.family != nil && same(l.family, v) }

// accepts reports whether t can be what l limits. The answer is yes when it cannot be told.
func (c *checker) accepts(l *limit, t Type) bool {
	if l == nil || l.endless || !known(t) {
		return true
	}
	if l.face != nil {
		return c.fulfils(l.face, t)
	}
	return slices.ContainsFunc(l.types, func(v Type) bool { return c.includes(l, v, t) })
}

// includes reports whether t is v, one of the types of l, or one that v stands for.
func (c *checker) includes(l *limit, v, t Type) bool {
	if !known(v) || same(v, t) {
		return true
	}
	if n, o := c.iface(v); o != nil {
		return c.fulfils(n, t)
	}
	return l.kin(v) && c.embeds(t, v, true, map[*Object]bool{})
}

// fulfils reports whether t has all that the interface n asks for, with the types that it asks
// for. A value of an interface can be given with others, which V tells apart later.
func (c *checker) fulfils(n *Named, t Type) bool {
	o := c.w.decl(c.pkg, n)
	return o == nil || c.implements(n, o, t) && c.otherMethod(n, o, t) == ""
}

// otherMethod returns the name of a method that the interface n asks for and t has for arguments
// of other types.
func (c *checker) otherMethod(n *Named, o *Object, t Type) string {
	for _, want := range c.demands(n, o) {
		w, ok := want.Type.(*Fn)
		if !ok || !want.Method {
			continue
		}
		got, f := c.member(t, want.Name)
		g, _ := got.Type.(*Fn)
		if f != present || got.Obj == nil || g == nil || len(g.Params) != len(w.Params) {
			continue
		}
		for i := range w.Params {
			if c.takesOther(w.Params[i], g.Params[i]) {
				return want.Name
			}
		}
	}
	return ""
}

// refuse reports at n that t cannot be the type parameter called param, which l limits.
func (c *checker) refuse(n syntax.Node, param string, l *limit, t Type) {
	why := ""
	switch {
	case l.face != nil:
		face := c.fmt(l.by)
		o := c.w.decl(c.pkg, l.face)
		if name := c.missingMember(l.face, o, t, map[*Object]bool{}); name != "" {
			why = "`" + face + "` asks for `" + name + "`, which it does not have"
			if _, f := c.member(t, name); f == present {
				why = "its `" + name + "` is not the one that `" + face + "` asks for"
			}
		} else {
			why = "its `" + c.otherMethod(l.face, o, t) + "` is not the one that `" + face + "` asks for"
		}
	case l.family != nil && len(l.types) == 1:
		why = "it is not `" + c.fmt(l.by) + "`, nor does it embed it"
	default:
		why = "it is not in `" + c.fmt(l.by) + "`"
		if list := c.listed(l.types); list != c.fmt(l.by) {
			why += ", which is " + list
		}
	}
	c.limitf(n, "`"+c.fmt(t)+"` cannot be `"+param+"`: "+why)
}

// listed names some types, "" if there are too many.
func (c *checker) listed(types []Type) string {
	names := make([]string, len(types))
	for i, t := range types {
		names[i] = "`" + c.fmt(t) + "`"
	}
	return orList(names)
}

// orList joins some names as in a, b or c. If there are many, it is only the first ones.
func orList(names []string) string {
	switch n := len(names); {
	case n == 1:
		return names[0]
	case n > 6:
		return strings.Join(names[:5], ", ") + " or another one"
	}
	return strings.Join(names[:len(names)-1], ", ") + " or " + names[len(names)-1]
}

// limitf reports something about the constraints of type parameters, unless it has been said at n
// already.
func (c *checker) limitf(n syntax.Node, msg string) {
	if !c.asksLimits() {
		return
	}
	d := Diag{Span: syntax.Span{P: int32(n.Pos()), E: int32(n.End())}, Severity: Error, Code: "constraint", Msg: msg}
	if c.raw != nil {
		c.raw.told = append(c.raw.told, d)
	} else {
		c.tell(d)
	}
}

// asksLimits reports whether anybody would hear what is wrong with the constraints here.
func (c *checker) asksLimits() bool { return !c.silent() && !c.lax }

// allowed checks what is given for the type parameters of o: m has it by their names, and at says
// where each of them was given. of is how o is called.
func (c *checker) allowed(o *Object, m map[string]Type, at func(param string) syntax.Node) {
	limits := c.w.limits(o)
	if limits == nil || !c.asksLimits() {
		c.asks = c.asks || limits != nil
		return
	}
	for i, param := range o.TypeParams() {
		l, t := limits[i], m[param]
		if l == nil || t == nil {
			continue
		}
		if p, ok := t.(*TypeParam); ok {
			// V compares how they are written: what is not known yet keeps its name.
			said := maps.Clone(m)
			maps.DeleteFunc(said, func(_ string, t Type) bool { return t == nil })
			if l = l.with(said); !l.endless && slices.Contains(c.tparams, p.Name) {
				c.needs(at(param), o, p.Name, l, m)
			}
			continue
		}
		if has(l.by, func(t Type) bool { p, ok := t.(*TypeParam); return ok && m[p.Name] == nil }) {
			continue // V does not look at it if it names something that nothing tells
		}
		if l = l.with(m); !l.endless && !c.accepts(l, t) {
			c.refuse(at(param), param, l, t)
		}
	}
}

// needs reports at n that the type parameter p of the code around, which is given to o for one
// that need limits, can be something else than what need allows.
func (c *checker) needs(n syntax.Node, o *Object, p string, need *limit, m map[string]Type) {
	have := c.limits[p]
	why := ""
	if have == nil {
		why = "write `[" + p + " " + c.fmt(need.by) + "]`"
	} else if other := c.beyond(have, need); other == "" {
		return
	} else {
		why = other
	}
	what := "`" + o.Name + "`"
	if o.Kind.IsType() {
		var args []Type
		for _, name := range o.TypeParams() {
			args = append(args, m[name])
		}
		what = "`" + c.fmt(named(o, args)) + "`"
	}
	must := "be in"
	if need.face != nil {
		must = "implement"
	}
	c.limitf(n, what+" needs `"+p+"` to "+must+" `"+c.fmt(need.by)+"`: "+why)
}

// beyond tells what have allows and need does not, "" if there is nothing.
func (c *checker) beyond(have, need *limit) string {
	if have.endless {
		return ""
	}
	if have.face != nil {
		if need.face == nil {
			return "`" + c.fmt(have.by) + "` is not a set of types"
		}
		if len(have.face.Args) > 0 || len(need.face.Args) > 0 {
			if same(have.by, need.by) {
				return ""
			}
		} else if o := c.w.decl(c.pkg, need.face); o == nil || c.implements(need.face, o, have.face) {
			return ""
		}
		return "`" + c.fmt(have.by) + "` does not"
	}
	verb := "is not"
	if need.face != nil {
		verb = "does not"
	}
	for _, t := range have.types {
		if have.kin(t) && need.face == nil {
			if !slices.ContainsFunc(need.types, func(v Type) bool {
				n, o := c.iface(v)
				return o != nil && c.fulfils(n, t) || need.kin(v) && c.includes(need, v, t)
			}) {
				return "a struct that embeds `" + c.fmt(t) + "` " + verb
			}
		} else if !c.accepts(need, t) {
			return "`" + c.fmt(t) + "`, which `" + c.fmt(have.by) + "` allows, " + verb
		}
	}
	return ""
}

// fewArgs reports x, where the type t is written, if it does not give as many types as that asks for.
func (c *checker) fewArgs(x *syntax.Index, t Type) {
	n, ok := t.(*Named)
	if !ok || len(x.Args) == 0 || !c.ruled() { // only lifetimes
		return
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Lang != "" || o.Unsure || !o.Kind.IsType() {
		return
	}
	if c.info != nil && slices.ContainsFunc(c.info.diags, func(d Diag) bool { return d.Code == "type-parameter" && d.Span.Pos() == x.Pos() }) {
		return // the type of a receiver is read more than once
	}
	switch has := len(o.TypeParams()); {
	case has == 0:
		c.rule(x, Error, "type-parameter", "`"+o.Name+"` has no type parameters")
	case has != len(x.Args):
		c.rule(x, Error, "type-parameter", "`"+o.Name+"` has "+count(has, "type parameter")+", got "+count(len(x.Args), "type"))
	}
}

// allowedType checks the arguments that the type t, written at n, is given.
func (c *checker) allowedType(n syntax.Node, t Type) {
	if c == nil || !c.asksLimits() || c.loosely != nil && n == syntax.Node(c.loosely) {
		return
	}
	if named, o := c.declOf(t); o != nil && len(named.Args) > 0 && len(constraintsOf(o.Node)) > 0 {
		c.allowed(o, typeArgs(o.TypeParams(), named.Args), func(string) syntax.Node { return n })
	}
}

// fixedArgs reports, and tells whether it has, the type arguments of a call of the method o, m, that are not those of its
// receiver, args: in fn (b Box[T]) own[T]() the T is that of Box.
func (c *checker) fixedArgs(o *Object, args []Type, m map[string]Type, where map[string]syntax.Node) (bad bool) {
	d, ok := o.Node.(*syntax.FnDecl)
	if !ok {
		return false
	}
	of, fixed := c.w.envOf(o).fnEnv(d), map[string]Type{}
	for _, p := range o.TypeParams() {
		fixed[p] = nil
	}
	for i, x := range receiverArgs(d) {
		if i < len(args) {
			unify(of.typ(x), args[i], fixed)
		}
	}
	for _, p := range o.TypeParams() {
		if want, is := fixed[p], m[p]; known(want) && known(is) && !identical(want, is) {
			recv := deref(subst(of.typ(d.Receiver.Type), typeArgs(receiverParams(d), args)))
			c.errorf(where[p], "constraint", "`"+p+"` of `"+o.Name+"` is that of its receiver, `"+c.fmt(subst(recv, fixed))+"`: it is `"+c.fmt(want)+"`, not `"+c.fmt(is)+"`")
			bad = true
		}
	}
	return bad
}

// learn adds to m the type parameters of o that nothing tells but the constraint of another one:
// for [C Shelf[T], T Named], T is what the get of C returns.
func (c *checker) learn(o *Object, m map[string]Type) {
	limits := c.w.limits(o)
	if limits == nil {
		return
	}
	params := o.TypeParams()
	for range params {
		before := len(m)
		for i, l := range limits {
			t := settle(m[params[i]])
			if l == nil || t == nil || !has(l.by, func(t Type) bool { p, ok := t.(*TypeParam); return ok && m[p.Name] == nil }) {
				continue
			}
			if l.face != nil {
				c.implement(l.face, t, m)
			} else {
				unify(l.by, t, m)
			}
		}
		if len(m) == before {
			return
		}
	}
}

// receiverLimits returns what the type parameters of the receiver of d can be: what those of its
// type can.
func (c *checker) receiverLimits(d *syntax.FnDecl) map[string]*limit {
	ids := receiverIdents(d)
	if ids == nil {
		return nil
	}
	o := c.fnReceiver(d)
	if o == nil {
		return nil
	}
	limits, params := c.w.limits(o), o.TypeParams()
	if limits == nil || len(params) != len(ids) {
		return nil
	}
	own := map[string]Type{} // what this method calls each of them
	for i, id := range ids {
		if id != nil {
			own[params[i]] = &TypeParam{id.Name}
		}
	}
	out := map[string]*limit{}
	for i, id := range ids {
		if id != nil && limits[i] != nil {
			out[id.Name] = limits[i].with(own)
		}
	}
	return out
}

// fnReceiver returns the type that d is a method of.
func (c *checker) fnReceiver(d *syntax.FnDecl) *Object {
	x := d.Receiver.Type
	for {
		p, ok := x.(*syntax.PrefixType)
		if !ok {
			break
		}
		x = p.X
	}
	i, ok := x.(*syntax.Index)
	if !ok {
		return nil
	}
	by := *c.env
	by.c = nil
	_, o := c.declOf(by.typ(i.X))
	return o
}
