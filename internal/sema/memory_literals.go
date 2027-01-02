package sema

import (
	"maps"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of the references in what is written as a literal: they have no value by themselves.

// unsetReferences reports the references that the literal x of a struct n, which is o, leaves without a value. given has the names
// of the fields that it gives.
func (c *checker) unsetReferences(x *syntax.StructLit, n *Named, o *Object, given map[string]bool) {
	if x.Type == nil || len(n.Args) > 0 || !c.w.refers(o) || !c.plain() {
		return
	}
	c.withoutValue(x.Type, c.w.missing(o, given, nil, "", nil))
}

func (c *checker) withoutValue(at syntax.Node, paths []string) {
	if len(paths) == 0 {
		return
	}
	c.rule(at, Error, "reference-field", "`"+strings.Join(paths[:min(len(paths), 5)], "`, `")+"` must be given: a reference has no value of its own")
}

// refers reports whether a literal of the struct o that gives nothing lacks a reference.
func (w *World) refers(o *Object) bool {
	in := w.info(o)
	known := in.refers.Load()
	if known == 0 {
		known = 1
		if len(w.missing(o, nil, nil, "", nil)) > 0 {
			known = 2
		}
		in.refers.Store(known)
	}
	return known == 2
}

// missing adds to out the references of the struct o that have no value when those in given have one, and those of the
// structs in it. prefix is how the code gets to o.
func (w *World) missing(o *Object, given map[string]bool, inside []*Object, prefix string, out []string) []string {
	if o == nil || o.Kind != StructObj || o.Lang != "" || o.inline() || slices.Contains(inside, o) || len(inside) > 15 {
		return out
	}
	inside = append(slices.Clip(inside), o)
	in := w.info(o)
	below := given // what is given of the structs that the embedded ones have in turn
	for _, t := range in.embeds {
		if e, ok := t.(*Named); ok && given[e.Name] {
			below = maps.Clone(below)
			delete(below, e.Name)
		}
	}
	for _, t := range in.embeds {
		if n, ok := w.Under(o.Pkg, t).(*Named); ok {
			if e, ok := t.(*Named); !ok || !given[e.Name] {
				out = w.missing(w.decl(o.Pkg, n), below, inside, prefix, out)
			}
		}
	}
	for _, f := range in.fields {
		d, ok := f.Node.(*syntax.Field)
		if !ok || given[f.Name] || d.Default != nil || f.HasAttr("required") {
			continue
		}
		switch t := w.Under(o.Pkg, f.Type).(type) {
		case *Pointer:
			if w.Under(o.Pkg, t.Elem) != Void && !isShared(d.Type) {
				if name := prefix + f.Name; !slices.Contains(out, name) {
					out = append(out, name)
				}
			}
		case *Named:
			out = w.missing(w.decl(o.Pkg, t), nil, inside, prefix+f.Name+".", out)
		}
	}
	return out
}

// lacksElements reports a list of a fixed length, or with a `len`, whose elements have no value by themselves, and were given none.
func (c *checker) lacksElements(x *syntax.StructLit, t Type) {
	_, fixed := t.(*Fixed)
	long := fixed
	for _, f := range x.Fields {
		if f.Name == nil || f.Name.Name == "init" {
			return
		}
		long = long || f.Name.Name == "len"
	}
	if !long || !c.plainlyOrUnsafe() {
		return
	}
	c.unfitInside(x.Type, elemOf(t), "give each one a value with `init:`")
	list, written := x.Type.(*syntax.ArrayType)
	ofShared := written && isShared(list.Elem)
	if n, ok := c.under(elemOf(t)).(*Named); ok && !ofShared {
		if o := c.w.decl(c.pkg, n); o != nil && o.Kind == StructObj {
			if written { // V does not look into a type with a name
				c.elementsLack(x, o)
			}
			return
		}
	}
	if c.unsafe > 0 {
		return
	}
	what := c.valueless(elemOf(t), 0)
	if what == "" && ofShared {
		what = "a reference"
	}
	if what != "" {
		c.rule(x.Type, Error, "reference-field", what+" has no value of its own: give one with `init:`")
	}
}

// valueless tells what t is, or holds, if V has no value for it.
func (c *checker) valueless(t Type, depth int) string {
	if depth > 8 {
		return ""
	}
	switch u := c.under(t).(type) {
	case *Pointer:
		return "a reference"
	case *Fn:
		return "a function"
	case *Fixed:
		return c.valueless(u.Elem, depth+1)
	case *Map:
		if what := c.valueless(u.Key, depth+1); what != "" {
			return what
		}
		return c.valueless(u.Val, depth+1)
	case *Basic:
		if isRawPointer(u) || u == Voidptr {
			return "a reference"
		}
	case *Named:
		if o := c.w.decl(c.pkg, u); o != nil {
			switch o.Kind {
			case InterfaceObj:
				return "an interface"
			case SumObj:
				return "a sum type"
			}
		}
	}
	return ""
}

// firstVariant reports the empty literal x of the sum type o if what V makes of it, which is the first type of it, lacks
// a reference.
func (c *checker) firstVariant(x *syntax.StructLit, o *Object) {
	if len(x.Fields) > 0 || x.Type == nil || !c.plain() {
		return
	}
	in := c.w.info(o)
	if len(in.variants) == 0 {
		return
	}
	if n, ok := c.w.Under(o.Pkg, in.variants[0]).(*Named); ok && len(n.Args) == 0 {
		if s := c.w.decl(o.Pkg, n); s != nil && s.Kind == StructObj && c.w.refers(s) {
			c.withoutValue(x.Type, c.w.missing(s, nil, nil, "", nil))
		}
	}
}

// points reports whether a value of type t has references in it that the code here can get to.
func (c *checker) points(t Type, depth int) bool {
	if depth > 15 {
		return false
	}
	switch u := c.under(t).(type) {
	case *Pointer:
		return true
	case *Basic:
		return isRawPointer(u)
	case *Array:
		return c.points(u.Elem, depth+1)
	case *Fixed:
		return c.points(u.Elem, depth+1)
	case *Map:
		return c.points(u.Key, depth+1) || c.points(u.Val, depth+1)
	case *Named:
		o := c.w.decl(c.pkg, u)
		if o == nil || o.Kind != StructObj {
			return false
		}
		known, ok := c.pointing[o]
		if ok && len(u.Args) == 0 {
			return known
		}
		if c.pointing == nil {
			c.pointing = map[*Object]bool{}
		}
		c.pointing[o] = false // while its own fields are looked at
		in, args := c.w.info(o), typeArgs(o.TypeParams(), u.Args)
		has := slices.ContainsFunc(in.fields, func(f *Object) bool {
			return (f.Pub || o.Pkg == c.pkg || o.Lang != "") && c.points(subst(f.Type, args), depth+1)
		}) || slices.ContainsFunc(in.embeds, func(t Type) bool { return c.points(subst(t, args), depth+1) })
		c.pointing[o] = has
		return has
	}
	return false
}

// severalOf reports the literal x of the union o if it gives a value to more than one of its fields.
func (c *checker) severalOf(x *syntax.StructLit, o *Object, count int) {
	if count < 2 || o.Lang != "" || x.Type == nil || !c.plainlyOrUnsafe() {
		return
	}
	const one = "the fields of a union share their memory: give only one of them"
	if o.union() {
		c.rule(x.Type, Error, "count", one)
		return
	}
	for _, t := range c.w.info(o).embeds {
		n, ok := c.w.Under(o.Pkg, t).(*Named)
		if !ok {
			continue
		}
		if u := c.w.decl(o.Pkg, n); u != nil && u.Lang == "" && u.union() {
			both := 0
			for _, f := range x.Fields {
				if f.Name == nil {
					continue
				}
				if _, has := c.find(n, Plain(f.Name.Name), false); has == present {
					both++
				}
			}
			if both > 1 {
				c.rule(x.Type, Error, "count", one)
				return
			}
		}
	}
}

// uncopied reports x, a variable of type t that is copied, if its struct is `@[nocopy]`. done tells what is done with it.
func (c *checker) uncopied(x syntax.Expr, t Type, done string) {
	id, ok := x.(*syntax.Ident)
	if !ok {
		return
	}
	n, ok := t.(*Named)
	if !ok || !c.plainlyOrUnsafe() {
		return
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != StructObj || !o.HasAttr("nocopy") {
		return
	}
	if v, _ := c.local(Plain(id.Name)); v != nil && v.Refers() {
		return
	}
	c.rule(x, Error, "copy", "`"+o.Name+"` is `@[nocopy]`, so it cannot be "+done+": use a reference")
}

// uncopiedField reports x, what a field of type t is given, if its struct is `@[nocopy]` and it is not a new one.
func (c *checker) uncopiedField(x syntax.Expr, t Type) {
	if o := c.structOf(t); o == nil || !o.HasAttr("nocopy") || !c.plainlyOrUnsafe() || c.makesNew(x) {
		return
	}
	c.rule(x, Error, "copy", "`"+c.fmt(t)+"` is `@[nocopy]`, so a field only takes a new one, written here: use a reference")
}

// makesNew reports whether x is a struct written there, or a call of a function that only returns one.
func (c *checker) makesNew(x syntax.Expr) bool {
	switch x := bare(x).(type) {
	case *syntax.StructLit:
		return true
	case *syntax.Call:
		id, ok := x.Fn.(*syntax.Ident)
		if !ok {
			return false
		}
		o := c.lookupQuiet(Plain(id.Name))
		if o == nil || o.Kind != FnObj {
			return false
		}
		d, ok := o.Node.(*syntax.FnDecl)
		if !ok || !c.isHere(o) { // what is in a function of another file can change, and nothing is told here
			return ok
		}
		if d.Body == nil || len(d.Body.Stmts) != 1 {
			return false
		}
		r, ok := d.Body.Stmts[0].(*syntax.Return)
		return ok && len(r.Results) == 1 && isA[*syntax.StructLit](bare(r.Results[0]))
	}
	return false
}

// castsText reports the cast x of a string to a pointer of type to.
func (c *checker) castsText(x *syntax.Call, to Type) {
	c.rule(x, Error, "cast", "a string cannot be cast to `"+c.fmt(to)+"`: what it has is in its field `str`")
}

// mixesReferences reports e, an element of type t of a list, if one, the first, of type first, is a reference and it is not, or
// the other way around.
func (c *checker) mixesReferences(one, e syntax.Expr, first, t Type) bool {
	if !known(first) || !known(t) || !c.plainlyOrUnsafe() || c.casts > 0 && c.isSum(deref(t)) && c.isCast(e) {
		return false
	}
	p, far := first.(*Pointer)
	q, farToo := t.(*Pointer)
	if far && !farToo && identical(p.Elem, t) {
		if c.interfaceOf(t) != nil {
			if f := c.forkOf(e); isA[*syntax.Match](bare(e)) && (c.lendsInAll(e) || f != nil && (f.lentFirst || f.refs+f.lent > 0 && f.values > f.lent)) {
				c.errorf(e, "mismatch", "this array holds `"+c.fmt(first)+"`, not `"+c.fmt(t)+"`")
				return true
			}
			return c.turnsInto(e, first, t, "element")
		}
		if c.refersInAll(e) {
			return true // V gives what the variables refer to
		}
		if v := c.variable(e); isA[*syntax.Unsafe](bare(e)) || v != nil && v.Refers() && !v.captured && !c.isHeld(e) && !c.isHeld(one) { // V only takes those of a loop
			c.errorf(e, "mismatch", "this array holds `"+c.fmt(first)+"`, not `"+c.fmt(t)+"`")
			return true
		}
	}
	if farToo && !far && identical(first, q.Elem) && c.foreignSum(first) { // V takes the value of each
		return false
	}
	a, b := c.under(first), c.under(t)
	v := c.variable(one)
	turned := farToo && !far && identical(first, q.Elem) && c.interfaceOf(first) == nil && (c.turning(one) != nil || v != nil && v.Refers())
	switch {
	case turned:
	case first == Voidptr && t != Voidptr && b == Voidptr: // type Aa = voidptr
	case far && !farToo && identical(first, b): // type Aa = &char
	case far && !farToo && (isNumber(b) || identical(p.Elem, t)), (first == Voidptr || first == Nil) && isValue(b):
	case farther(first, t):
	case farToo && !far && (isNumber(a) && first != Voidptr || identical(first, q.Elem) && c.interfaceOf(first) == nil):
	default:
		return false
	}
	if (c.referring(e) || c.isHeld(one)) && !turned { // V takes what it refers to
		return false
	}
	c.errorf(e, "mismatch", "this array holds `"+c.fmt(settle(first))+"`, not `"+c.fmt(settle(t))+"`")
	return true
}

// mixedBranches reports e, an `if` in a list that begins with the reference first, if V takes one of its branches and they are not all
// references.
func (c *checker) mixedBranches(e syntax.Expr, first Type) bool {
	p, far := first.(*Pointer)
	if !far || !known(first) || !c.plainlyOrUnsafe() || c.taken(e) == nil || c.interfaceOf(p.Elem) != nil {
		return false
	}
	if f := c.forkOf(e); f == nil || f.refs == 0 || f.values == 0 {
		return false
	}
	c.errorf(e, "mismatch", "this array holds `"+c.fmt(first)+"`, and not every branch of this gives one")
	return true
}

// refersInAll reports whether V takes the references that the branches of x give, which are variables. Those of an `if` can be of
// any kind, or begin with that of a `for mut` if the values are not plain, and those of a `match` are of a `for mut`.
func (c *checker) refersInAll(x syntax.Expr) bool {
	if of, isIf := bare(x).(*syntax.If); isIf && c.turning(lastOf(of.Branches[0].Body)) != nil {
		return true
	}
	return c.eachGives(x, func(v *Object) bool { return v.turns && v.Refers() })
}

// lendsInAll reports whether every branch of x gives a parameter that is `mut`.
func (c *checker) lendsInAll(x syntax.Expr) bool {
	return c.eachGives(x, func(v *Object) bool { return !v.turns && v.Refers() })
}

// eachGives reports whether every branch of x, an `if` or a `match`, gives a variable that is one of those that is tells.
func (c *checker) eachGives(x syntax.Expr, is func(*Object) bool) bool {
	var blocks []*syntax.Block
	switch x := bare(x).(type) {
	case *syntax.If:
		for _, b := range x.Branches {
			blocks = append(blocks, b.Body)
		}
	case *syntax.Match:
		for _, b := range x.Branches {
			blocks = append(blocks, b.Body)
		}
	}
	return len(blocks) > 0 && !slices.ContainsFunc(blocks, func(b *syntax.Block) bool {
		v := c.variable(lastOf(b))
		return v == nil || !is(v)
	})
}

// lastOf is the value that b gives, nil if it ends in something else.
func lastOf(b *syntax.Block) syntax.Expr {
	if b == nil || len(b.Stmts) == 0 {
		return nil
	}
	s, ok := b.Stmts[len(b.Stmts)-1].(*syntax.ExprStmt)
	if !ok {
		return nil
	}
	return s.X
}

// turning returns the variable of a `for mut` that x is, nil if it is none.
func (c *checker) turning(x syntax.Expr) *Object {
	if v := c.variable(x); v != nil && v.turns && v.ref {
		return v
	}
	return nil
}

// turnsInto reports x, the variable of a `for mut` over interfaces, if a reference to one is expected: V gives the
// value itself there, and it does not compile.
func (c *checker) turnsInto(x syntax.Expr, to, from Type, what string) bool {
	if isA[*syntax.Unsafe](bare(x)) || !c.givesTurned(x, to, from) {
		return false
	}
	c.errorf(x, "mismatch", what+": expected `"+c.fmt(to)+"`, not `"+c.fmt(from)+"`")
	return true
}

// unsafelyTurns is turnsInto for an x that is in an `unsafe` block, where V makes the reference if it is without one and it is
// not for an option.
func (c *checker) unsafelyTurns(x syntax.Expr, to, from Type, what string) bool {
	if !isA[*syntax.Unsafe](bare(x)) && !isOption(c.under(to)) || !c.givesTurned(x, to, from) {
		return false
	}
	c.errorf(x, "mismatch", what+": expected `"+c.fmt(to)+"`, not `"+c.fmt(from)+"`")
	return true
}

// givesTurned reports whether x is the variable of a `for mut` over interfaces, and to is a reference to one.
func (c *checker) givesTurned(x syntax.Expr, to, from Type) bool {
	to, _ = unwrap(c.under(to))
	p, ok := c.under(to).(*Pointer)
	return ok && known(from) && c.turning(x) != nil && c.interfaceOf(p.Elem) != nil && identical(p.Elem, from) && c.plainlyOrUnsafe()
}

// refersHere reports whether x is a variable that is a reference although its type does not say it.
func (c *checker) refersHere(x syntax.Expr) bool {
	v := c.variable(x)
	return v != nil && v.Refers()
}

// notFar reports x, of type t, that goes into a list of elem, if those are references and it is a value. V makes no reference of it.
func (c *checker) notFar(x syntax.Expr, elem, t Type, list *Array) bool {
	if elem == nil || !isAddress(c.under(elem)) || !known(t) || !c.plainlyOrUnsafe() {
		return false
	}
	if c.referring(x) || c.refersToSum(elem, t) != nil {
		return false
	}
	if blocks := blocksOf(bare(x)); len(blocks) > 0 { // V has a reference to what an interface is known to hold
		if e := lastOf(blocks[0]); e != nil && !follows(e) {
			if _, ok := c.kept[bare(e)]; ok {
				return false
			}
		}
	}
	p, ok := c.under(elem).(*Pointer)
	given := t
	if l, isLit := bare(x).(*syntax.ArrayLit); isLit && !l.Fixed && len(l.Elems) > 0 { // the elements of a list go in one by one
		if c.referring(l.Elems[0]) {
			return false
		}
		if one := c.info.typeOf(l.Elems[0]); ok && known(one) && identical(p.Elem, one) {
			given = one
		}
	}
	switch u := c.under(given).(type) {
	case *Basic:
		if !isNumber(u) && u != String && u != Bool || isNumber(u) && (isZeroValue(unwrapUnsafe(x)) || ok && identical(p.Elem, Voidptr)) {
			return false
		}
	case *Named:
		if ok && c.interfaceOf(p.Elem) != nil || c.interfaceOf(given) != nil {
			return false
		}
	case *Map, *Chan, *Array, *Fixed:
		if !ok || !identical(p.Elem, given) {
			return false
		}
	case *Fn:
		if !ok || !isA[*Fn](c.under(p.Elem)) || isA[*syntax.FnLit](bare(x)) {
			return false
		}
	default:
		return false
	}
	c.errorf(x, "mismatch", "cannot append `"+c.fmt(settle(t))+"` to `"+c.fmt(list)+"`: it holds references")
	return true
}

// notAddress reports e, an element of type t of a list of `voidptr`, if it is something else. V makes no reference of it.
func (c *checker) notAddress(e syntax.Expr, t Type) bool {
	if !known(t) || !isValue(c.under(t)) || !c.plainlyOrUnsafe() || c.isHeld(e) {
		return false
	}
	c.errorf(e, "mismatch", "this array holds `voidptr`, not `"+c.fmt(settle(t))+"`")
	return true
}

// placeless is notAddress for x, a value of a map, where V takes functions and 0.
func (c *checker) placeless(x syntax.Expr, t Type) bool {
	u := c.under(t)
	if _, isFn := u.(*Fn); isFn || !known(t) || !isValue(u) || isNumber(u) && isZeroValue(unwrapUnsafe(x)) || !c.plainlyOrUnsafe() || c.referring(x) {
		return false
	}
	c.errorf(x, "mismatch", "value: expected `voidptr`, not `"+c.fmt(settle(t))+"`")
	return true
}

// referring reports whether V makes a reference of x, whose type is that of a value, without `&`.
func (c *checker) referring(x syntax.Expr) bool {
	v := c.variable(x)
	return v != nil && v.Refers() || c.isHeld(x)
}

// isHeld reports whether V has a reference to x: it is the variable of a loop that changes a list, or what an interface is known
// to hold. So is what `dump` gives back.
func (c *checker) isHeld(x syntax.Expr) bool {
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
			continue
		case *syntax.Unsafe:
			if in := unwrapUnsafe(y); in != x {
				x = in
				continue
			}
		case *syntax.Builtin:
			if y.Kind == syntax.KwDump && len(y.Args) == 1 {
				x = y.Args[0]
				continue
			}
		case *syntax.Ident:
			if v, _ := c.local(Plain(y.Name)); v != nil && v.ref {
				return true
			}
		case *syntax.If, *syntax.Match:
			return c.casts > 0
		case *syntax.Unary:
			if y.Op == syntax.Star {
				return false
			}
		}
		return c.heldStruct(x)
	}
}

// isValue reports whether t is the type of something that is not a reference, nor nothing.
func isValue(t Type) bool {
	switch t := t.(type) {
	case *Basic:
		return isNumber(t) || t == String || t == Bool
	case *Named, *Array, *Fixed, *Map, *Chan, *Fn:
		return true
	}
	return false
}

func isFar(t Type) bool { _, ok := t.(*Pointer); return ok }

// assignsGeneric reports x, the value of a variable, if it is a function with type parameters.
func (c *checker) assignsGeneric(x syntax.Expr) {
	if l, ok := x.(*syntax.FnLit); ok && len(l.TypeParams) > 0 && c.plainlyOrUnsafe() {
		c.rule(syntax.Span{P: int32(l.Pos()), E: int32(l.Pos() + len("fn"))}, Error, "generic", "a variable cannot hold a function with type parameters: declare it with a name")
	}
}

// genericCapture reports the first thing that the closure x captures whose type depends on a type parameter of the function around
// it, if x has none of its own. captures has what it captures.
func (c *checker) genericCapture(x *syntax.FnLit, captures []*Object) {
	if len(c.tparams) == 0 || len(x.TypeParams) > 0 {
		return
	}
	for i, o := range captures {
		if o == nil || o.Kind != ParamObj { // V does not look at other variables
			continue
		}
		p, ok := o.Node.(*syntax.Param)
		if !ok {
			continue
		}
		if t, many := p.Type.(*syntax.PrefixType); many && t.Op == syntax.Ellipsis {
			continue
		}
		name := ""
		has(o.Type, func(t Type) bool {
			if tp, ok := t.(*TypeParam); ok {
				name = tp.Name
			}
			return name != ""
		})
		if name != "" {
			c.rule(x.Captures[i].Name, Error, "generic", "the type of `"+o.Name+"` depends on `"+name+"`, so the closure needs it too: `fn [...] ["+name+"] (...)`")
			return
		}
	}
}

// storesReference reports the value r, of type rt, of *p = r, if it is a reference to what p refers to.
func (c *checker) storesReference(l, r syntax.Expr, lt, rt Type) bool {
	star, ok := bare(l).(*syntax.Unary)
	if !ok || star.Op != syntax.Star || !known(lt) || isAddress(c.under(lt)) || isOption(lt) || !c.plainlyOrUnsafe() {
		return false
	}
	if p, ok := rt.(*Pointer); !ok || !known(p) || c.opaque(p) {
		return false
	}
	if _, isText := bare(r).(*syntax.StringLit); isText { // c'a'
		return false
	}
	if v := c.variable(r); v != nil && v.Refers() {
		return false
	}
	what := "`*" + c.text(r) + "`"
	if u, ok := bare(r).(*syntax.Unary); ok && u.Op == syntax.Amp {
		what = "`" + c.text(u.X) + "`"
	}
	c.rule(r, Error, "mismatch", "this is a reference, and `"+c.text(l)+"` takes the value: use "+what)
	return true
}

// defaults reports x, of type got, the value that the field o of type t has if none is given, if it is a reference and the
// field is none, or if all would share the same map.
func (c *checker) defaults(x syntax.Expr, o *Object, t, got Type) {
	if o == nil || !known(t) || !c.plainlyOrUnsafe() {
		return
	}
	u := c.under(t)
	if null(unwrapUnsafe(x)) == "nil" {
		if isA[*Fn](u) && !isNil(x) && !isA[*syntax.Unsafe](bare(x)) {
			c.rule(x, Error, "mismatch", "field default: V does not take `"+c.text(x)+"` for a function: write `unsafe { nil }`")
			return
		}
		if c.interfaceOf(t) != nil && !isAddress(u) {
			c.rule(x, Error, "mismatch", "the field is no reference, so it cannot be `nil`: make it an option, `?"+c.fmt(t)+"`")
		}
		return
	}
	if opt, ok := u.(*Option); ok && isA[*Pointer](c.under(opt.Elem)) && c.under(got) == Voidptr {
		c.rule(x, Error, "mismatch", "field default: expected `"+c.fmt(t)+"`, not `"+c.fmt(got)+"`: use `none`, or convert it, as in `unsafe { "+c.fmt(opt.Elem)+"(...) }`")
		return
	}
	if isA[*Fn](u) && c.fnAddress(x) {
		c.rule(x, Error, "mismatch", "field default: expected `"+c.fmt(t)+"`, not `"+c.fmt(got)+"`: give the function without the `&`")
		return
	}
	if p, ok := got.(*Pointer); ok && known(p.Elem) && !isAddress(u) && c.interfaceOf(t) == nil {
		if opt, ok := u.(*Option); ok && isAddress(c.under(opt.Elem)) {
			c.rule(x, Error, "mismatch", "a reference alone is no value for the option of a field: write `"+c.fmt(t)+"("+c.text(x)+")`")
		} else if _, isFn := u.(*Fn); !isFn {
			c.rule(x, Error, "mismatch", "the field is no reference, and its value is one: declare it as `"+c.fmt(got)+"`, or give it the value")
		}
		return
	}
	if _, ok := u.(*Map); ok && o.Mut {
		c.holdsConstant(x, o)
	}
}

// noAddressByDefault reports x, the value of a field whose type t is a reference if none is given, when it is
// a value that is in no variable. V looks at it in generic structs too, and asks it of interfaces, for which
// it makes the reference everywhere else.
func (c *checker) noAddressByDefault(x syntax.Expr, t, got Type) bool {
	p, ok := c.under(t).(*Pointer)
	if !ok || len(c.tparams) == 0 && c.interfaceOf(p.Elem) == nil || c.silent() || c.unit.File.Translated {
		return false
	}
	if how := null(x); how != "" && len(c.tparams) > 0 {
		if c.unsafe > 0 || c.inC() {
			return false
		}
		c.noNull(x, how)
		return true
	}
	sum := c.isSum(p.Elem) // V makes none for it
	switch y := bare(x).(type) {
	case *syntax.StructLit, *syntax.Ident, *syntax.Selector:
	case *syntax.If, *syntax.Match:
		if !sum {
			return false
		}
	case *syntax.Call:
		if !c.isType(y.Fn) {
			if !sum {
				return false
			}
			break
		}
		if at, ok := y.Fn.(*syntax.PrefixType); ok && len(c.tparams) > 0 && at.Op == syntax.Amp && isA[*syntax.Index](at.X) && len(y.Args) == 1 {
			if from := c.info.typeOf(y.Args[0].X); Known(from, c.tparams...) && !isAddress(c.under(from)) && !isNumber(c.under(from)) {
				c.rule(x, Error, "address", "a cast to a generic struct has no address: write `&` before the value")
				return true
			}
		}
	default:
		return false
	}
	if !Known(got, c.tparams...) || isAddress(c.under(got)) || isParam(got) || isFn(c.under(got)) || isA[*Option](got) || isA[*Result](got) {
		return false
	}
	c.rule(x, Error, "mismatch", "field default: expected `"+c.fmt(t)+"`, not `"+c.fmt(settle(got))+"`")
	return true
}

// unfitDefault reports x, which makes an n without its field f, if the value that the field has by itself is for other types
// than the ones in args. V says nothing, and the C that it writes does not compile.
func (c *checker) unfitDefault(x *syntax.StructLit, n *Named, f *Object, args map[string]Type) {
	if c.given == nil && !c.plainlyOrUnsafe() {
		return
	}
	if d, t := c.unfit(f, args, 0); d != nil {
		field := f.Name
		if f != d {
			field = d.Name + "` of its `" + f.Name
		}
		c.errorf(x.Type, "mismatch", "field `"+field+"` of `"+c.fmt(n)+"` begins as `"+d.byDefault()+"`, which is no `"+c.fmt(t)+"`: give it a value here")
	}
}

// unfitInside is unfitDefault for x, which makes a t, or several, as `[2]Foo[int]{}` and `$zero(Foo[int])` do. how tells what
// to do.
func (c *checker) unfitInside(x syntax.Node, t Type, how string) {
	if c.given == nil && !c.plainlyOrUnsafe() {
		return
	}
	if d, is := c.unfitIn(t, 0); d != nil {
		c.errorf(x, "mismatch", "field `"+d.Name+"` of `"+c.fmt(t)+"` begins as `"+d.byDefault()+"`, which is no `"+c.fmt(is)+"`: "+how)
	}
}

// byDefault is how the value that the field o has by itself is written.
func (o *Object) byDefault() string {
	by := o.Node.(*syntax.Field).Default
	return o.Unit.File.Src[by.Pos():by.End()]
}

// unfit returns the field whose own value does not fit the type that it is given by args, if f is that field or has it inside.
func (c *checker) unfit(f *Object, args map[string]Type, depth int) (*Object, Type) {
	d, ok := f.Node.(*syntax.Field)
	if !ok || f.Unit == nil || depth > 4 {
		return nil, nil
	}
	t := subst(f.Type, args)
	if d.Default != nil {
		if len(args) > 0 && known(t) && c.unfitValue(f, f.Type, t, d.Default) {
			return f, t
		}
		return nil, nil
	}
	return c.unfitIn(t, depth+1)
}

// unfitIn is unfit for the fields of t, a generic struct with its types, or an array of them.
func (c *checker) unfitIn(t Type, depth int) (*Object, Type) {
	if list, ok := t.(*Fixed); ok {
		return c.unfitIn(list.Elem, depth+1)
	}
	n, ok := t.(*Named)
	if !ok || len(n.Args) == 0 || !known(n) || depth > 5 {
		return nil, nil
	}
	o := c.structOf(n)
	if o == nil || o.Lang != "" {
		return nil, nil
	}
	in, info := typeArgs(o.TypeParams(), n.Args), c.w.info(o)
	for _, f := range info.fields {
		if bad, t := c.unfit(f, in, depth); bad != nil {
			return bad, t
		}
	}
	for _, e := range info.embeds {
		if bad, t := c.unfitIn(subst(e, in), depth+1); bad != nil {
			return bad, t
		}
	}
	return nil, nil
}

// unfitValue reports whether v, which the field f, declared as a p, has by itself, is for other types than t, the one that p is here.
func (c *checker) unfitValue(f *Object, p, t Type, v syntax.Expr) bool {
	v = bare(v)
	if !isParam(p) {
		switch p := p.(type) {
		case *Option:
			to, ok := t.(*Option)
			if l, isWord := v.(*syntax.Lit); isWord && l.Kind == syntax.KwNone {
				return false
			}
			return ok && c.unfitValue(f, p.Elem, to.Elem, v)
		case *Array:
			to, ok := t.(*Array)
			l, isList := v.(*syntax.ArrayLit)
			return ok && isList && slices.ContainsFunc(l.Elems, func(e syntax.Expr) bool { return c.unfitValue(f, p.Elem, to.Elem, e) })
		case *Fixed:
			to, ok := t.(*Fixed)
			l, isList := v.(*syntax.ArrayLit)
			return ok && isList && slices.ContainsFunc(l.Elems, func(e syntax.Expr) bool { return c.unfitValue(f, p.Elem, to.Elem, e) })
		case *Map:
			to, ok := t.(*Map)
			m, isMap := v.(*syntax.MapLit)
			return ok && isMap && (slices.ContainsFunc(m.Keys, func(e syntax.Expr) bool { return c.unfitValue(f, p.Key, to.Key, e) }) ||
				slices.ContainsFunc(m.Vals, func(e syntax.Expr) bool { return c.unfitValue(f, p.Val, to.Val, e) }))
		}
		return false
	}
	inner, _ := unwrap(t)
	u := c.under(inner)
	number := isNumber(u) || u == Bool || c.enumOf(u) != nil
	// The zero of what V takes for another type is the zero of the others too, but not of the sum types: it is none of theirs.
	zeroed := u == String || isA[*Array](u) || c.isStruct(u) || isAddress(u)
	switch v := v.(type) {
	case *syntax.StringLit:
		return u == Voidptr || !c.assignable(t, String)
	case *syntax.MapLit:
		if len(v.Keys)+len(v.Spread) > 0 {
			return c.unfitMade(f, t, v)
		}
		return !isA[*Map](u)
	case *syntax.ArrayLit, *syntax.StructLit, *syntax.Selector:
		return c.unfitMade(f, t, v)
	case *syntax.Lit:
		of, zero := Type(Bool), v.Kind == syntax.KwFalse
		switch v.Kind {
		case syntax.KwNone:
			return !isOption(c.option(t)) && !c.isError(t)
		case syntax.Number:
			of, zero = IntLit, strings.Trim(v.Text, "0._") == ""
			if strings.Contains(v.Text, ".") {
				of = FloatLit
			} else if isAddress(u) && u != Voidptr {
				return !zero
			}
		case syntax.Rune:
			of = Rune
		case syntax.KwTrue, syntax.KwFalse:
		default:
			return false
		}
		switch {
		case zero && zeroed:
			return false
		case u == Voidptr:
			return of == FloatLit
		}
		return !number && !c.assignable(t, of)
	case *syntax.Call: // T(0)
		to, ok := v.Fn.(*syntax.Ident)
		if !ok || to.Name != p.(*TypeParam).Name || len(v.Args) != 1 || !isNumeral(v.Args[0].X) {
			return false
		}
		return u == String || isA[*Array](u) || isA[*Map](u) || isA[*Fixed](u) || c.isStruct(u)
	}
	return false
}

// unfitMade is unfitValue for a v that says itself what it is, as `[1]` or `Foo{}`.
func (c *checker) unfitMade(f *Object, t Type, v syntax.Expr) bool {
	of := settle(c.w.envOf(f).quiet().expr(v, nil))
	to, wrapped := unwrap(t)
	u := c.under(to)
	if !known(of) {
		return false
	}
	number := isNumber(u) || u == Bool
	if c.enumOf(c.under(of)) != nil && (number || u == Voidptr || c.enumOf(u) != nil) {
		return false
	}
	if s, ok := v.(*syntax.StructLit); ok && len(s.Fields) == 0 && !wrapped && (number && u != Rune && u != Char || isA[*Fixed](u)) { // all of it is 0
		return false
	}
	if u == Voidptr {
		return !isAddress(c.under(of))
	}
	if p := pointed(u); p != nil && identical(p, of) {
		return false
	}
	if list, ok := of.(*Array); ok {
		if fixed, isFixed := u.(*Fixed); isFixed {
			return !c.assignable(fixed.Elem, list.Elem)
		}
	}
	return !c.assignable(t, of)
}

// noneByDefault reports x, a `none` that is the value of a field of type t if none is given, if that is no option.
// V says nothing, and it does not compile.
func (c *checker) noneByDefault(x syntax.Expr, t Type) {
	if !known(t) || isParam(t) || t == None || !c.plainlyOrUnsafe() {
		return
	}
	if _, wrapped := unwrap(c.option(t)); wrapped || c.isError(t) {
		return
	}
	c.errorf(x, "mismatch", "field default: `none` is only a value for an option: declare the field as `?"+c.fmt(t)+"`")
}

// recastFunction is recast for the functions of type to, or for the options of them if wrapped.
func (c *checker) recastFunction(x *syntax.Call, to *Fn, from Type, wrapped bool) {
	switch f := c.under(from).(type) {
	case *Basic:
		if f == String && c.plainlyOrUnsafe() {
			c.rule(x, Error, "cast", "a string is no function")
		}
	case *Fn:
		if f.by != nil {
			f = f.by
		}
		if !c.safely() {
			return
		}
		if _, short := bare(x.Args[0].X).(*syntax.Lambda); short && wrapped { // V knows
			return
		} else if short && len(f.Params) > 0 {
			c.rule(x, Error, "unsafe", "V does not know what a function written like this takes: cast it in an `unsafe` block")
		} else if c.otherSignature(to, f, 0) {
			c.rule(x, Error, "unsafe", "`"+c.fmt(f)+"` cannot be cast to `"+c.fmt(to)+"` outside `unsafe`")
		}
	}
}

// unwrapUnsafe returns the value of x, if that is an `unsafe` block with nothing else, and if not x.
func unwrapUnsafe(x syntax.Expr) syntax.Expr {
	if u, ok := bare(x).(*syntax.Unsafe); ok && len(u.Body.Stmts) == 1 {
		if s, ok := u.Body.Stmts[0].(*syntax.ExprStmt); ok {
			return s.X
		}
	}
	return x
}

// unsafeNone reports x if it is `unsafe { none }`, which V takes for no value.
func (c *checker) unsafeNone(x syntax.Expr) {
	u, ok := x.(*syntax.Unsafe)
	if !ok || !c.plainlyOrUnsafe() {
		return
	}
	if l, ok := unwrapUnsafe(u).(*syntax.Lit); ok && l.Kind == syntax.KwNone {
		c.rule(x, Error, "option", "`none` cannot be in an `unsafe` block: leave the block out")
	}
}

// recast reports the cast x of a value of type from to another type of functions or of lists, where that is no conversion.
func (c *checker) recast(x *syntax.Call, to, from Type) {
	if c.isSum(to) && c.lambdaFor(x.Args[0].X, to, "element") {
		return
	}
	if p, ok := to.(*Pointer); ok && isA[*Map](p.Elem) && isA[*Map](c.under(pointed(c.under(from)))) && c.plainlyOrUnsafe() {
		c.rule(x, Error, "cast", "V casts nothing to a reference of a map: `"+c.text(x.Args[0].X)+"` is one already")
		return
	}
	if _, ok := c.under(from).(*Fixed); ok && isAddress(c.under(to)) && c.safely() {
		if p, ok := c.under(to).(*Pointer); ok && (c.isSum(p.Elem) || c.interfaceOf(p.Elem) != nil) || c.isHeld(x.Args[0].X) {
			return // it makes one that holds the array, or there is a reference already
		}
		c.rule(x, Warning, "cast", "an array of a fixed length is no pointer: cast the address of its first element")
		return
	}
	switch t := c.under(to).(type) {
	case *Option:
		if f, ok := c.under(t.Elem).(*Fn); ok {
			if isNumber(c.under(from)) && c.safely() {
				c.rule(x, Error, "cast", "a number is no function: give a function or `none`")
			}
			c.recastFunction(x, f, from, true)
		}
	case *Fn:
		if u := c.under(from); u == None && c.plainlyOrUnsafe() {
			c.rule(x, Error, "cast", "`none` is no function: cast it to `?"+c.fmt(to)+"`")
		} else if isNumber(u) && c.safely() {
			c.rule(x, Warning, "unsafe", "a number can only be cast to a function in an `unsafe` block")
		}
		c.recastFunction(x, t, from, false)
	case *Basic:
		if isRawPointer(t) && c.under(from) == String && c.plainlyOrUnsafe() {
			c.castsText(x, to)
		} else if t == String && isAddress(c.under(from)) && c.plainlyOrUnsafe() {
			c.rule(x, Error, "cast", "a pointer cannot be cast to a string: use `cstring_to_vstring` in an `unsafe` block")
		}
	case *Pointer:
		if !c.plainlyOrUnsafe() {
			return
		}
		if known(from) && c.interfaceOf(t.Elem) != nil && identical(t.Elem, from) && c.turning(x.Args[0].X) != nil ||
			c.safely() && known(from) && c.isSum(t.Elem) && identical(c.under(t.Elem), c.under(from)) && !c.isCast(x.Args[0].X) && c.turning(x.Args[0].X) == nil {
			c.mistake(x, "cast", "this is a `"+c.fmt(from)+"` already: write `&` before it to have a reference")
			return
		}
		if c.under(from) == String {
			if u := c.under(t.Elem); u != String && u != Voidptr && !c.isSum(u) && c.interfaceOf(u) == nil {
				c.castsText(x, to)
			}
		}
	case *Array, *Fixed:
		f := c.under(from)
		if !isAddress(f) && f != Nil || isNil(x.Args[0].X) || !c.plainlyOrUnsafe() || strings.HasSuffix(c.unit.File.Src[:x.Pos()], "&") {
			return
		}
		if p, ok := f.(*Pointer); ok {
			switch u := c.under(p.Elem); u.(type) {
			case *Array, *Fixed:
				return
			default:
				if !known(u) {
					return
				}
			}
		}
		c.rule(x, Error, "cast", "a pointer cannot be cast to `"+c.fmt(to)+"`, which has more than the elements")
	case *Named:
		f := c.under(from)
		if !isAddress(f) && f != Nil || !c.plainlyOrUnsafe() || strings.HasSuffix(c.unit.File.Src[:x.Pos()], "&") {
			return
		}
		o := c.w.decl(c.pkg, t)
		switch {
		case o == nil || o.Lang != "" || o.Kind != StructObj && o.Kind != SumObj:
		case f == Voidptr:
			if !slices.ContainsFunc(c.w.info(o).variants, func(t Type) bool { return isAddress(c.under(t)) }) {
				c.rule(x, Error, "cast", "a `voidptr` cannot be cast to `"+c.fmt(to)+"`: cast it to `&"+c.fmt(to)+"`, and follow that with `*`")
			}
		case o.Kind == StructObj && to == Type(t):
			if p, ok := f.(*Pointer); ok && known(p.Elem) {
				c.rule(x, Error, "cast", "a reference cannot be cast to `"+c.fmt(to)+"`: follow it with `*` first")
			}
		}
	}
}

// otherSignature reports whether V takes from for a function of another type than to.
func (c *checker) otherSignature(to, from *Fn, depth int) bool {
	if len(to.Params) != len(from.Params) {
		return true
	}
	for i := range to.Params {
		a, b := asPassed(to, i), asPassed(from, i)
		if c.apartFrom(a, b, depth) || depth == 0 && c.aliasWithin(a, b, 0) {
			return true
		}
	}
	a, b := c.under(to.Ret), c.under(from.Ret)
	if depth == 0 && c.aliasGiven(a, b) {
		return true
	}
	switch {
	case a == Voidptr && isAddress(b), a == Int && b == I64, a == I64 && b == Int, a == U32 && b == Rune, a == Rune && b == U32:
		return false // they are the same in C
	}
	return c.apartFrom(a, b, depth)
}

// aliasWithin reports whether a and b, the types of a parameter in two functions, hold something that is an
// alias in only one of them: V sees another type there. It looks through the alias that all of it is, and
// at what an option has or a reference is to.
func (c *checker) aliasWithin(a, b Type, depth int) bool {
	a, b = c.under(a), c.under(b)
	if depth++; depth > maxLevels {
		return false
	}
	switch x := a.(type) {
	case *Pointer:
		y, ok := b.(*Pointer)
		return ok && c.aliasWithin(x.Elem, y.Elem, depth)
	case *Option:
		y, ok := b.(*Option)
		return ok && c.aliasWithin(x.Elem, y.Elem, depth)
	}
	return c.partsAliased(a, b, depth)
}

// aliasGiven is aliasWithin for what two functions give, where V only compares the value of an option or a
// result, or each of several.
func (c *checker) aliasGiven(a, b Type) bool {
	if _, several := a.(*Tuple); several {
		return c.partsAliased(a, b, 0)
	}
	x, wrapped := unwrap(a)
	y, both := unwrap(b)
	return wrapped && both && c.aliasApart(x, y, 0)
}

// aliasApart reports whether a and b are the same, but for an alias somewhere.
func (c *checker) aliasApart(a, b Type, depth int) bool {
	if depth++; depth > maxLevels || !known(a) || !known(b) || identical(a, b) {
		return false
	}
	x, y := c.aliasOf(a), c.aliasOf(b)
	if x != nil && y != nil && x.Name == y.Name {
		return false
	}
	if x != nil || y != nil {
		return !isRawPointer(c.under(a)) && !isRawPointer(c.under(b))
	}
	return c.partsAliased(a, b, depth)
}

// aliasOf returns the alias that t is, nil if it is none.
func (c *checker) aliasOf(t Type) *Object {
	n, ok := t.(*Named)
	if !ok {
		return nil
	}
	if o := c.w.decl(c.pkg, n); o != nil && o.Kind == AliasObj && o.Lang == "" {
		return o
	}
	return nil
}

// partsAliased is aliasApart for what a and b are made of.
func (c *checker) partsAliased(a, b Type, depth int) bool {
	switch x := a.(type) {
	case *Pointer:
		y, ok := b.(*Pointer)
		return ok && c.aliasApart(x.Elem, y.Elem, depth)
	case *Option:
		y, ok := b.(*Option)
		return ok && c.aliasApart(x.Elem, y.Elem, depth)
	case *Result:
		y, ok := b.(*Result)
		return ok && c.aliasApart(x.Elem, y.Elem, depth)
	case *Array:
		y, ok := b.(*Array)
		return ok && c.aliasApart(x.Elem, y.Elem, depth)
	case *Fixed:
		y, ok := b.(*Fixed)
		return ok && c.aliasApart(x.Elem, y.Elem, depth)
	case *Chan:
		y, ok := b.(*Chan)
		return ok && c.aliasApart(x.Elem, y.Elem, depth)
	case *Map:
		y, ok := b.(*Map)
		return ok && (c.aliasApart(x.Key, y.Key, depth) || c.aliasApart(x.Val, y.Val, depth))
	case *Tuple:
		y, ok := b.(*Tuple)
		if !ok || len(x.Elems) != len(y.Elems) {
			return false
		}
		for i, e := range x.Elems {
			if c.aliasApart(e, y.Elems[i], depth) {
				return true
			}
		}
	case *Fn:
		y, ok := b.(*Fn)
		if !ok || len(x.Params) != len(y.Params) {
			return false
		}
		for i, p := range x.Params {
			if c.aliasApart(p.Type, y.Params[i].Type, depth) {
				return true
			}
		}
		return c.aliasApart(x.Ret, y.Ret, depth)
	}
	return false
}

// asPassed returns the type of a parameter of f as V compares it.
func asPassed(f *Fn, i int) Type {
	p := f.Params[i]
	if f.Variadic && i == len(f.Params)-1 {
		return &Array{p.Type}
	}
	if p.Mut && p.Kind != syntax.KwShared && p.Kind != syntax.KwAtomic {
		return &Pointer{p.Type}
	}
	return p.Type
}

// apartFrom reports whether a and b, in the types of two functions, are surely different. Types with the
// same name are not, whatever module they are of.
func (c *checker) apartFrom(a, b Type, depth int) bool {
	a, b = c.under(a), c.under(b)
	if depth++; depth > maxLevels || !c.wholly(a) || !c.wholly(b) {
		return false
	}
	within := func(a, b Type) bool { // V only looks at what they are in C
		a, b = c.under(a), c.under(b)
		return !isRawPointer(a) && !isRawPointer(b) && (c.interfaceOf(a) == nil || c.interfaceOf(b) == nil) && c.apartFrom(a, b, depth)
	}
	switch x := a.(type) {
	case *Basic:
		switch y := b.(type) {
		case *Basic:
			return x != y && !(isRawPointer(x) && isRawPointer(y)) && !(x == Usize && y == Uint) && !(x == Uint && y == Usize)
		case *Pointer:
			return !isRawPointer(x) || x == Voidptr
		}
	case *Pointer:
		switch y := b.(type) {
		case *Basic:
			return !isRawPointer(y) || y == Voidptr
		case *Pointer:
			return c.apartFrom(x.Elem, y.Elem, depth)
		}
	case *Option:
		if y, ok := b.(*Option); ok {
			return c.apartFrom(x.Elem, y.Elem, depth)
		}
	case *Result:
		if y, ok := b.(*Result); ok {
			return c.apartFrom(x.Elem, y.Elem, depth)
		}
	case *Array:
		if y, ok := b.(*Array); ok {
			return within(x.Elem, y.Elem)
		}
	case *Fixed:
		if y, ok := b.(*Fixed); ok {
			return x.Len >= 0 && y.Len >= 0 && x.Len != y.Len || within(x.Elem, y.Elem)
		}
	case *Map:
		if y, ok := b.(*Map); ok {
			return within(x.Key, y.Key) || within(x.Val, y.Val)
		}
	case *Chan:
		if y, ok := b.(*Chan); ok {
			return within(x.Elem, y.Elem)
		}
	case *Thread:
		if y, ok := b.(*Thread); ok {
			return within(x.Elem, y.Elem)
		}
	case *Tuple:
		if y, ok := b.(*Tuple); ok {
			if len(x.Elems) != len(y.Elems) {
				return true
			}
			for i := range x.Elems {
				if within(x.Elems[i], y.Elems[i]) {
					return true
				}
			}
			return false
		}
	case *Fn:
		if y, ok := b.(*Fn); ok {
			return c.otherSignature(x, y, depth)
		}
	case *Named:
		if y, ok := b.(*Named); ok {
			if x.Name != y.Name {
				return true
			}
			if len(x.Args) == len(y.Args) {
				for i := range x.Args {
					if c.apartFrom(x.Args[i], y.Args[i], depth) {
						return true
					}
				}
			}
			return false
		}
	}
	return true
}

// wholly reports whether t is a type that V knows all of.
func (c *checker) wholly(t Type) bool {
	switch t := t.(type) {
	case *Basic:
		return t != Nil && t != None && t != IntLit && t != FloatLit
	case *Named:
		o := c.w.decl(c.pkg, t)
		return o != nil && o.Lang == "" && !o.inline()
	}
	return known(t)
}
