package sema

import (
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of `mut`: what can change, and where the word has to be, or cannot.

// mutParams reports the parameters of a function that are `mut` although what they get is a copy.
func (c *checker) mutParams(d *syntax.FnDecl) {
	if r := d.Receiver; r != nil && r.Mut && r.Name != nil && !c.silent() && !c.unit.File.Translated {
		if o, _ := c.local(Plain(r.Name.Name)); o != nil {
			c.ofParams(r, o.Type)
		}
		if p, ok := r.Type.(*syntax.PrefixType); ok && p.Op == syntax.Amp && r.Kind == 0 && r.Pos() < r.Name.Pos() {
			c.rule(r, Error, "mut", "a `mut` receiver is a reference already: write `(mut "+r.Name.Name+" "+c.text(p.X)+")`, or `("+r.Name.Name+" "+c.text(p)+")` if it does not change")
		}
	}
	for i, p := range d.Params {
		if !p.Mut || p.Kind == syntax.KwShared || c.silent() || c.unit.File.Translated {
			continue
		}
		var t Type
		if p.Name != nil && p.Name.Name != "_" {
			if o, _ := c.local(Plain(p.Name.Name)); o != nil {
				t = o.Type
			}
		} else {
			t = c.typQuietly(p.Type)
		}
		if c.ofParams(p, t) {
			continue
		}
		in := t
		for {
			of, wrapped := unwrap(in)
			if !wrapped {
				break
			}
			in = of
		}
		switch b := in.(type) {
		case *Basic:
			if !isNumber(b) && b != String && b != Bool && b != Rune && b != Char {
				continue
			}
		case *Chan, *Fn:
		default:
			continue
		}
		if strings.Contains(filepath.ToSlash(c.unit.Path), "/vlib/v/") {
			return // V does not ask it of its own compiler
		}
		if i == 0 || p.Type != d.Params[i-1].Type || !d.Params[i-1].Mut {
			c.rule(p.Type, Error, "mut-parameter", "a `"+c.fmt(t)+"` is copied, so this parameter cannot be `mut`: return the new value instead")
		}
	}
}

// ofParams reports p, a parameter of type t that is `mut`, if it is of a `@[params]` struct: what is not given could not
// be changed.
func (c *checker) ofParams(p *syntax.Param, t Type) bool {
	n, ok := c.under(deref(t)).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != StructObj || !o.HasAttr("params") {
		return false
	}
	c.rule(p.Type, Error, "mut-parameter", "`"+o.Name+"` is `@[params]`, so a parameter of it cannot be `mut`")
	return true
}

// notMut reports the argument a if it is `mut` for a parameter that does not change it.
func (c *checker) notMut(a *syntax.Arg, name string, p *Param) {
	if !a.Mut || p.Mut || len(c.tparams) > 0 || c.silent() || !strings.HasPrefix(c.unit.File.Src[a.Pos():], "mut") {
		return
	}
	c.rule(a, Error, "mut-argument", "`"+name+"` does not change this argument, so it cannot be `mut`")
}

// followsMut reports whether V lets the variable o of a block change because one with its name could, in a block of the same
// function that ended before: V takes two for the same when as many blocks are open and as many variables come before them in
// theirs, unless the first was in an `if` or a `match` that ended, or of a `for mut`, which it forgets.
func (c *checker) followsMut(o *Object) bool {
	here := c.scope
	for here != nil && !slices.Contains(here.Vars, o) {
		here = here.Parent
	}
	if c.info == nil || here == nil {
		return false
	}
	deep, before, root := here.stands(o)
	for _, r := range slices.Backward(c.info.scopes) {
		s := r.scope
		if s.Span.P < root.Span.P {
			break
		}
		if s.Span.E > o.Span.P {
			continue
		}
		for _, v := range s.Vars {
			if !v.Mut || v.turns || v.Name != o.Name {
				continue
			}
			if d, b, r := s.stands(v); d != deep || b != before || r != root {
				continue
			}
			in := s
			for in != root && (in.branch == 0 || here.in(in.branch)) {
				in = in.Parent
			}
			if in == root {
				return true
			}
		}
	}
	return false
}

// in reports whether s is in that branch, or in one that sees what V knows of it.
func (s *Scope) in(branch int32) bool {
	for s != nil && s.branch != branch {
		s = s.Parent
	}
	return s != nil
}

// stands returns how many blocks of V are around the variable o of s, how many variables come before it in its own, where all the
// `_` are one, and the scope of the function.
func (s *Scope) stands(o *Object) (deep, before int, root *Scope) {
	blank := false
	count := func(in *Scope, vars []*Object) {
		for _, v := range vars {
			if v.Name == "_" {
				blank = true
			} else if !v.Magic {
				before++
			}
		}
		blank = blank || in.blank > 0 && in.blank < o.Span.P
	}
	count(s, s.Vars[:slices.Index(s.Vars, o)])
	if s.thin {
		deep++
	}
	own := true // still in the block of o
	for root = s; root.Parent != nil && !root.fn; root = root.Parent {
		if !root.thin {
			deep++
		}
		if own = own && root.Parent.thin; own {
			count(root.Parent, root.Parent.Vars)
		}
	}
	if blank {
		before++
	}
	return deep, before, root
}

// copyCall reads the arguments of `copy`, which is o, of type f: it takes lists of any type, and a string for one of bytes.
func (c *checker) copyCall(to, from *syntax.Arg, f *Fn, o *Object) {
	t := c.value(to.X, nil)
	if !to.Mut {
		c.needsMut(to.X, t, "copy", &f.Params[0])
	} else if id, ok := to.X.(*syntax.Ident); ok && !slices.Contains(c.locked, path(id)) {
		c.immutable(id, "pass it as `mut`")
	}
	elem := elemOf(c.under(deref(c.under(t))))
	var want Type
	_, written := from.X.(*syntax.ArrayLit)
	if written && known(elem) {
		want = &Array{elem}
	}
	at := c.value(from.X, want)
	c.notMut(from, "copy", &f.Params[1])
	if c.shares() {
		c.passedUnlocked(to, &f.Params[0], o)
		c.printed(from.X)
	}
	for _, a := range []struct {
		x syntax.Expr
		t Type
	}{{to.X, t}, {from.X, at}} {
		if r, ok := a.t.(*Result); ok {
			c.dropped(a.x, r)
			return
		} else if a.t == Void {
			c.noValue(a.x)
			return
		}
	}
	if !known(t) || !known(at) && !written || !c.plainlyOrUnsafe() {
		return
	}
	switch u := c.under(deref(c.under(at))); {
	case elem == nil:
		if c.holdsNothing(t) {
			c.rule(to, Error, "mismatch", "`copy` writes into a list, not into `"+c.fmt(settle(t))+"`")
		}
	case written: // its elements were read for the other list
	case u == String:
		if e := c.under(elem); e != U8 && known(e) {
			c.rule(from, Error, "mismatch", "a string can only be copied to a list of `u8`, not of `"+c.fmt(elem)+"`")
		}
	case elemOf(u) != nil:
		if c.apartFrom(elem, elemOf(u), 0) {
			c.rule(from, Error, "mismatch", "`copy` needs lists of the same type: this one holds `"+c.fmt(elemOf(u))+"`, and the other `"+c.fmt(elem)+"`")
		}
	case c.holdsNothing(at):
		c.rule(from, Error, "mismatch", "`copy` takes a list or a string, not `"+c.fmt(settle(at))+"`")
	}
}

// holdsNothing reports whether t is the type of a value that has no elements.
func (c *checker) holdsNothing(t Type) bool {
	u := c.under(deref(c.under(t)))
	if n, ok := u.(*Named); ok {
		o := c.w.decl(c.pkg, n)
		return o != nil && o.Lang == "" && o.Pkg != c.w.Builtin
	}
	_, optional := u.(*Option)
	return (optional || u == None || u == Voidptr || isValue(u)) && elemOf(u) == nil
}

// givenAsMut reports the argument a, for a parameter of type t that is `mut`, if it is a struct written there: what
// the function f changes would be lost.
func (c *checker) givenAsMut(a *syntax.Arg, t Type, f *Object) {
	lit, ok := a.X.(*syntax.StructLit)
	if !ok || !a.Mut || f == nil || !c.plainlyOrUnsafe() || !c.isStruct(deref(c.under(t))) {
		return
	}
	d, ok := f.Node.(*syntax.FnDecl)
	if !ok || len(d.TypeParams) > 0 || d.Receiver != nil && len(receiverIdents(d)) > 0 {
		return // V does not mind it in generic functions
	}
	if _, isMap := lit.Type.(*syntax.MapType); !isMap {
		c.rule(a, Error, "mut-argument", "what changes in a value that is written here is lost: keep it in a `mut` variable before")
	}
}

// withoutSlot reports the argument a, of type at, for a parameter declared as `mut p &T`, t, which changes what reference the
// caller has, if it is no reference.
func (c *checker) withoutSlot(a *syntax.Arg, t, at Type, f *Object) bool {
	p, ok := t.(*Pointer)
	if !ok || !a.Mut || f == nil || !known(at) || !known(p.Elem) || !c.plainlyOrUnsafe() {
		return false
	}
	d, ok := f.Node.(*syntax.FnDecl)
	if !ok || len(d.TypeParams) > 0 || d.Receiver != nil && len(receiverIdents(d)) > 0 || at == Nil || at == None || isAddress(c.under(at)) {
		return false
	}
	switch a.X.(type) {
	case *syntax.Ident, *syntax.Selector, *syntax.Index:
	default:
		return false
	}
	if _, isMap := c.under(at).(*Map); !isMap && c.under(at) != String { // V takes a number, and refers to it
		if _, o := c.declOf(at); o == nil || o.Kind != StructObj && o.Kind != InterfaceObj && o.Kind != EnumObj {
			return false
		}
	}
	if !c.assignable(p.Elem, at) {
		return false
	}
	c.rule(a, Error, "mut-argument", "`"+f.Name+"` changes which `"+c.fmt(t)+"` this is, and this is no reference: keep `&"+c.text(a.X)+"` in a `mut` variable, and pass that")
	return true
}

// plainlyOrUnsafe is plain for what an `unsafe` block does not change.
func (c *checker) plainlyOrUnsafe() bool {
	return len(c.tparams) == 0 && c.given == nil && !c.silent() && !c.unread()
}

// unchangeable reports x, that a method called name changes, if it is a value that is in no variable.
func (c *checker) unchangeable(x syntax.Expr, name string) {
	if c.unit.File.Translated || !known(c.info.typeOf(x)) {
		return
	}
	if _, broken := x.(*syntax.BadExpr); !broken {
		c.rule(x, Error, "immutable", "`"+name+"` changes this, which is in no variable: keep it in a `mut` one before")
	}
}

// fixedFields reports a change to something in fields that were not declared `mut`. V looks at each of them.
func (c *checker) fixedFields(x syntax.Expr) {
	if c.unchecked() || c.unit.File.Translated {
		return
	}
	for {
		switch y := x.(type) {
		case *syntax.Index:
			x = y.X
			continue
		case *syntax.Selector:
			if len(c.locked) > 0 && c.inLocked(y) {
				return
			}
			if o := c.fieldAt(y); o != nil && !o.Mut && o.Lang == "" {
				c.fixedField(y, o)
			}
			x = y.X
			continue
		}
		return
	}
}

// inLocked reports whether x is a part of something that is locked.
func (c *checker) inLocked(x syntax.Expr) bool {
	for _, p := range c.locked {
		if q := path(x); q == p || strings.HasPrefix(q, p) && (q[len(p)] == '.' || q[len(p)] == '[') {
			return true
		}
	}
	return false
}

func (c *checker) fixedField(s *syntax.Selector, f *Object) {
	o := f.Owner
	if o == nil || o.Lang != "" || o.Pkg == c.w.Builtin || o.inline() {
		return
	}
	switch o.Kind {
	case StructObj:
		if c.promoted(s, o) {
			return
		}
	case InterfaceObj:
	default:
		return
	}
	c.errorf(s.Sel, "immutable", "field `"+f.Name+"` is immutable: declare it after `mut:` in `"+o.Name+"`")
}

// partOf returns what x is a part of.
func partOf(x syntax.Expr) syntax.Expr {
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
		case *syntax.Selector:
			x = y.X
		case *syntax.Index:
			x = y.X
		default:
			return x
		}
	}
}

// changedInLoop reports a loop that changes the elements of x with v, if they are of something immutable. V does not mind when
// x is an element itself, or the result of a call.
func (c *checker) changedInLoop(v *syntax.Binding, x syntax.Expr, t Type) {
	if !c.plainlyOrUnsafe() || c.unit.File.Translated {
		return
	}
	if c.under(t) == String {
		c.rule(v, Error, "immutable", "a string cannot change, so the variable for its bytes cannot be `mut`")
		return
	}
	var variable *Object
	switch y := partOf(x).(type) {
	case *syntax.Ident:
		variable, _ = c.local(Plain(y.Name))
		if variable == nil || variable.Mut || variable.Magic || len(c.locked) > 0 && (slices.Contains(c.locked, y.Name) || c.inLocked(x)) {
			return // V lets the lists of constants change here
		}
	case *syntax.Unary:
		if y.Op == syntax.Star {
			return
		}
	}
	direct, row := true, false // whether it is no slice yet, and an element with a list of its own
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
			continue
		case *syntax.OrExpr:
			x = y.X
			continue
		case *syntax.Index:
			from := c.base(c.info.typeOf(y.X))
			if len(y.Args) == 1 {
				if _, slice := y.Args[0].(*syntax.Range); slice {
					if _, fixed := from.(*Fixed); fixed && !direct && !row {
						return
					}
					direct = false
					x = y.X
					continue
				}
			}
			if direct {
				return
			}
			switch c.base(c.info.typeOf(y)).(type) {
			case *Array, *Map:
				row = true
			}
			x = y.X
			continue
		}
		break
	}
	if variable != nil && c.followsMut(variable) {
		return
	}
	const lost = "the elements of a list that is written here are lost: keep it in a `mut` variable before"
	switch y := x.(type) {
	case *syntax.Ident:
		c.errorf(y, "immutable", "`"+Plain(y.Name)+"` is immutable: declare it with `mut` to change its elements")
	case *syntax.Selector:
		if variable != nil {
			c.errorf(partOf(y), "immutable", "`"+variable.Name+"` is immutable: declare it with `mut` to change its elements")
		} else if c.isStruct(deref(c.under(c.info.typeOf(y.X)))) {
			c.rule(y, Error, "immutable", "`"+y.Sel.Name+"` is of a value that is in no variable: keep it in a `mut` one before")
		}
	case *syntax.ArrayLit:
		c.rule(y, Error, "immutable", lost)
	case *syntax.MapLit:
		c.rule(y, Error, "immutable", strings.Replace(lost, "elements of a list", "values of a map", 1))
	case *syntax.StructLit:
		if _, isList := y.Type.(*syntax.ArrayType); isList {
			c.rule(y, Error, "immutable", lost)
		}
	}
}

// constantOf reports s if it is a constant of another module.
func (c *checker) constantOf(s *syntax.Selector, action string) {
	if len(c.tparams) > 0 || c.unit.File.Translated {
		return
	}
	for i := len(c.info.uses) - 1; i >= 0 && c.info.uses[i].Span.Pos() >= s.Pos(); i-- {
		if u := &c.info.uses[i]; u.Span.End() == s.End() {
			if u.Obj != nil && u.Obj.Kind == ConstObj {
				c.rule(s, Error, "immutable", "cannot "+strings.Replace(action, " it", " constant `"+c.text(s)+"`", 1))
			}
			return
		}
	}
}

// holdsLists reports whether a copy of the struct n has lists or maps in common with it.
func (c *checker) holdsLists(n *Named) bool {
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != StructObj || o.Lang != "" {
		return false
	}
	return slices.ContainsFunc(c.w.info(o).fields, func(f *Object) bool {
		switch c.under(f.Type).(type) {
		case *Array, *Map:
			return true
		}
		return false
	})
}

// castsAsMut reports the part of a condition that casts a `mut` variable with an interface without saying `mut`. yes and no
// tell whether V casts it where the condition holds and where it does not.
func (c *checker) castsAsMut(x syntax.Expr, yes, no bool) {
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
			continue
		case *syntax.Unary:
			if y.Op != syntax.Not {
				return
			}
			x, yes, no = y.X, no, yes
			continue
		case *syntax.Binary:
			switch y.Op {
			case syntax.AndAnd:
				x, no = y.Y, false
				continue
			case syntax.OrOr:
				x, yes = y.Y, false
				continue
			case syntax.KwIs:
				if yes {
					c.castAsMut(y)
				}
			case syntax.NotIs:
				if no {
					c.castAsMut(y)
				}
			}
		}
		return
	}
}

func (c *checker) castAsMut(x *syntax.Binary) {
	if !c.plainlyOrUnsafe() || c.interfaceOf(c.info.typeOf(x.X)) == nil {
		return
	}
	id, ok := partOf(x.X).(*syntax.Ident)
	if !ok {
		return
	}
	o, _ := c.local(Plain(id.Name))
	if o == nil || !o.Mut || o.Magic || c.interfaceOf(o.Type) == nil {
		return
	}
	if to := c.typQuietly(x.Y); !known(to) || to == None || c.interfaceOf(to) != nil {
		return
	}
	c.rule(x.X, Error, "mut-cast", "`"+o.Name+"` can change, so this has to be `mut "+c.text(x.X)+" "+x.Op.String()+" "+c.text(x.Y)+"`")
}

// typQuietly is typ for a type that was read before.
func (c *checker) typQuietly(x syntax.Expr) Type {
	info, outer := c.info, c.env.c
	c.info, c.env.c = nil, nil
	c.mute++
	t := c.typ(x)
	c.mute--
	c.info, c.env.c = info, outer
	return t
}

// interfaceOf returns the interface that t is, or refers to, nil if it is something else.
func (c *checker) interfaceOf(t Type) *Object {
	n, ok := deref(c.under(t)).(*Named)
	if !ok {
		return nil
	}
	if o := c.w.decl(c.pkg, n); o != nil && o.Kind == InterfaceObj {
		return o
	}
	return nil
}

// lendsBelow is lends for the literals that x, the value of a `mut` variable, is in the end.
func (c *checker) lendsBelow(x syntax.Expr) {
	switch y := x.(type) {
	case *syntax.Paren:
		c.lendsBelow(y.X)
	case *syntax.If:
		for _, b := range y.Branches {
			if n := len(b.Body.Stmts); n > 0 {
				if s, ok := b.Body.Stmts[n-1].(*syntax.ExprStmt); ok {
					c.lendsBelow(s.X)
				}
			}
		}
	case *syntax.StructLit:
		c.lends(y, true)
	}
}

// takesMut notes that V takes a `mut` before the variable that x, or what x is a part of, begins with.
func (c *checker) takesMut(x syntax.Expr) {
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
		case *syntax.Selector:
			x = y.X
		case *syntax.Index:
			x = y.X
		case *syntax.AsExpr:
			x = y.X
		case *syntax.MutExpr:
			c.mayMut = y
			return
		default:
			return
		}
	}
}

// misplacedMut reports the `mut` of x, where V takes none.
func (c *checker) misplacedMut(x *syntax.MutExpr) bool {
	if x.Kind != syntax.KwMut || !c.plainlyOrUnsafe() {
		return false
	}
	id, ok := partOf(x.X).(*syntax.Ident)
	if !ok {
		return false
	}
	o, _ := c.local(Plain(id.Name))
	if o == nil || c.beside != nil && (c.beside.X == x || c.beside.Y == x) && isOption(c.option(o.Type)) { // mut o != none
		return false
	}
	c.rule(syntax.Span{P: x.P, E: x.P + int32(len("mut"))}, Error, "mut", "`mut` means nothing here: leave it out")
	return true
}

// givesMut reports the `mut` before the value of f, a field of a literal.
func (c *checker) givesMut(f *syntax.Arg) {
	from := f.Pos()
	if f.Name != nil {
		from = f.Name.End()
	}
	at := strings.Index(c.unit.File.Src[from:f.X.Pos()], "mut")
	if at < 0 || !c.plainlyOrUnsafe() {
		return
	}
	id, ok := partOf(f.X).(*syntax.Ident)
	if !ok {
		return
	}
	if o, _ := c.local(Plain(id.Name)); o == nil {
		return
	}
	c.rule(syntax.Span{P: int32(from + at), E: int32(from + at + len("mut"))}, Error, "mut", "`mut` means nothing here: leave it out")
}

// holdsConstant reports x, a constant with a list or a map, that is given to a field that can change it.
func (c *checker) holdsConstant(x syntax.Expr, f *Object) {
	id, ok := x.(*syntax.Ident)
	if !ok || f == nil || !f.Mut || !c.safely() {
		return
	}
	what := "map"
	switch c.under(f.Type).(type) {
	case *Array:
		what = "list"
	case *Map:
	default:
		return
	}
	if o, _ := c.local(Plain(id.Name)); o != nil {
		return
	}
	if o := c.lookupQuiet(Plain(id.Name)); o != nil && o.Kind == ConstObj {
		c.rule(x, Error, "copy", "the field can change the "+what+" of the constant `"+o.Name+"`: use `"+o.Name+".clone()`")
	}
}

// lendsConstant reports x, that is kept in a list, if it is a reference to a constant.
func (c *checker) lendsConstant(x syntax.Expr) {
	u, ok := x.(*syntax.Unary)
	if !ok || u.Op != syntax.Amp || !c.plainlyOrUnsafe() {
		return
	}
	id, ok := bare(u.X).(*syntax.Ident)
	if !ok {
		return
	}
	if o, _ := c.local(Plain(id.Name)); o != nil {
		return
	}
	if o := c.lookupQuiet(Plain(id.Name)); o != nil && o.Kind == ConstObj {
		c.rule(id, Error, "immutable", "a constant such as `"+o.Name+"` cannot have a reference that is kept")
	}
}
