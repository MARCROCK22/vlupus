package sema

import (
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

func (c *checker) stmt(s syntax.Stmt) {
	if c.apart(s) {
		switch s := s.(type) {
		case *syntax.ExprStmt:
			if x, ok := s.X.(*syntax.If); ok {
				c.since(x)
			}
			return
		case *syntax.Block, *syntax.For, *syntax.ForIn, *syntax.Defer:
			return
		}
	}
	switch s := s.(type) {
	case *syntax.ExprStmt:
		c.exprStmt(s.X)
	case *syntax.DefineStmt:
		c.define(s)
	case *syntax.AssignStmt:
		c.assignStmt(s)
	case *syntax.Return:
		if s.Bare() { // a, b or i++, j++
			var empty syntax.Expr // the first one without a value
			for i, x := range s.Results {
				told := c.told()
				t := c.expr(x, nil)
				if c.failed(told) {
					continue
				}
				c.idle(x, t)
				if p, ok := x.(*syntax.Postfix); ok && p.Op != syntax.Not && p.Op != syntax.Question {
					continue
				}
				if empty == nil && t == Void {
					empty = x
				}
				if empty != nil && t == Void && i == len(s.Results)-1 && c.plainlyOrUnsafe() {
					c.noValue(empty)
				}
			}
			return
		}
		c.returnStmt(s)
	case *syntax.Block:
		c.onlyBlock(s)
	case *syntax.For:
		defer c.labelled(s.Label, s)()
		sc := c.open(s)
		sc.thin = true
		c.loops++ // `break` is also for the `or` of its header
		if s.Init != nil {
			if d, ok := s.Init.(*syntax.DefineStmt); ok && len(d.Rhs) == 1 { // V does not look at a `mut` here
				c.takesMut(d.Rhs[0])
			}
			c.stmt(s.Init)
			for _, o := range sc.Vars { // the counter of a loop needs no `mut`
				o.Mut = true
			}
		}
		if s.Cond != nil {
			if told := c.told(); !s.Parts {
				c.condition(s.Cond, "for")
			} else if t := c.gives(s.Cond, Bool); !c.failed(told) && !c.isReferenceType(t) { // V takes `for p := first; p; p = p.next`
				c.isBool(s.Cond, t, "for")
			}
			c.saysMut(s.Cond, true)
			c.narrow(c.casting(s.Cond, true), s.Cond.End())
		}
		if s.Post != nil {
			c.in(place{loop: true}, func() { c.stmt(s.Post) })
		}
		c.blockIn(s.Body, place{loop: true, unseen: c.place.unseen})
		c.loops--
		c.close(sc)
	case *syntax.ForIn:
		defer c.labelled(s.Label, s)()
		c.loops++
		c.forIn(s)
		c.loops--
	case *syntax.Branch:
		if c.loops == 0 && s.Kind != syntax.KwGoto {
			c.errorf(s, "loop", "`"+s.Kind.String()+"` outside of a loop")
		}
		if s.Kind == syntax.KwGoto {
			c.goesUnsafely(s)
		}
		if s.Label != nil {
			c.jump(s)
		}
	case *syntax.LabelStmt:
		c.def(s.Name, c.label(s.Name, s), nil)
	case *syntax.Defer:
		c.deferred(s)
	case *syntax.Assert:
		told := c.told()
		c.condition(s.X, "assert")
		if !c.failed(told) {
			c.asserts(s.X)
			if b, ok := s.X.(*syntax.Binary); ok && b.Op >= syntax.Eq && b.Op <= syntax.Ge && c.plainlyOrUnsafe() { // V writes both if it fails, unless they are between parentheses
				c.callsNothing(b.X, c.info.typeOf(b.X), nil)
			}
		}
		if s.Msg != nil {
			if t := c.gives(s.Msg, String); known(t) && c.under(t) != nil && c.under(t) != String {
				c.errorf(s.Msg, "mismatch", "the message of `assert` must be a `string`, not `"+c.fmt(settle(t))+"`")
			}
		}
		if b, ok := s.X.(*syntax.Binary); !ok || !isNothing(b.Y) { // V goes on with an option
			c.narrow(late(c.casting(s.X, true)), s.End())
		}
	case *syntax.Asm:
		c.textUses(s.Span)
		for _, x := range s.Args {
			c.value(x, nil)
		}
		c.mute++
		for _, x := range s.Names {
			c.value(x, nil)
		}
		c.mute--
		for _, x := range s.Args[:s.Out] {
			if _, ok := x.(*syntax.Ident); ok {
				c.mutable(x, "assign to it")
			}
		}
	case *syntax.ConstDecl:
		c.inner(s)
		for _, spec := range s.Specs {
			if spec.Value != nil {
				c.bind(spec.Name, VarObj, c.value(spec.Value, nil), false).used = true
			}
		}
	case *syntax.FnDecl:
		c.bind(s.Name, VarObj, nil, false).used = true
		c.mute++
		c.fnDecl(s)
		c.mute--
	case *syntax.ComptimeIfDecl:
		c.expr(s.If, nil)
	case *syntax.StructDecl:
		c.structBody(s, c.localType(StructObj, s.Name, s))
	case *syntax.EnumDecl:
		c.enumBody(s, c.localType(EnumObj, s.Name, s))
	case *syntax.TypeDecl:
		k := SumObj
		if len(s.Variants) == 1 && !s.Named() {
			k = AliasObj
		}
		c.typeDecl(s, c.localType(k, s.Name, s))
	}
}

func (c *checker) label(id *syntax.Ident, n syntax.Node) *Object {
	return &Object{Kind: LabelObj, Name: Plain(id.Name), Unit: c.unit, Span: id.Span, Node: n}
}

// labelled declares the label of a loop, if it has one, for what is inside. The function
// that it returns ends the loop.
func (c *checker) labelled(id *syntax.Ident, loop syntax.Stmt) (end func()) {
	if id == nil {
		return func() {}
	}
	o := c.label(id, loop)
	c.def(id, o, nil)
	around := c.labels
	c.labels = append(slices.Clip(around), o)
	return func() { c.labels = around }
}

// jump finds the label that a statement goes to: that of a loop around it or, for `goto`,
// any one of the function.
func (c *checker) jump(s *syntax.Branch) {
	name := Plain(s.Label.Name)
	if s.Kind != syntax.KwGoto {
		for _, o := range slices.Backward(c.labels) {
			if o.Name == name {
				c.use(s.Label, o)
				return
			}
		}
		c.errorf(s.Label, "undefined", "no loop around this has the label `"+name+"`")
		return
	}
	var found *Object
	look := func(id *syntax.Ident, n syntax.Node) {
		if found == nil && id != nil && Plain(id.Name) == name {
			found = c.label(id, n)
		}
	}
	for _, x := range c.fn.body {
		syntax.Walk(x, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.FnLit, *syntax.FnDecl, *syntax.Lambda:
				return false
			case *syntax.LabelStmt:
				look(n.Name, n)
			case *syntax.For:
				look(n.Label, n)
			case *syntax.ForIn:
				look(n.Label, n)
			}
			return true
		})
	}
	if found == nil {
		c.errorf(s.Label, "undefined", "there is no label `"+name+"` in this function")
		return
	}
	c.use(s.Label, found)
}

// since narrows what `if x !is T { return }` and `if x is T {} else { return }` leave
// behind for the rest of the block.
func (c *checker) since(x *syntax.If) {
	first, rest := x.Branches[0], x.Branches[1:]
	if x.Comptime || first.Cond == nil {
		return
	}
	truth := !c.stops(first.Body.Stmts, false)
	if truth && (len(rest) == 0 || rest[len(rest)-1].Cond != nil || slices.ContainsFunc(rest, func(b *syntax.IfBranch) bool { return !c.stops(b.Body.Stmts, false) })) {
		return
	}
	if len(rest) == 0 {
		c.saysMut(first.Cond, false)
	}
	cond, _ := bare(first.Cond).(*syntax.Binary)
	casts := c.casting(first.Cond, truth)
	if !truth {
		casts = unwrapped(casts, first.Cond, false)
	}
	for _, k := range late(casts) {
		k.copied = k.opened && cond != nil && cond.Op == syntax.Eq // if x == none { return }
		if len(rest) == 0 || !sets(x, k.path) {
			c.narrow([]cast{k}, x.End())
		}
	}
}

// sets reports whether there is an assignment to path in x.
func sets(x syntax.Node, name string) (found bool) {
	syntax.Walk(x, func(n syntax.Node) bool {
		if s, ok := n.(*syntax.AssignStmt); ok {
			found = found || slices.ContainsFunc(s.Lhs, func(l syntax.Expr) bool { return strings.HasPrefix(name, path(l)) })
		}
		return !found
	})
	return found
}

func (c *checker) exprStmt(x syntax.Expr) {
	switch x := x.(type) {
	case *syntax.If:
		c.record(x, c.ifExpr(x, nil, false))
		c.since(x)
		return
	case *syntax.Match:
		c.record(x, c.matchExpr(x, nil, false))
		return
	case *syntax.OrExpr:
		c.record(x, c.orExpr(x, nil, false))
		return
	case *syntax.Unsafe:
		if x.Comptime {
			c.comptimeBlock(x)
		}
		c.unsafe++
		c.onlyBlock(x.Body)
		c.unsafe--
		c.record(x, Void)
		return
	case *syntax.Lock:
		unlock := c.locking(x)
		c.blockIn(x.Body, place{loop: c.place.loop, value: true, stays: true, unseen: c.place.unseen})
		unlock()
		c.record(x, Void)
		return
	}
	told := c.told()
	t := c.exprValued(x, nil)
	if g, ok := x.(*syntax.ComptimeCall); ok && g.Runs() && isA[*typeValue](t) && !c.failed(told) && c.plain() {
		c.rule(x, Error, "no-effect", "`"+c.text(x)+"` does nothing here: it is only a type")
		return
	}
	if m, ok := x.(*syntax.MutExpr); ok && m.Kind == syntax.KwShared && c.isType(m.X) && !c.failed(told) && c.plain() {
		c.errorf(x, "shared", "the name of a variable goes after `shared`, and then its value, as in `shared x := "+c.text(m.X)+"{}`")
		return
	}
	if p, ok := x.(*syntax.PrefixType); ok && p.Op == syntax.KwShared && c.plain() {
		c.errorf(x, "shared", "the name of a variable goes after `shared`, and then its value, as in `shared x := "+c.text(p.X)+"{}`")
		return
	}
	if r, ok := t.(*Result); ok {
		c.dropped(x, r)
	} else if !c.failed(told) && !(isA[*syntax.Paren](x) && c.idleEnd(x, "")) {
		c.idle(x, t)
	}
}

// dropped warns of an error that is ignored where no value is needed.
func (c *checker) dropped(x syntax.Expr, r *Result) {
	if call, ok := x.(*syntax.Call); ok && !c.waits(call) {
		c.unhandledAs(Warning, x, r)
	}
}

// unhandled reports a value that is used without looking at the error it may be.
func (c *checker) unhandled(x syntax.Expr, t Type) {
	if len(c.tparams) == 0 { // V does not ask for it in generic code
		c.unhandledAs(Error, x, t)
	}
}

func (c *checker) unhandledAs(sev Severity, x syntax.Expr, t Type) {
	what := "this is"
	if call, ok := x.(*syntax.Call); ok {
		what = "`" + calleeName(call) + "()` returns"
	} else if path(x) != "" {
		what = "`" + c.text(x) + "` is"
	}
	c.report(x, sev, "unhandled", what+" `"+c.fmt(t)+"`: handle the error with an `or {}` block, or propagate it with `"+
		map[bool]string{true: "?", false: "!"}[isOption(t)]+"`")
}

func isOption(t Type) bool { _, ok := t.(*Option); return ok }

// option resolves an alias such as `type OptStr = ?string`. What a reference to an option
// has is another reference.
func (c *checker) option(t Type) Type {
	if _, ok := t.(*Named); ok {
		if u := c.under(t); u != nil {
			if _, wrapped := unwrap(u); wrapped {
				return u
			}
		}
	}
	return t
}

func calleeName(x *syntax.Call) string {
	if p := path(x.Fn); p != "" && !strings.Contains(p, "'") {
		return p
	}
	switch f := x.Fn.(type) {
	case *syntax.Selector:
		return f.Sel.Name
	case *syntax.ComptimeCall:
		return f.Name.Name
	}
	return "this call"
}

// fmt writes a type for a message, where nothing has a name too.
func (c *checker) fmt(t Type) string {
	if t == Void {
		return Void.Name
	}
	return Format(t, c.pkg)
}

// push checks `list << value`, where list has type lt.
func (c *checker) push(x *syntax.Binary, lt Type, arr *Array) {
	want := arr.Elem
	var own Type // of a list that is written here
	if list, isList := x.Y.(*syntax.ArrayLit); isList {
		one := false // the list is a single element
		if own = c.typeQuietly(list); known(own) && known(arr.Elem) {
			one = c.assignable(arr.Elem, own) || c.beginsWithC(list, elemOf(c.under(arr.Elem)))
		} else {
			one = elemOf(c.under(arr.Elem)) != nil && nested(list) < c.levels(arr)
		}
		if one && elemOf(c.under(arr.Elem)) != nil {
			for _, e := range list.Elems {
				if t := c.typeQuietly(e); known(t) {
					one = !c.assignable(arr.Elem, t)
					break
				}
			}
		}
		if !one && (arr.Elem == nil || known(arr.Elem)) {
			want = arr
		}
	}
	c.pushed = bare(x.Y)
	rt := c.value(x.Y, alone(x.Y, want))
	c.outlasts(x.Y)
	if c.furtherAway(x.Y, arr.Elem, rt, anywhere) {
		return
	}
	if rt == Nil && c.besideNil(x, lt, rt) || arr.Elem != nil && isAddress(c.under(arr.Elem)) && c.notReference(x.Y, arr.Elem, rt, "element") {
		return
	}
	if c.lambdaFor(x.Y, arr.Elem, "element") || c.noElement(x.Y, arr.Elem, rt, true) || c.notFar(x.Y, arr.Elem, rt, arr) || c.unsafelyTurns(x.Y, arr.Elem, rt, "value to append") || c.unmixed(x.Y, arr.Elem, rt, "value to append") || rt == IntLit && c.outside(x.Y, arr.Elem) {
		return
	}
	if known(arr.Elem) && known(rt) && c.tooWide(arr.Elem, rt) && c.plainlyOrUnsafe() {
		c.errorf(x.Y, "mismatch", "cannot append `"+c.fmt(settle(rt))+"` to `"+c.fmt(arr)+"`")
		return
	}
	c.staysPut(x.X)
	if !c.locksItself(x.X) {
		c.mutable(x.X, "append to it")
		c.fixedFields(x.X)
		if c.shares() {
			c.changesUnlocked(x.X, appended)
		}
	}
	c.lendsConstant(x.Y)
	if _, isLit := x.X.(*syntax.ArrayLit); isLit {
		c.rule(x.X, Error, "assign", "`<<` needs a variable, and this is only a value")
	}
	if inner, isRes := rt.(*Result); isRes && !c.assignable(arr.Elem, rt) {
		c.mustUnwrap(x.Y, inner)
		return
	}
	if _, ok := c.under(rt).(*Fixed); ok && c.isInterface(arr.Elem) && !identical(c.under(arr.Elem), rt) {
		c.mistake(x.Y, "mismatch", "cannot append `"+c.fmt(rt)+"` to `"+c.fmt(lt)+"`: convert it, as in `"+c.fmt(arr.Elem)+"("+c.text(x.Y)+")`")
		return
	}
	if p, far := c.under(arr.Elem).(*Pointer); far && isA[*syntax.Match](bare(x.Y)) && c.interfaceOf(p.Elem) != nil && c.plainlyOrUnsafe() {
		if f := c.forkOf(x.Y); f != nil && f.lentFirst && f.values > f.lent && known(rt) {
			c.errorf(x.Y, "mismatch", "cannot append `"+c.fmt(rt)+"` to `"+c.fmt(lt)+"`")
			return
		}
	}
	for _, t := range []Type{rt, own} {
		if l, isList := c.under(t).(*Array); isList && c.misreads(arr.Elem, l.Elem, true) && c.plainlyOrUnsafe() {
			c.errorf(x.Y, "mismatch", "cannot append `"+c.fmt(t)+"` to `"+c.fmt(lt)+"`")
			return
		}
	}
	if !c.assignable(arr.Elem, rt) && !c.assignable(arr, rt) {
		if rows, isList := c.under(rt).(*Array); isList && (c.copiesRows(arr, rows) || c.copiesDecimals(arr, rows)) {
			return
		}
		if _, isLit := x.Y.(*syntax.StructLit); !isLit {
			if p, ok := c.under(arr.Elem).(*Pointer); ok && c.assignable(p.Elem, rt) {
				return // V may have moved the variable to the heap
			}
		}
		if c.byReference(x.Y, arr.Elem, rt, "element") {
			return
		}
		switch x.Y.(type) {
		case *syntax.Match, *syntax.Unsafe, *syntax.Lock:
			if rt == Void { // V does not see that there is no value
				return
			}
		}
	} else if c.unit.File.Translated {
		return
	} else if isTypeless(x.Y) {
		if !known(own) || c.appends(arr.Elem, own) || c.beginsWithC(x.Y, arr.Elem) {
			return
		}
		rt = own
	} else if c.appends(arr.Elem, rt) || c.under(arr.Elem) == Voidptr && c.isHeld(x.Y) {
		return
	}
	c.mistake(x.Y, "mismatch", "cannot append `"+c.fmt(rt)+"` to `"+c.fmt(lt)+"`")
}

// locksItself reports whether x is a variable with a list of `shared` elements, which V locks to
// append to it, whether it is `mut` or not.
func (c *checker) locksItself(x syntax.Expr) bool {
	o := c.variable(x)
	if o == nil {
		return false
	}
	if p, ok := o.Node.(*syntax.Param); ok {
		return holdsShared(p.Type)
	}
	return o.locks
}

func holdsShared(x syntax.Expr) bool {
	if lit, ok := x.(*syntax.StructLit); ok {
		x = lit.Type
	}
	if list, ok := x.(*syntax.ArrayType); ok {
		elem, ok := list.Elem.(*syntax.PrefixType)
		return ok && elem.Op == syntax.KwShared
	}
	return false
}

// nested returns how many lists there are inside of each other: 3 in [[[]]].
func nested(x *syntax.ArrayLit) int {
	if len(x.Elems) > 0 {
		if e, ok := x.Elems[0].(*syntax.ArrayLit); ok {
			return 1 + nested(e)
		}
	}
	return 1
}

// copies reports x, the value of a new variable, if V does not let it have the same data as
// something else without a word: it is a map, or a list that the variable can change.
func (c *checker) copies(x syntax.Expr, t Type, mut bool) {
	if c.unchecked() || c.given != nil { // V does not look at it in the instances of a function
		return
	}
	if _, ok := t.(*Array); ok && mut {
		if s, ok := x.(*syntax.Selector); ok && c.ofLocal(s) {
			c.errorf(x, "copy", "this list would share its elements with the field: use `clone()`")
		}
		return
	}
	if _, ok := c.under(t).(*Map); !ok {
		return
	}
	if m, ok := x.(*syntax.MutExpr); ok {
		x = m.X
	}
	of := bare(x)
	switch y := of.(type) {
	case *syntax.Ident:
		o, _ := c.local(Plain(y.Name))
		if _, alias := c.shared[o]; alias || of != x || o != nil && o.Mut && o.Node == c.self {
			return
		}
	case *syntax.Postfix:
		of = y.X
	case *syntax.OrExpr:
		of = y.X
	default:
		return
	}
	switch y := of.(type) {
	case *syntax.Call:
		if !c.isTypeExpr(y.Fn) {
			return
		}
	case *syntax.MapLit:
		return
	}
	c.errorf(x, "copy", "a map is not copied by assigning it: use `clone()`, or a reference to it")
}

// ofLocal reports whether x is a variable of the function or a part of one.
func (c *checker) ofLocal(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Ident:
		o, _ := c.local(Plain(x.Name))
		return o != nil
	case *syntax.Selector:
		return c.ofLocal(x.X)
	case *syntax.Index: // not what a map or a slice gives
		return !cuts(x) && elemOf(c.under(c.info.typeOf(x.X))) != nil && c.ofLocal(x.X)
	case *syntax.Paren:
		return c.ofLocal(x.X)
	case *syntax.MutExpr:
		return c.ofLocal(x.X)
	}
	return false
}

// aliased keeps that o has the map of something else on purpose, if its value x is unsafe or
// the same as that of such a variable.
func (c *checker) aliased(o *Object, x syntax.Expr) {
	if o == nil || c.silent() {
		return
	} else if _, ok := c.under(o.Type).(*Map); !ok {
		return
	}
	switch x := bare(x).(type) {
	case *syntax.Ident:
		from, _ := c.local(Plain(x.Name))
		if _, alias := c.shared[from]; !alias {
			return
		}
	case *syntax.Unsafe:
	default:
		return
	}
	if c.shared == nil {
		c.shared = map[*Object]string{}
	}
	c.shared[o] = ""
}

// levels returns how many lists a type has inside of each other.
func (c *checker) levels(t Type) (n int) {
	for t = elemOf(c.under(t)); t != nil && n < maxLevels; t = elemOf(c.under(t)) {
		n++
	}
	return n
}

// single reports whether x, which is a t, can only be for one variable. If there are several,
// V also takes the statements before the last one of a block for values.
func single(x syntax.Expr, t Type) bool {
	if _, wrapped := unwrap(t); wrapped || !known(t) || t == Void {
		return false
	}
	return !slices.ContainsFunc(blocksOf(x), func(b *syntax.Block) bool { return len(b.Stmts) > 1 })
}

// blocksOf returns the blocks that can end with the value of x.
func blocksOf(x syntax.Expr) (blocks []*syntax.Block) {
	switch x := x.(type) {
	case *syntax.If:
		for _, b := range x.Branches {
			blocks = append(blocks, b.Body)
		}
	case *syntax.Match:
		for _, b := range x.Branches {
			blocks = append(blocks, b.Body)
		}
	case *syntax.Lock:
		blocks = append(blocks, x.Body)
	case *syntax.Unsafe:
		blocks = append(blocks, x.Body)
	}
	return blocks
}

// variesIn reports whether s is in a `$for` and has the name of its variable: V reads it again for each of its turns.
func (c *checker) variesIn(s syntax.Stmt) bool {
	return c.ofEach != "" && hasWord(c.unit.File.Src[s.Pos():s.End()], c.ofEach)
}

func (c *checker) define(s *syntax.DefineStmt) {
	if k := s.Vars[0].Kind; len(s.Vars) > 1 && len(s.Rhs) == len(s.Vars) && (k == syntax.KwShared || k == syntax.KwAtomic || k == syntax.KwVolatile) {
		c.rule(s.Vars[1], Error, "count", "V does not declare several variables at once when the first one is `"+k.String()+"`: write a line for each")
	}
	types := make([]Type, len(s.Vars))
	told := c.told()
	defining := c.defining
	apart, varies := c.apartEach, c.variesIn(s)
	c.apartEach = apart || varies
	if len(s.Vars) > 1 {
		c.defining = s.Vars
	}
	switch {
	case len(s.Rhs) == len(s.Vars):
		for i, r := range s.Rhs {
			if len(s.Vars) > 1 {
				c.defining = s.Vars[:i]
				if len(defining) > 0 { // in a block that is the value of another one
					c.defining = slices.Concat(defining, c.defining)
				}
			}
			c.typeless(r)
			c.without(r)
			if s.Vars[i].Mut {
				if _, alone := bare(r).(*syntax.MutExpr); !alone || r == bare(r) { // V refuses `mut a := (mut b)`
					c.takesMut(r)
				}
			}
			judged := c.judged
			if c.judged = r; len(s.Vars) > 1 { // V does not look through the parentheses of one alone
				c.judged = bare(r)
			}
			t := c.valued(r, nil)
			c.judged = judged
			c.unsafeNone(r)
			c.assignsGeneric(r)
			c.lends(r, s.Vars[i].Mut)
			if _, isLit := r.(*syntax.StructLit); !isLit && s.Vars[i].Mut && len(s.Vars) == 1 && c.safely() {
				c.lendsBelow(r)
			}
			if p, ok := r.(*syntax.Postfix); ok && (p.Op == syntax.Inc || p.Op == syntax.Dec) && c.info != nil {
				t = c.record(p, c.info.typeOf(p.X)) // x := i++
			}
			c.mixed(r)
			c.loneLambda(r)
			if _, ok := t.(*Result); ok && c.handledLater(s.Vars[i].Name) {
				types[i] = t
				continue
			}
			if t == IntLit {
				c.tooHigh(r)
			}
			types[i] = c.initial(r, c.copied(r, t))
			c.uncopied(r, t, "copied")
			c.stays(r)
			if s.Vars[i].Name.Name != "_" && c.plainlyOrUnsafe() {
				if s.Vars[i].Mut {
					c.sharesChange(r, true)
					c.keepsFixed(r)
				}
				c.clonesSlice(r, t, s.Vars[i].Mut)
			}
			if (types[i] == nil || c.isEach(r)) && c.choices(r) != nil { // a new variable can have any of them
				types[i] = c.whole(r)
			}
			if s.Vars[i].Name.Name != "_" {
				c.copies(r, types[i], s.Vars[i].Mut || s.Vars[0].Mut)
			}
			if types[i] == nil {
				types[i] = c.macro(r)
			} else if o := c.variable(r); o != nil && o.lent || c.takesHeld(r, types[i]) {
				types[i] = &Pointer{types[i]}
			}
		}
	case len(s.Rhs) == 1:
		if len(s.Vars) > 1 {
			c.several = s.Rhs[0]
			c.defining = defining // one call gives them all
		}
		told := c.told()
		t := c.valued(s.Rhs[0], nil)
		c.mustHandleAll(s.Rhs[0], t)
		copy(types, c.spread(s, len(s.Vars), s.Rhs[0], t))
		if len(s.Vars) > 1 && !c.failed(told) {
			c.lastsAgree(s.Rhs[0])
		}
		if slices.Contains(types, Type(None)) { // each branch gives it
			c.onlyNone(s.Rhs[0])
		}
	default:
		for _, r := range s.Rhs {
			c.value(r, nil)
		}
		doubt := c.doubt
		at := syntax.Node(s)
		if len(s.Vars) == 1 { // V stops at the comma after the value of one, whatever that lacks
			c.doubt, at = false, s.Rhs[1]
		}
		c.errorf(at, "count", "assignment mismatch: "+count(len(s.Vars), "variable")+" but "+count(len(s.Rhs), "value"))
		c.doubt = doubt
	}
	failed := c.failed(told) // that the variable is not used may follow from it
	c.defining, c.apartEach = defining, apart
	for i, v := range s.Vars {
		name := Plain(v.Name.Name)
		if name == "_" {
			if c.scope.blank == 0 {
				c.scope.blank = v.Name.P
			}
			continue
		}
		mut := (v.Mut || s.Vars[0].Mut) && !c.receiving || v.Kind == syntax.KwStatic || v.Kind == syntax.KwShared || v.Kind == syntax.KwAtomic
		if c.redefines(name) && !c.receiving {
			c.errorf(v.Name, "redefined", "`"+name+"` is already defined, use `=` to assign to it")
			mut = mut || c.hidden(name).Mut // it is one mistake, not two
		}
		c.nameOf(v.Name, len(s.Vars) > 1 && len(s.Rhs) == 1 || varies)
		if len(s.Rhs) == len(s.Vars) && !c.receiving {
			c.hidesDeclared(v.Name)
		}
		same := !mut && c.fn.self != nil && len(s.Rhs) == len(s.Vars) && c.isSelf(s.Rhs[i])
		o := c.bind(v.Name, VarObj, settle(types[i]), mut)
		o.Node = v
		if c.casts > 0 && len(s.Rhs) == len(s.Vars) && isPlace(s.Rhs[i]) && c.isSeveral(s.Rhs[i]) {
			o.several, o.apart, o.ofField = true, !isA[*syntax.Ident](s.Rhs[i]), isA[*syntax.Selector](s.Rhs[i])
		}
		if c.casts > 0 && len(s.Vars) == 1 && len(s.Rhs) == 1 {
			c.draws(o, s.Rhs[0])
		}
		if len(s.Rhs) == len(s.Vars) {
			u := c.refersHeld(s.Rhs[i])
			if from := c.variable(s.Rhs[i]); from != nil && u == nil {
				u = c.twice[from]
			}
			if u != nil {
				if c.twice == nil {
					c.twice = map[*Object]*syntax.Unary{}
				}
				c.twice[o] = u
			}
		}
		if same {
			c.fn.selves = append(c.fn.selves, o)
		}
		if c.casts > 0 && len(s.Rhs) == len(s.Vars) {
			c.declaresOne(s.Rhs[i])
		}
		if v.Kind == syntax.KwStatic && c.safely() && !c.fn.unsafe {
			c.rule(v, Error, "unsafe", "only `unsafe` code can have `static` variables: put it in an `unsafe` block, or make the function `@[unsafe]`")
		}
		if v.Kind == syntax.KwStatic && c.plainlyOrUnsafe() {
			if _, ok := c.under(o.Type).(*Map); ok {
				c.rule(v, Error, "static", "a map cannot be `static`: keep it in a struct, and a reference to that")
			}
		}
		if c.shares() && len(s.Rhs) == len(s.Vars) {
			c.takenUnlocked(s.Rhs[i])
		}
		c.sharing = c.sharing || v.Kind == syntax.KwShared || len(s.Rhs) == len(s.Vars) && holdsShared(s.Rhs[i])
		if len(s.Rhs) == len(s.Vars) {
			if v.Mut {
				c.share(o, s.Rhs[i])
			}
			c.aliased(o, s.Rhs[i])
			o.made = c.isMade(s.Rhs[i])
			if c.isTied(bare(s.Rhs[i])) {
				c.ties = append(c.ties, o)
			}
		}
		o.used = failed || c.receiving // V does not look at what a select receives
		o.received = c.receiving
		o.locks = len(s.Rhs) == len(s.Vars) && holdsShared(s.Rhs[i])
		o.used = o.used || len(s.Rhs) == len(s.Vars) && isTemplate(s.Rhs[i]) // nor at what a template gives
		if !o.Mut && len(s.Rhs) == len(s.Vars) && c.narrows(s.Rhs[i]) && c.lasting(s.Rhs[i]) {
			c.conditions = append(c.conditions, condition{o, s.Rhs[i]})
		}
	}
}

// isTemplate reports whether x is the text of a template, as $tmpl('a.txt') and $veb.html() are.
func isTemplate(x syntax.Expr) bool {
	names := []string{"tmpl", "html"}
	if call, ok := x.(*syntax.Call); ok {
		if s, ok := call.Fn.(*syntax.Selector); ok {
			x, names = s.X, []string{"veb", "vweb"}
		}
	}
	m, ok := x.(*syntax.ComptimeCall)
	return ok && slices.Contains(names, m.Name.Name)
}

// lends reports `&x`, that is kept in a variable, if x is a constant. If the variable can change
// what it refers to, x has to be `mut`.
func (c *checker) lends(x syntax.Expr, mut bool) {
	if lit, ok := x.(*syntax.StructLit); ok && mut && !c.silent() {
		for i, f := range lit.Fields { // and so in the fields that can change
			u, ok := f.X.(*syntax.Unary)
			if !ok || c.isPointer(u.X) {
				continue
			}
			if f.Name == nil {
				if n, ok := c.under(c.info.typeOf(lit)).(*Named); ok {
					if o := c.w.decl(c.pkg, n); o != nil && o.Kind == StructObj {
						if in := c.w.info(o); i < len(in.fields) && len(in.embeds) == 0 && in.fields[i].Mut && !c.lendsFn(u, in.fields[i].Type) {
							c.lends(f.X, true)
						}
					}
				}
			} else if m, found := c.member(c.info.typeOf(lit), Plain(f.Name.Name)); found == present && m.Obj != nil && m.Obj.Mut && !c.lendsFn(u, m.Type) {
				c.lends(f.X, true)
			}
		}
	}
	u, ok := x.(*syntax.Unary)
	if !ok || u.Op != syntax.Amp || len(c.tparams) > 0 {
		return
	}
	of := bare(u.X)
	if id, ok := of.(*syntax.Ident); ok && c.variable(id) != nil {
		if mut {
			c.mutable(id, "have a `mut` reference to it")
		}
	} else if o := c.constantNamed(of); o != nil {
		if t := c.under(c.typeQuietly(of)); known(t) && elemOf(t) == nil {
			c.errorf(of, "immutable", "a constant such as `"+o.Full()+"` cannot have a reference that is kept")
		}
	} else if ok && mut {
		if o := c.lookupQuiet(Plain(id.Name)); o != nil && o.Kind == FnObj {
			c.noChangeToFn(id)
		}
	}
}

// lendsFn reports `&f`, where f is a function, in a field of type to that can change.
func (c *checker) lendsFn(x *syntax.Unary, to Type) bool {
	id, ok := bare(x.X).(*syntax.Ident)
	if !ok || x.Op != syntax.Amp || c.under(to) != Voidptr && !isA[*Fn](c.under(to)) {
		return false
	}
	if o, _ := c.local(Plain(id.Name)); o != nil {
		return false
	}
	o := c.lookupQuiet(Plain(id.Name))
	if o == nil || o.Kind != FnObj {
		return false
	}
	c.noChangeToFn(id)
	return true
}

func (c *checker) noChangeToFn(id *syntax.Ident) {
	if !c.safely() {
		return
	}
	c.rule(id, Error, "immutable", "`"+id.Name+"` is a function, and what can change takes no reference to one: write it without `&`")
}

func (c *checker) isPointer(x syntax.Expr) bool {
	_, ok := c.under(c.info.typeOf(x)).(*Pointer)
	return ok
}

// takesHeld reports whether x, of type t, is a struct that an interface holds because of a
// smart cast: a copy of it is a reference.
func (c *checker) takesHeld(x syntax.Expr, t Type) bool {
	if c.casts == 0 {
		return false
	}
	switch bare(x).(type) {
	case *syntax.Ident, *syntax.Selector:
		n, ok := c.under(t).(*Named)
		if !ok || !c.fromInterface(x) {
			return false
		}
		o := c.w.decl(c.pkg, n)
		return o != nil && o.Kind == StructObj
	}
	return false
}

// spread gives the types of the values of x, which is a t, that go to n variables, when there are
// as many.
func (c *checker) spread(s syntax.Stmt, n int, x syntax.Expr, t Type) []Type {
	if tup, ok := t.(*Tuple); ok {
		if len(tup.Elems) == n {
			c.givesAlways(x)
			return tup.Elems
		}
		c.errorf(s, "count", "assignment mismatch: "+count(n, "variable")+" but `"+c.fmt(t)+"` has "+count(len(tup.Elems), "value"))
	} else if single(x, t) {
		c.errorf(s, "count", "assignment mismatch: "+count(n, "variable")+" but 1 value")
	} else if t == Void && c.plain() {
		c.noValue(x)
	} else if o, ok := c.option(t).(*Option); ok && known(o) && c.plain() {
		if _, several := o.Elem.(*Tuple); !several { // mustHandleAll has told about that one
			c.errorf(s, "count", "assignment mismatch: "+count(n, "variable")+" but 1 value")
		}
	} else {
		c.unplacedLambda(x)
	}
	return nil
}

// onlyNone reports a variable that nobody could tell the type of.
func (c *checker) onlyNone(x syntax.Expr) {
	if len(c.tparams) == 0 { // where V does not look at it
		c.errorf(x, "none", "a variable cannot be just `none`: give it a type, as in `?int(none)`")
	}
}

// handledLater reports whether V leaves the error of `name := f()` for where the variable is
// used: its last use in something that has an `or`, a `!` or a `?` is not in the block of the `or`.
func (c *checker) handledLater(name *syntax.Ident) bool {
	last, handled := name.Pos(), false
	var look func(n syntax.Node, within, left bool)
	look = func(n syntax.Node, within, left bool) {
		syntax.Walk(n, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.FnLit, *syntax.FnDecl:
				return false
			case *syntax.Selector:
				look(n.X, within, left)
				return false
			case *syntax.Arg:
				look(n.X, within, left)
				return false
			case *syntax.OrExpr:
				look(n.X, true, true)
				look(n.Body, true, false)
				return false
			case *syntax.Postfix:
				if n.Op == syntax.Not || n.Op == syntax.Question {
					look(n.X, true, true)
					return false
				}
			case *syntax.Ident:
				if within && n.Name == name.Name && n.Pos() > last {
					last, handled = n.Pos(), left
				}
			}
			return true
		})
	}
	for _, s := range c.fn.body {
		look(s, false, false)
	}
	return handled
}

// mixed reports the results that some branches of an `if` give where others give a value.
func (c *checker) mixed(x syntax.Expr) {
	f, ok := x.(*syntax.If)
	if !ok || f.Comptime || c.info == nil {
		return
	}
	var results []*syntax.Call
	plain := false
	for _, b := range f.Branches {
		if len(b.Body.Stmts) == 0 {
			continue
		}
		last, ok := b.Body.Stmts[len(b.Body.Stmts)-1].(*syntax.ExprStmt)
		if !ok {
			continue
		}
		switch t := c.info.typeOf(last.X).(type) {
		case *Result:
			if call, ok := last.X.(*syntax.Call); ok {
				results = append(results, call)
			}
		case *Option:
		default:
			plain = plain || known(t) && t != None && t != Nil && t != Void && !c.isError(t)
		}
	}
	for _, call := range results {
		if t := c.info.typeOf(call); plain && !c.leftUnhandled(tail{x: call, t: t}) {
			c.unhandled(call, t)
		}
	}
}

func count(n int, what string) string {
	s := strconv.Itoa(n) + " " + what
	if n != 1 {
		s += "s"
	}
	return s
}

// copied is the type of a copy of x, which has type t. After `if v !is T { return }` v can
// be used as a T, but a copy of it has the type that v was declared with. So does one of what
// `$for` goes through.
func (c *checker) copied(x syntax.Expr, t Type) Type {
	id, ok := x.(*syntax.Ident)
	if !ok || c.casts == 0 {
		return t
	}
	k, ok := c.findCast(Plain(id.Name))
	if !ok || k.copied {
		return t
	}
	whole := c.whole(x)
	if n, ok := whole.(*Named); k.late || ok && n.Pkg == c.w.Builtin.Key && comptimeKind(n.Name) {
		if first := c.firstCast(k.path); first != nil && k.late {
			return first
		}
		return whole
	}
	return t
}

// firstCast returns what an `if x is T { ... }` around the code says that path is, if there is one.
func (c *checker) firstCast(path string) Type {
	for s := c.scope; s != nil; s = s.Parent {
		for _, k := range slices.Backward(s.casts) {
			if k.path == path && !k.late {
				return k.t
			}
		}
		if slices.ContainsFunc(s.Vars, func(o *Object) bool { return o.Name == path }) {
			return nil
		}
	}
	return nil
}

// bare is x without the parentheses around it.
func bare(x syntax.Expr) syntax.Expr {
	for {
		p, ok := x.(*syntax.Paren)
		if !ok {
			return x
		}
		x = p.X
	}
}

// initial is the type a variable gets from its initial value.
func (c *checker) initial(x syntax.Expr, t Type) Type {
	switch t := t.(type) {
	case *typeValue, *moduleRef:
		return nil
	case *Result:
		c.mustHandle(x, t)
		return nil
	case *Tuple:
		c.severalValues(x, t)
		return nil
	case *Basic:
		if t == Void {
			c.noValue(x)
			return nil
		}
		if t == Nil {
			c.nilAlone(x)
			return Voidptr
		}
		if t == None {
			if _, ok := x.(*syntax.Lit); ok { // V takes that of an `if`
				c.onlyNone(x)
			}
			return nil
		}
	case *Named:
		if sel, ok := x.(*syntax.Selector); ok && c.info != nil {
			// V takes Color.red for the method called red, if there is one too.
			if _, ofType := c.info.typeOf(sel.X).(*typeValue); ofType && isEnum(c.w.decl(c.pkg, t)) {
				if m, ok := c.ownMethod(t, Plain(sel.Sel.Name)); ok {
					return unbound(m, t)
				}
			}
		}
	}
	return t
}

// noValue reports a call that returns nothing where a value is needed.
func (c *checker) noValue(x syntax.Expr) {
	x = bare(x)
	switch y := x.(type) {
	case *syntax.Postfix:
		x = y.X
	case *syntax.OrExpr:
		x = y.X
	}
	switch x := x.(type) {
	case *syntax.Call:
		if s, ok := x.Fn.(*syntax.Selector); ok && c.info != nil && c.nature(deref(c.info.typeOf(s.X))) == aFlag {
			return // V says nothing of `x := flags.set(.a)`
		}
		c.errorf(x, "no-value", "`"+calleeName(x)+"()` does not return a value")
	case *syntax.Binary:
		if x.Op == syntax.Shl || x.Op == syntax.Arrow {
			c.errorf(x, "no-value", "`"+x.Op.String()+"` only puts a value there: it gives none")
		}
	case *syntax.Unsafe:
		if n := len(x.Body.Stmts); (n == 0 || !isA[*syntax.ExprStmt](x.Body.Stmts[n-1])) && c.ruled() && !x.Comptime {
			c.errorf(x, "no-value", "this block gives nothing: its last line has to be a value")
			break
		}
		c.noLast(x.Body)
	case *syntax.If:
		for _, b := range x.Branches {
			c.noLast(b.Body)
		}
	case *syntax.Match:
		for _, b := range x.Branches {
			c.noLast(b.Body)
		}
	}
}

// noLast is noValue for what a block ends with.
func (c *checker) noLast(b *syntax.Block) {
	if n := len(b.Stmts); n > 0 {
		if s, ok := b.Stmts[n-1].(*syntax.ExprStmt); ok {
			c.noValue(s.X)
		}
	}
}

func isEnum(o *Object) bool { return o != nil && o.Kind == EnumObj }

func (c *checker) mustHandle(x syntax.Expr, t Type) {
	if r, ok := t.(*Result); ok {
		if call, isCall := x.(*syntax.Call); isCall {
			c.unhandled(call, r)
		}
	}
}

// mustHandleAll is mustHandle for several values, which an option can lack too.
func (c *checker) mustHandleAll(x syntax.Expr, t Type) {
	if inner, wrapped := unwrap(t); wrapped {
		if _, several := inner.(*Tuple); several || !isOption(t) {
			c.mustUnwrap(x, t)
		}
	}
}

func (c *checker) mustUnwrap(x syntax.Expr, t Type) {
	switch x := x.(type) {
	case *syntax.Call:
		if !isCast(x) {
			c.unhandled(x, t)
		}
	case *syntax.Ident, *syntax.Selector, *syntax.Index:
		c.unhandled(x, t)
	case *syntax.Paren:
		c.mustUnwrap(x.X, t)
	}
}

// isCast reports whether a call is written with a type, as in ?int(x).
func isCast(x *syntax.Call) bool {
	switch x.Fn.(type) {
	case *syntax.PrefixType, *syntax.ArrayType, *syntax.MapType, *syntax.ChanType, *syntax.FnType:
		return true
	}
	return false
}

// halfDeclared reports s, which begins as a declaration and has no `:=`.
func (c *checker) halfDeclared(s *syntax.AssignStmt) {
	told := false
	for i, l := range s.Lhs {
		m, ok := l.(*syntax.MutExpr)
		if !ok {
			c.lhs(l, s.Op)
			continue
		}
		id, isName := m.X.(*syntax.Ident)
		if !told {
			told = true
			if isName && s.Op == syntax.Assign {
				c.errorf(m, "syntax", "`"+m.Kind.String()+"` declares a variable, with `:=`: leave it out to change one that is there")
			} else {
				c.errorf(m, "syntax", "`"+m.Kind.String()+"` is only for a variable that is declared, with `:=`")
			}
		}
		if !isName {
			c.lhs(m.X, s.Op)
		} else if o, _ := c.local(Plain(id.Name)); o != nil {
			c.use(id, o)
		} else if id.Name != "_" {
			var t Type
			if i < len(s.Rhs) && len(s.Lhs) == len(s.Rhs) {
				t = settle(c.typeQuietly(s.Rhs[i]))
			}
			c.bind(id, VarObj, t, true)
		}
	}
	for _, r := range s.Rhs {
		c.value(r, nil)
	}
}

func (c *checker) assignStmt(s *syntax.AssignStmt) {
	defer func(old bool) { c.apartEach = old }(c.apartEach)
	c.apartEach = c.apartEach || c.variesIn(s)
	if s.Op != syntax.Define && len(s.Lhs) > 0 && isA[*syntax.MutExpr](s.Lhs[0]) { // V says nothing of a further one
		c.halfDeclared(s)
		return
	}
	c.givenTwice(s)
	c.swapsKnown(s)
	lts := make([]Type, len(s.Lhs))
	for i, l := range s.Lhs {
		if id, ok := l.(*syntax.Ident); ok && id.Name == "_" {
			if s.Op != syntax.Define && s.Op != syntax.Assign {
				c.rule(id, Error, "undefined", "`_` holds nothing: it can only be assigned to")
			}
			continue
		}
		if id, ok := l.(*syntax.Ident); ok && s.Op == syntax.Assign {
			c.assigned = id
		} else if s.Op == syntax.Assign {
			c.writes = bare(l)
		}
		c.sure = l
		lts[i] = c.lhs(l, s.Op)
		if s.Op != syntax.Define && !c.receiving { // nor does V look at what a select changes
			c.target(l, s.Op)
			c.staysPut(l)
			c.overwritten(l, s.Op)
			c.mutable(l, "assign to it")
			if c.shares() {
				if len(s.Lhs) > 1 {
					c.changesUnlocked(l, together)
				} else {
					c.changesUnlocked(l, assigned)
				}
				if len(s.Lhs) == 1 && len(s.Rhs) == 1 {
					c.locksBoth(l, s.Rhs[0])
				}
			}
			c.fixedFields(l)
			if len(s.Lhs) == len(s.Rhs) {
				c.changesShared(l, s.Rhs[i])
			}
		}
	}
	if len(s.Rhs) == 1 && len(s.Lhs) > 1 {
		c.several = s.Rhs[0]
		told := c.told()
		t := c.valued(s.Rhs[0], &Tuple{lts})
		c.mustHandleAll(s.Rhs[0], t)
		if !c.failed(told) {
			c.lastsAgree(s.Rhs[0])
		}
		for i, et := range c.spread(s, len(s.Lhs), s.Rhs[0], t) {
			if c.strays(lts[i], et) || !c.assignable(lts[i], et) { // V converts any number here
				c.assign(s.Lhs[i], lts[i], et, "assignment")
			}
			if s.Op == syntax.Assign {
				c.rewritten(s.Lhs[i], nil, et, s.End())
			}
		}
		return
	}
	for i, r := range s.Rhs {
		var lt Type
		if i < len(lts) && len(s.Rhs) == len(s.Lhs) {
			lt = lts[i]
			if id, ok := s.Lhs[i].(*syntax.Ident); ok && id.Name == "_" {
				c.left = r
			}
		}
		c.putIn = inUnsafe(r)
		if len(s.Rhs) == 1 && s.Op == syntax.Assign {
			c.equated = r
			if at, ok := s.Lhs[0].(*syntax.Index); ok {
				if t := c.base(c.typeQuietly(at.X)); isA[*Array](t) || isA[*Fixed](t) || isA[*Map](t) {
					c.equated = nil
				}
			}
		}
		rt := c.valued(r, lt)
		if _, isType := rt.(*typeValue); isType {
			rt = nil
		}
		if l, ok := r.(*syntax.FnLit); ok && len(l.TypeParams) > 0 { // V does not compare it
			rt = nil
		}
		if i >= len(s.Lhs) || len(s.Rhs) != len(s.Lhs) {
			continue
		}
		id, ok := s.Lhs[i].(*syntax.Ident)
		blank := ok && id.Name == "_"
		if rt == Void && (blank || s.Op != syntax.Assign) {
			c.noValue(r)
			continue
		}
		if blank {
			if rt == None && len(c.tparams) == 0 {
				c.rule(r, Error, "none", "`none` is nothing that could be left out: this line does nothing")
			}
			c.typeless(r)
			if t, ok := rt.(*Result); ok { // V lets it be
				c.dropped(r, t)
			}
			continue
		} else if p, isPtr := lt.(*Pointer); ok && isPtr && (s.Op != syntax.Assign || c.assignable(p.Elem, rt)) {
			if o, _ := c.local(Plain(id.Name)); o != nil && o.ref && !(o.captured && identical(lt, rt)) { // it changes the element of the list
				lt = p.Elem
				if s.Op == syntax.Assign && o.turns && c.losesValue(s, id, r, p.Elem, rt) {
					continue
				}
			}
		}
		if s.Op != syntax.Assign && c.uncalled(r, rt) {
			continue
		}
		c.givesOther(s, s.Lhs[i], lt, rt)
		if s.Op != syntax.Assign && (c.keepsRange(s, s.Lhs[i], lt) || c.unmixed(r, lt, rt, "assignment")) {
			continue
		}
		switch s.Op {
		case syntax.Assign:
			id, _ := s.Lhs[i].(*syntax.Ident)
			var o *Object
			if id != nil {
				o, _ = c.local(Plain(id.Name))
			}
			if c.casts > 0 {
				c.setsCopy(o, r)
				if c.setsElement(s.Lhs[i], r, rt, len(s.Lhs) == 1) {
					continue
				}
			}
			if c.storesReference(s.Lhs[i], r, lt, rt) {
				continue
			}
			if o != nil && o.boxed && isA[*syntax.StructLit](bare(r)) && c.plainlyOrUnsafe() {
				c.rule(r, Error, "mismatch", "the elements are references to `"+c.fmt(lt)+"`: give another one with `&` before the value, or change this one field by field")
				continue
			}
			if o != nil && o.boxed && len(s.Lhs) == 1 && c.isStruct(rt) && c.assignable(lt, rt) && c.losesValue(s, id, r, lt, rt) {
				continue
			}
			if c.choosesFor(s.Lhs[i], r, lt) || isA[*syntax.Index](s.Lhs[i]) && (c.fnFromAddress(r, lt, rt, "element") || c.fnAddress(r) && c.toPointer(lt)) || c.noFunction(s.Lhs[i], r, lt, rt, "assignment") || id == nil && rt == Nil && c.nilOption(r, lt, true) {
				continue
			}
			if c.turnsInto(r, lt, rt, "assignment") || c.unsafelyTurns(r, lt, rt, "assignment") {
				continue
			}
			if o == nil || !o.far || rt != Nil {
				c.assign(r, lt, rt, "assignment")
			}
			if o == nil {
				c.outlasts(r)
			} else if tied := c.isTied(bare(r)); tied != slices.Contains(c.ties, o) {
				if tied {
					c.ties = append(c.ties, o)
				} else {
					c.ties = slices.DeleteFunc(c.ties, func(v *Object) bool { return v == o })
				}
			}
			if id != nil {
				c.lends(r, o != nil && o.Mut)
				if o != nil && o.far {
					c.toElement(o, r, rt)
				}
				if from, ok := r.(*syntax.Ident); ok {
					if _, list := lt.(*Array); list && rt != nil && identical(lt, rt) && !c.unchecked() && c.given == nil {
						c.errorf(r, "copy", "`"+id.Name+"` would share its elements with `"+from.Name+"`: use `"+from.Name+".clone()`")
					}
					c.copies(r, rt, false)
				}
				c.aliased(o, r)
				if o != nil && o.Mut {
					c.keepsFixed(r)
				}
			}
			defer c.rewritten(s.Lhs[i], r, rt, s.End())
		case syntax.PlusAssign, syntax.MinusAssign, syntax.StarAssign, syntax.SlashAssign, syntax.PercentAssign:
			c.mustHandle(r, rt)
			if c.unfollowed(s.Lhs[i], lt, true) {
				continue
			}
			if c.movesBy(s, s.Lhs[i], s.Op, lt, rt) {
				continue
			}
			if u, ok := bare(s.Lhs[i]).(*syntax.Unary); ok && u.Op == syntax.Star && c.stepsReference(s, u.X, s.Op) || c.addsToOption(s.Lhs[i], r, s.Op, lt) {
				continue
			}
			told := c.told()
			if n, ok := lt.(*Named); !ok || !identical(n, rt) || !c.isAlias(n) {
				c.operands(r, s.Op, lt, rt)
			}
			c.addsStruct(r, s.Op, lt, rt)
			if !c.failed(told) {
				c.changes(s, s.Lhs[i], r, lt, rt)
			}
		default:
			c.mustHandle(r, rt)
			if c.movesBy(s, s.Lhs[i], s.Op, lt, rt) || c.addsToOption(s.Lhs[i], r, s.Op, lt) {
				continue
			}
			told := c.told()
			c.addsStruct(r, s.Op, lt, rt)
			if !c.failed(told) {
				c.changes(s, s.Lhs[i], r, lt, rt)
			}
		}
	}
	if len(s.Rhs) > len(s.Lhs) { // V says nothing if there are less
		c.errorf(s, "count", "assignment mismatch: "+count(len(s.Lhs), "variable")+" but "+count(len(s.Rhs), "value"))
	}
}

// toElement reports x, a value of type t for o, which is a reference to an element of a list: V
// takes another reference, and other variables may be one as well.
func (c *checker) toElement(o *Object, x syntax.Expr, t Type) {
	switch u := c.under(o.Type).(type) {
	case *Fn, *Fixed:
		return
	case *Named:
		if d := c.w.decl(c.pkg, u); d == nil || d.Kind == InterfaceObj {
			return
		}
	}
	unsure := t == Nil || t == Voidptr
	syntax.Walk(x, func(n syntax.Node) bool {
		if id, ok := n.(*syntax.Ident); ok {
			v, _ := c.local(Plain(id.Name))
			unsure = unsure || v != nil && (v.Mut || v.Kind != ParamObj)
		}
		return !unsure
	})
	if _, ref := c.under(t).(*Pointer); !unsure && !ref && known(t) && !c.unchecked() && c.assignable(o.Type, t) {
		c.errorf(x, "mismatch", "`"+o.Name+"` is a reference to the element: expected `&"+c.fmt(o.Type)+"`, not `"+c.fmt(settle(t))+"`")
	}
}

// lhs types the target of an assignment. A smart cast does not apply to it, unless what it
// holds is changed: x += 1.
func (c *checker) lhs(x syntax.Expr, op syntax.Kind) Type {
	if p, ok := x.(*syntax.Unary); ok && p.Op == syntax.Star { // V does not look at what it is of
		c.mute++
		t, ok := c.under(c.lhs(p.X, op)).(*Pointer)
		c.mute--
		if ok {
			return c.record(x, t.Elem)
		}
		return nil
	}
	if m, ok := x.(*syntax.MutExpr); ok { // V takes a, mut b = 1, 2
		c.mayMut = m
	}
	if c.casts == 0 {
		return c.value(x, nil)
	}
	p := path(x)
	if p == "" {
		return c.value(x, nil)
	}
	if _, ok := c.castOf(p); ok {
		c.value(x, nil)
		if c.info != nil && (op == syntax.Assign || op == syntax.Define) {
			c.retype(x, c.whole(x))
		}
		return nil
	}
	return c.value(x, nil)
}

func (c *checker) returnStmt(s *syntax.Return) {
	if c.fn.noreturn {
		c.errorf(s, "return", "`"+c.fn.name+"` is `@[noreturn]`: it cannot use `return`")
	} else if c.fn.never {
		c.rule(s, Error, "return", "V takes no `return` in a function that is `@[noreturn]`, not even in another one inside of it")
	}
	ret := c.fn.ret
	inner, wrapped := unwrap(ret)
	if len(s.Results) == 0 {
		if ret != nil && !isVoid(ret) && !(wrapped && (inner == nil || isVoid(inner))) {
			c.errorf(s, "return", "expected a value of type `"+c.fmt(ret)+"`")
		} else if ret == nil && c.fn.gives {
			c.rule(s, Error, "return", "this lambda has to give a value: say which one here")
		}
		return
	}
	if tup, ok := inner.(*Tuple); ok {
		if len(s.Results) == 1 {
			c.handed = s.Results[0]
			told := c.told()
			t := c.exprValued(s.Results[0], ret)
			if !c.failed(told) {
				c.notType(s.Results[0], t)
			}
			c.returned(s.Results[0], ret)
			c.givesAlways(s.Results[0])
			if !c.failsOtherwise(s.Results[0], ret, t) && !c.saidOfReturn(told) {
				c.assignReturn(s.Results[0], ret, t)
			}
			return
		}
		for i, r := range s.Results {
			var want Type
			if i < len(tup.Elems) {
				want = tup.Elems[i]
			}
			c.holdsWhat(r)
			c.fellow = bare(r)
			t := c.value(r, want)
			c.returned(r, ret)
			if len(s.Results) == len(tup.Elems) {
				c.assignReturn(r, want, t)
			}
		}
		if len(s.Results) != len(tup.Elems) {
			c.errorf(s.Results[min(len(tup.Elems), len(s.Results)-1)], "count", "expected "+count(len(tup.Elems), "value")+", got "+strconv.Itoa(len(s.Results)))
		}
		return
	}
	for _, r := range s.Results {
		if len(s.Results) == 1 {
			c.handed = r
		}
		told := c.told()
		t := c.valued(r, ret)
		c.returned(r, ret)
		if len(s.Results) == 1 {
			c.unsafeNone(r)
			c.outlives(r, ret)
			if c.failsOtherwise(r, ret, t) || c.saidOfReturn(told) || c.returnsReference(r, ret, t) {
				break
			}
			c.assignReturn(r, ret, t)
			if t == IntLit {
				c.inRange(r, ret, toReturn)
			}
		}
	}
	if len(s.Results) > 1 && ret != nil && Known(ret, c.tparams...) {
		if ret == Void {
			c.errorf(s, "return", "`"+c.fn.name+"` does not return a value")
		} else {
			doubt := c.doubt
			c.doubt = false // V stops at the comma, whatever the value before it lacks
			c.errorf(s.Results[1], "count", "expected 1 value, got "+strconv.Itoa(len(s.Results)))
			c.doubt = doubt
		}
	}
}

// saidOfReturn reports whether a branch of what is returned was reported for the function, since there were told reports.
func (c *checker) saidOfReturn(told int) bool {
	return c.info != nil && slices.ContainsFunc(c.info.diags[told:], func(d Diag) bool { return d.Code == "return" })
}

// failsOtherwise reports `return error('a')` in a function that returns an option, and `return none`
// in one that returns a result.
func (c *checker) failsOtherwise(x syntax.Expr, ret, t Type) bool {
	if !c.ruled() || len(c.tparams) > 0 || !known(ret) {
		return false
	}
	switch ret := c.option(ret).(type) {
	case *Option:
		if n, ok := deref(t).(*Named); ok && c.isError(t) && !n.foreign() && known(t) && (isVoid(ret.Elem) || !c.isError(ret.Elem) && !c.assignable(ret.Elem, t)) {
			c.errorf(x, "return", "`"+c.fn.name+"` returns an option, which has no error: return `none`, or declare it with `!"+strings.TrimPrefix(c.fmt(ret), "?")+"`")
			return true
		}
	case *Result:
		if c.isError(t) && !c.isError(ret.Elem) && c.furtherAway(x, c.ierror(), t, anywhere) {
			return true
		}
		if isNone(bare(x)) && !(isOption(c.option(ret.Elem)) || c.isError(ret.Elem)) {
			c.errorf(x, "return", "`"+c.fn.name+"` returns a result, which needs an error: return `error('...')`, or declare it with `?"+strings.TrimPrefix(c.fmt(ret), "!")+"`")
			return true
		}
	}
	return false
}

// returned reports a `?` that V refuses right after a `return`.
func (c *checker) returned(x syntax.Expr, ret Type) {
	c.outlasts(x)
	p, ok := x.(*syntax.Postfix)
	if !ok || p.Op != syntax.Question || c.info == nil || len(c.tparams) > 0 {
		return
	}
	from := c.option(c.info.typeOf(p.X))
	if !isOption(from) {
		return
	}
	switch x := p.X.(type) {
	case *syntax.Call:
		if isOption(c.option(ret)) && c.assignable(ret, from) {
			c.errorf(syntax.Span{P: int32(p.End() - 1), E: int32(p.End())}, "propagate", "`return "+calleeName(x)+"()` passes the option on without `?`")
		}
	case *syntax.Ident: // V only looks at these here, and in the closures of a test too
		if !isOption(c.option(ret)) {
			c.mustReturn(p, from)
		}
	}
}

// startsLocal reports whether x is a variable or something that one has, as a.b is.
func (c *checker) startsLocal(x syntax.Expr) bool {
	first, _, _ := strings.Cut(path(x), ".")
	o, _ := c.local(Plain(first))
	return first != "" && o != nil
}

func (c *checker) assignReturn(x syntax.Expr, want, got Type) {
	if want == Void {
		if got != nil && Known(got, c.tparams...) || isA[*syntax.Lambda](bare(x)) && c.plain() || got == nil && len(c.tparams) > 0 && c.ruled() && c.startsLocal(x) {
			c.errorf(x, "return", "`"+c.fn.name+"` does not return a value")
		}
		return
	}
	if to, wrapped := unwrap(want); to == Voidptr && c.isStruct(got) && !(wrapped && c.isError(got)) && !c.isReference(x) && !c.isHeld(x) {
		c.errorf(x, "mismatch", "return value: expected a pointer, not `"+c.fmt(got)+"`")
		return
	}
	if inner, _ := unwrap(c.option(want)); c.isSum(inner) && c.plainlyOrUnsafe() && c.fnAddress(x) {
		c.errorf(x, "mismatch", "return value: expected `"+c.fmt(want)+"`, not `"+c.fmt(got)+"`: give the function without the `&`")
		return
	}
	if c.fnFromAddress(x, want, got, "return value") || c.heldReturned(x, want) {
		return
	}
	if !c.nullResult(x, want) && !c.constantReference(x, want, got) && !c.handsOnOthers(x, want, got) {
		c.assign(x, want, got, "return value")
	}
}

// handsOnOthers reports the values of a call that are returned as they come, in a function that gives
// others: nothing converts a number there, nor takes what a pointer points to or makes an option.
func (c *checker) handsOnOthers(x syntax.Expr, want, got Type) bool {
	if !c.plain() {
		return false
	}
	how := "`return` does not convert"
	some := false
	switch y := bare(x).(type) {
	case *syntax.If, *syntax.Match: // whose branches give the values one by one
		return false
	case *syntax.Postfix:
		some = true
	case *syntax.Unsafe:
		some, how = true, "V does not convert"
		if s, ok := last(y.Body).(*syntax.ExprStmt); !ok {
			return c.listsOthers(x, want, got)
		} else if in := bare(s.X); isA[*syntax.If](in) || isA[*syntax.Match](in) {
			return false
		}
	}
	w, g := c.mustConvert(want, got, some)
	if w == nil {
		return false
	}
	c.errorf(x, "mismatch", "return value: expected `"+c.fmt(want)+"`, not `"+c.fmt(got)+"`: "+how+" `"+c.fmt(g)+"` to `"+c.fmt(w)+"`")
	return true
}

// mustConvert returns the first of the types of several values, got, that V would have to convert to give those of want, and does
// not. some tells that it converts not even to an interface or a sum type.
func (c *checker) mustConvert(want, got Type, some bool) (w, g Type) {
	to, _ := unwrap(c.option(want))
	from, _ := unwrap(c.option(got))
	ws, ok := to.(*Tuple)
	gs, several := from.(*Tuple)
	if !ok || !several || len(ws.Elems) != len(gs.Elems) {
		return nil, nil
	}
	for i, w := range ws.Elems {
		g := gs.Elems[i]
		if !known(w) || !known(g) || isParam(w) || isParam(g) || identical(w, g) {
			continue
		}
		_, optional := unwrap(w)
		_, already := unwrap(g)
		numbers := isNumber(c.under(w)) && isNumber(c.under(g))
		pointed := identical(deref(w), g) || identical(w, deref(g))
		if numbers || pointed || optional && !already || some && (c.isSum(w) || c.isInterface(w)) {
			return w, g
		}
		if to, from := pointerInC(c.under(w)), pointerInC(c.under(g)); to != nil && from != nil && !identical(to, from) {
			return w, g
		}
	}
	return nil, nil
}

// listsOthers reports the values that an `unsafe` block x ends with, if V does not convert one to what the function gives.
func (c *checker) listsOthers(x syntax.Expr, want, got Type) bool {
	to, _ := unwrap(c.option(want))
	ws, ok := to.(*Tuple)
	gs, several := got.(*Tuple)
	if !ok || !several || len(ws.Elems) != len(gs.Elems) {
		return false
	}
	if c.endsInOption(ws) && c.endsInOption(gs) {
		c.errorf(x, "mismatch", "V cannot return several values from an `unsafe` block if the last one is an option: write `return` inside of the block")
		return true
	}
	for i, w := range ws.Elems {
		g := gs.Elems[i]
		if !known(w) || !known(g) || isParam(w) || isParam(g) || identical(w, g) || g == IntLit || g == FloatLit {
			continue
		}
		numbers := isNumber(c.under(w)) && isNumber(c.under(g)) && c.under(w) != c.under(g)
		if numbers || c.isSum(w) || c.isInterface(w) || identical(w, deref(g)) {
			c.errorf(x, "mismatch", "return value: expected `"+c.fmt(want)+"`, not `"+c.fmt(settled(got))+"`: V does not convert `"+c.fmt(g)+"` to `"+c.fmt(w)+"` in an `unsafe` block")
			return true
		}
	}
	return false
}

// stepsReference reports the operator op on `*x`, in at, if x goes through a list of references: V changes the reference there.
func (c *checker) stepsReference(at syntax.Node, x syntax.Expr, op syntax.Kind) bool {
	id, ok := bare(x).(*syntax.Ident)
	if !ok || !c.plainlyOrUnsafe() {
		return false
	}
	o, _ := c.local(Plain(id.Name))
	if o == nil || !o.ref || !o.turns {
		return false
	}
	p, ok := c.under(o.Type).(*Pointer)
	if !ok || !isNumber(c.under(p.Elem)) && c.under(p.Elem) != String {
		return false
	}
	instead := id.Name + op.String()
	if op != syntax.Inc && op != syntax.Dec {
		instead = id.Name + " " + op.String() + " ..."
	}
	c.rule(at, Error, "operand", "V follows `"+id.Name+"` already here, so `*"+id.Name+"` is not what it points to: write `"+instead+"`")
	return true
}

// losesValue reports r, of type t, that x gets if it goes through a list of references to elem: V does not follow x then.
func (c *checker) losesValue(at syntax.Node, x *syntax.Ident, r syntax.Expr, elem, t Type) bool {
	if isAddress(c.under(t)) || !c.plainlyOrUnsafe() {
		return false
	}
	instead := ", as in `unsafe { *" + x.Name + " = " + c.text(r) + " }`"
	switch u := c.under(elem).(type) {
	case *Basic, *Array:
	case *Map: // V does not take this for one
		instead = ""
	case *Named:
		if o := c.w.decl(c.pkg, u); o == nil || o.Kind != EnumObj && o.Kind != StructObj && o.Kind != SumObj && o.Kind != InterfaceObj || isA[*syntax.StructLit](bare(r)) {
			return false
		}
	default:
		return false
	}
	c.rule(at, Error, "assign", "V loses this value, for the elements are references: give it to what `"+x.Name+"` points to"+instead)
	return true
}

// addsToOption reports x, an option of type t that op changes with r. V looks at the type that it is declared with, also where it is known
// to have a value.
func (c *checker) addsToOption(x, r syntax.Expr, op syntax.Kind, t Type) bool {
	of := c.option(t)
	if !isOption(of) && c.isCast(x) {
		of = c.option(c.whole(x))
	}
	if !isOption(of) || len(c.tparams) > 0 {
		return false
	}
	if isOption(c.option(c.typeQuietly(x))) {
		c.mustUnwrap(x, of)
		return true
	}
	name := strings.TrimSuffix(op.String(), "=")
	c.rule(x, Error, "operand", "`"+op.String()+"` does not go with an option, also where it is known to have a value: write `"+c.text(x)+" = "+c.text(x)+" "+name+" "+c.text(r)+"`")
	return true
}

// pointerInC returns the pointer that t is in C, nil if it is something else.
func pointerInC(t Type) Type {
	switch t {
	case Byteptr:
		return &Pointer{U8}
	case Charptr:
		return &Pointer{Char}
	case Voidptr:
		return t
	}
	if p, ok := t.(*Pointer); ok {
		return p
	}
	return nil
}

func (c *checker) forIn(s *syntax.ForIn) {
	if s.Comptime && c.raw != nil {
		defer func(lax bool) { c.lax = lax }(c.lax)
		c.lax = true
	}
	sc := c.open(s)
	sc.loop, sc.thin = true, true
	defer c.close(sc)
	failed := false // about what it iterates over
	made := false   // the values are not elements of a list, but what next() returns
	bind := func(i int, t Type) {
		if i >= len(s.Vars) {
			return
		}
		v := s.Vars[i]
		if n := Plain(v.Name.Name); n != "_" && !s.Comptime {
			if len(s.Vars) == 1 && c.hidden(n) != nil || len(s.Vars) > 1 && c.loopRedefines(n) || i > 0 && n == Plain(s.Vars[0].Name.Name) {
				c.errorf(v.Name, "redefined", "`"+n+"` is already defined")
			} else if o := c.pkg.Lookup(n); o != nil && o.Kind == ConstObj {
				c.errorf(v.Name, "redefined", "`"+n+"` is already the name of a constant")
			}
		}
		c.loopRules(s, i)
		o := c.bind(v.Name, VarObj, settle(t), v.Mut)
		o.Node = v
		o.ref, o.turns = v.Mut && !made, true
		o.used = failed || s.Comptime
	}
	named := false // the type of the list has a name
	// value declares the variable for the elements, which are references when
	// the list is one.
	value := func(t Type, byRef bool) {
		i := len(s.Vars) - 1
		p, ptr := c.under(t).(*Pointer)
		_, opt := c.under(t).(*Option)
		boxed := ptr && !byRef && !s.Comptime && i >= 0 && s.Vars[i].Mut && c.isStruct(p.Elem) && isA[*Pointer](t) // the name of one stays
		if boxed {
			t = p.Elem
		}
		if byRef && t != nil && !ptr && !opt && i >= 0 && (named || !s.Vars[i].Mut) {
			t = &Pointer{settle(t)}
		}
		bind(i, t)
		if i < 0 {
			return
		}
		o, _ := c.local(Plain(s.Vars[i].Name.Name))
		if o == nil {
			return
		}
		o.inner, o.boxed, o.entry = byRef && s.Vars[i].Mut, boxed, boxed && isA[*Map](c.base(c.typeQuietly(s.X)))
		if byRef && ptr {
			o.ref = false // it is the reference that is in the list
		}
		_, slice := bare(s.X).(*syntax.Index) // which is not what it is of
		o.far = o.inner && !ptr && !opt && !slice
		c.farther = c.farther || o.far
		if id, ok := s.X.(*syntax.Ident); ok && !ptr { // `for mut row in &rows { for x in row {`
			list, _ := c.local(Plain(id.Name))
			o.ref = o.ref || list != nil && list.inner // V takes x for a reference too
		}
	}
	if s.Comptime {
		c.comptimeFor(s, bind)
		return
	}
	told := c.told()
	c.typeless(s.X)
	if r, ok := s.X.(*syntax.Range); ok {
		c.takesRange(s.X)
		if isShort(r.Lo) && (r.Hi == nil || isShort(r.Hi)) {
			c.whichEnum(r.Lo)
		}
	}
	t := c.gives(s.X, nil)
	switch bare(s.X).(type) {
	case *syntax.ArrayType, *syntax.MapType:
		c.errorf(s.X, "for", "`"+c.text(s.X)+"` is a type: there is nothing in it to go through")
	}
	if isA[*syntax.Lambda](bare(s.X)) {
		c.rule(s.X, Error, "for", "cannot iterate over a function")
	}
	c.overRange(s)
	failed = c.failed(told)
	var key, val Type // nil when it is not known what is iterated over
	byRef := false
	if r, isRange := s.X.(*syntax.Range); isRange {
		if !failed {
			c.integers(r, c.info.typeOf(r.Lo), c.info.typeOf(r.Hi))
			c.countsOver(r, c.info.typeOf(r.Lo), c.info.typeOf(r.Hi))
		}
		val = settle(t)
		if a, ok := t.(*Array); ok {
			val = settle(a.Elem)
		}
	} else {
		if r, ok := t.(*Result); ok {
			c.mustUnwrap(s.X, r)
		}
		if inner, wrapped := unwrap(t); wrapped {
			if _, may := t.(*Option); may && !failed && known(inner) {
				switch c.under(deref(inner)).(type) {
				case *Array, *Fixed: // none of it is an empty list
				default:
					c.rule(s.X, Error, "for", "cannot iterate over `"+c.fmt(t)+"`, which can be `none`: write what it is then with `or`")
				}
			}
			t = inner
		}
		_, named = t.(*Named)
		u := c.base(t)
		switch u.(type) {
		case *Array, *Fixed, *Map:
			if len(s.Vars) > 0 && s.Vars[len(s.Vars)-1].Mut {
				if list, ok := u.(*Fixed); ok && list.Packed {
					c.errorf(s.Vars[len(s.Vars)-1].Name, "for", "the elements of a packed array share their bytes, so they are changed by their index, as in `"+c.text(s.X)+"[i] = ...`")
				}
				c.changedInLoop(s.Vars[len(s.Vars)-1], s.X, t)
				if c.shares() {
					c.loopedUnlocked(s.X)
				}
			}
		}
		switch u := u.(type) {
		case *Array:
			key, val, byRef = Int, u.Elem, c.pointsTo(s.X, t)
		case *Fixed:
			key, val, byRef = Int, u.Elem, c.pointsTo(s.X, t)
		case *Map:
			key, val, byRef = u.Key, u.Val, c.pointsTo(s.X, t)
			if len(s.Vars) == 1 && s.Vars[0].Name.Name != "_" {
				c.errorf(s.Vars[0].Name, "for", "a map gives two values: `for key, value in m`")
			}
		case *Basic:
			switch {
			case u == String:
				key, val = Int, U8
				if n := len(s.Vars); n > 0 && s.Vars[n-1].Mut {
					c.changedInLoop(s.Vars[n-1], s.X, t)
				}
			case isNumber(u):
				c.errorf(s.X, "for", "cannot iterate over `"+c.fmt(t)+"`, use a range such as `0 .. n`")
			case u == Bool:
				c.errorf(s.X, "for", "cannot iterate over `bool`")
			case u == Voidptr || u == Nil || u == None:
				c.rule(s.X, Error, "for", "cannot iterate over `"+c.fmt(t)+"`")
			}
		case *Fn:
			c.uncalled(s.X, u)
		case *Chan, *Thread:
			c.notIterable(s.X, t)
		case *Named:
			if m, f := c.member(u, "next"); f == present {
				key, made = Int, true
				if fn, ok := m.Type.(*Fn); ok {
					val, _ = unwrap(fn.Ret)
					c.iterates(s.X, fn)
					if m.Obj != nil {
						if c.bodiless(m.Obj) && c.ruled() {
							c.errorf(s.X, "body", "this calls `next`, which has no body")
						}
						if d, ok := m.Obj.Node.(*syntax.FnDecl); ok && len(d.TypeParams) > 0 && !slices.ContainsFunc(receiverIdents(d), func(id *syntax.Ident) bool { return id != nil }) {
							c.rule(s.X, Error, "for", "the method `next` of this has type parameters, and nothing tells a `for` what they are")
						}
					}
				}
			} else if f == absent {
				c.notIterable(s.X, t)
			}
		}
	}
	if len(s.Vars) > 1 {
		bind(0, key)
	}
	if val == nil && len(s.Vars) > 0 {
		if any := c.elemChoices(s.X); any != nil {
			c.narrow([]cast{{path: Plain(s.Vars[len(s.Vars)-1].Name.Name), any: any}}, s.Body.Pos())
		}
	}
	value(val, byRef)
	if r, ok := s.X.(*syntax.Range); ok && len(s.Vars) == 1 {
		if _, ok := c.constInt(r.Lo); ok {
			if o, _ := c.local(Plain(s.Vars[0].Name.Name)); o != nil {
				o.count = true
			}
		}
	}
	_, ptr := c.under(val).(*Pointer)
	if _, isMap := c.base(t).(*Map); isMap && byRef && !ptr && len(s.Vars) > 0 && !isOption(c.under(val)) {
		v := s.Vars[len(s.Vars)-1]
		if o, _ := c.local(Plain(v.Name.Name)); o != nil && v.Mut {
			o.lent = true
		}
	}
	c.blockIn(s.Body, place{loop: true, unseen: c.place.unseen})
}

// iterates reports x, whose method `next` is fn, if that is not one that a `for` can go through.
func (c *checker) iterates(x syntax.Expr, fn *Fn) {
	opt, ok := fn.Ret.(*Option)
	switch {
	case fn.Ret != nil && !ok && (fn.Ret == Void || known(fn.Ret)):
		c.rule(x, Error, "for", "the method `next` of this has to give an option, as `?int`, so that the loop ends")
	case ok && isA[*Tuple](opt.Elem):
		c.rule(x, Error, "for", "the method `next` of this gives several values, and a `for` takes one: put them in a struct")
	}
}

// pointsTo reports whether x, of type t, is a pointer that was written as one,
// not a `mut` variable that V passes by reference.
func (c *checker) pointsTo(x syntax.Expr, t Type) bool {
	if id, ok := bare(x).(*syntax.Ident); ok {
		if o, _ := c.local(Plain(id.Name)); o != nil {
			if v, ok := o.Node.(*syntax.Binding); ok && v.Kind == syntax.KwShared || !o.inner && c.isReference(id) {
				return false
			}
		}
	}
	_, ok := c.under(t).(*Pointer)
	return ok
}

var comptimeKinds = map[string]string{
	"fields": "FieldData", "methods": "FunctionData", "values": "EnumData", "attributes": "VAttribute",
	"variants": "VariantData", "params": "FunctionParam",
}

func comptimeKind(name string) bool {
	for _, k := range comptimeKinds {
		if k == name {
			return true
		}
	}
	return false
}

func (c *checker) comptimeFor(s *syntax.ForIn, bind func(int, Type)) {
	c.goesThrough(s)
	if s.Body != nil && c.mute == 0 && c.onlyNames == 0 {
		c.inFor(s)
	}
	var t Type
	var of *typeValue
	some := false
	if sel, ok := s.X.(*syntax.Selector); ok {
		c.mute++
		of, _ = c.expr(sel.X, nil).(*typeValue)
		c.mute--
		if of != nil && sel.Sel.Name == "values" && len(s.Vars) == 1 { // each has the type of the enum
			c.narrow([]cast{{path: Plain(s.Vars[0].Name.Name) + ".value", t: of.T}}, s.Body.Pos())
		}
		if name := comptimeKinds[sel.Sel.Name]; name != "" {
			c.useMember(sel.Sel, &Member{})
			if o := c.w.Builtin.Lookup(name); o != nil {
				t = named(o, nil)
			}
		}
		some = of != nil && c.hasSome(of.T, sel.Sel.Name)
	} else { // 'a b'.fields(), or split
		c.mute++
		t = elemOf(c.base(c.value(s.X, nil)))
		c.mute--
		if call, ok := s.X.(*syntax.Call); ok {
			if sel, ok := call.Fn.(*syntax.Selector); ok {
				_, some = sel.X.(*syntax.StringLit)
			}
		}
	}
	bind(len(s.Vars)-1, t)
	known := len(c.tparams) == 0 && len(s.Vars) == 1 && s.Vars[0].Name.Name != "" && c.mute == 0 && c.onlyNames == 0
	from := 0
	if c.info != nil {
		from = len(c.info.diags)
	}
	defer func(old *each) { c.each = old }(c.each)
	if c.each = nil; known && some {
		c.each = &each{s.Vars[0].Name.Name, s.Body.Stmts}
	}
	// The body is compiled once per element, each time with other types.
	done := c.severally()
	c.unrolled++
	outer := c.ofEach
	if len(s.Vars) > 0 {
		c.ofEach = s.Vars[0].Name.Name
	}
	c.blockIn(s.Body, place{unseen: true})
	c.ofEach = outer
	c.unrolled--
	done()
	if sel, ok := s.X.(*syntax.Selector); known && ok {
		switch sel.Sel.Name {
		case "fields", "methods", "values", "variants":
			c.membersOf(s.Vars[0].Name.Name, t, s.Body, from)
		case "attributes":
			c.attrMembers(s.Vars[0].Name.Name, s.X, s.Body)
		}
	}
	if known && of != nil {
		c.inFields(s, of.T)
	}
}

// each is the variable of the `$for` whose body is being checked, and the statements of which V
// tells one by one if they depend on it. It checks the ones that do not as any other.
type each struct {
	name string
	list []syntax.Stmt
}

// refuses returns the name that is all that the last branch b of a `$if` calls, without arguments: a
// function that does not exist is how V's own modules refuse the types that they are not for.
func refuses(b *syntax.Block) syntax.Expr {
	if len(b.Stmts) != 1 {
		return nil
	}
	var x syntax.Expr
	switch s := b.Stmts[0].(type) {
	case *syntax.ExprStmt:
		x = s.X
	case *syntax.Return:
		if len(s.Results) == 1 {
			x = s.Results[0]
		}
	}
	if call, ok := x.(*syntax.Call); ok && len(call.Args) == 0 {
		return call.Fn
	}
	return nil
}

// inEach checks a statement in the body of a `$for`.
func (c *checker) inEach(s syntax.Stmt) {
	e := c.each
	defer func() { c.each = e }()
	c.each = nil
	if !slices.Contains(e.list, s) {
		c.stmt(s)
		return
	}
	if !hasWord(c.unit.File.Src[s.Pos():s.End()], e.name) || !dependsOn(s, e.name) {
		mute, onlyNames := c.mute, c.onlyNames
		c.mute, c.onlyNames = 0, 0
		c.stmt(s)
		c.mute, c.onlyNames = mute, onlyNames
		return
	}
	var bodies []*syntax.Block
	switch s := s.(type) {
	case *syntax.Block:
		bodies = append(bodies, s)
	case *syntax.For:
		bodies = append(bodies, s.Body)
	case *syntax.ForIn:
		if !s.Comptime {
			bodies = append(bodies, s.Body)
		}
	case *syntax.ExprStmt:
		if x, ok := s.X.(*syntax.If); ok && !x.Comptime {
			for _, b := range x.Branches {
				bodies = append(bodies, b.Body)
			}
		} else if x, ok := s.X.(*syntax.Match); ok && !x.Comptime {
			for _, b := range x.Branches {
				bodies = append(bodies, b.Body)
			}
		}
	}
	inner := &each{name: e.name}
	for _, b := range bodies {
		if b != nil {
			inner.list = append(inner.list, b.Stmts...)
		}
	}
	c.each = inner
	c.stmt(s)
}

// dependsOn reports whether s has something with a type that changes with the variable of a `$for`, called
// name: what the variable itself tells is always a text, a number and so on.
func dependsOn(s syntax.Stmt, name string) (yes bool) {
	syntax.Walk(s, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.ComptimeSelector, *syntax.ComptimeCall, *syntax.Sql:
			yes = true
		case *syntax.If:
			yes = yes || n.Comptime
		case *syntax.Match: // what V takes for types are numbers
			yes = yes || n.Comptime || n.Subject != nil && strings.HasPrefix(path(n.Subject), name+".")
		case *syntax.Selector: // in `T.values`, which V takes for a number as well
			yes = yes || path(n) == name+".value"
		case *syntax.ForIn:
			yes = yes || n.Comptime
		case *syntax.Binary:
			yes = yes || (n.Op == syntax.KwIs || n.Op == syntax.NotIs) && strings.HasPrefix(path(n.X), name+".")
		}
		return !yes
	})
	return yes
}

// hasWord reports whether the name is in the text, perhaps in a string.
func hasWord(text, name string) bool {
	for i := 0; ; {
		at := strings.Index(text[i:], name)
		if at < 0 {
			return false
		}
		if i += at; (i == 0 || !isWord(text[i-1])) && (i+len(name) == len(text) || !isWord(text[i+len(name)])) {
			return true
		}
		i += len(name)
	}
}

// hasSome reports whether a loop over the fields, the values or the variants of t surely has one.
func (c *checker) hasSome(t Type, of string) bool {
	n, ok := c.under(t).(*Named)
	if !ok || n.foreign() {
		return false
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Unsure {
		return false
	}
	switch of {
	case "fields":
		return o.Kind == StructObj && len(c.w.info(o).fields) > 0
	case "values":
		return o.Kind == EnumObj
	case "variants":
		return o.Kind == SumObj
	case "methods":
		some := false
		o.Pkg.methodsOf(n.receiver(), func(*Object) { some = true })
		return some
	}
	return false
}

// membersOf reports the members of the variable of a `$for`, of type t, that it does not have. What
// has been said of the body begins at from.
func (c *checker) membersOf(name string, t Type, body *syntax.Block, from int) {
	if t == nil || c.info == nil {
		return
	}
	told := c.info.diags[from:]
	var over syntax.Expr // the fields of its type, that a `$for` goes over
	syntax.Walk(body, func(n syntax.Node) bool {
		if s, ok := n.(*syntax.ForIn); ok && s.Comptime {
			if slices.ContainsFunc(s.Vars, func(v *syntax.Binding) bool { return v.Name.Name == name }) {
				return false
			}
			over = s.X
		}
		if f, ok := n.(*syntax.ComptimeSelector); ok {
			if sel, ok := f.Name.(*syntax.Selector); ok && path(sel.X) == name {
				if m, f := c.find(t, sel.Sel.Name, false); f == present && known(m.Type) && m.Type != String {
					c.rule(sel, Error, "comptime", "the name of a field is a text, and `"+path(sel)+"` is `"+c.fmt(m.Type)+"`: write `$("+name+".name)`")
				}
			}
		}
		sel, ok := n.(*syntax.Selector)
		if !ok || sel == over {
			return true
		}
		if id, ok := sel.X.(*syntax.Ident); ok && id.Name == name {
			if _, f := c.find(t, sel.Sel.Name, false); f == absent && sel.Sel.Name != "str" && sel.Sel.Name != "is_opt" &&
				!slices.ContainsFunc(told, func(d Diag) bool { return d.Span.P == sel.Sel.P }) {
				c.noMember(sel, sel.Sel, "no-member", "`"+c.fmt(t)+"` has no field `"+sel.Sel.Name+"`")
			}
		}
		return true
	})
}

// textUses marks the names in a stretch the parser does not understand, such as
// assembly or SQL, as used.
func (c *checker) textUses(s syntax.Span) {
	text := s.Text(c.unit.File.Src)
	for i := 0; i < len(text); {
		if !isWord(text[i]) {
			i++
			continue
		}
		j := i
		for j < len(text) && isWord(text[j]) {
			j++
		}
		word := text[i:j]
		if o, _ := c.local(word); o != nil {
			o.markUsed()
		} else {
			for _, im := range c.unit.Imports {
				if im.Name == word {
					c.usedImport(im)
				}
				for _, sym := range im.Decl.Syms {
					if sym.Name == word {
						c.usedImport(im)
					}
				}
			}
		}
		i = j
	}
}

// castsByMut reports whether V only casts x by a test with `mut`: `if mut x is T`. It is so for
// an interface that can change, and for what is inside of one, but not for err.
func (c *checker) castsByMut(x syntax.Expr) bool {
	for {
		switch y := x.(type) {
		case *syntax.Paren:
			x = y.X
		case *syntax.Selector:
			x = y.X
		case *syntax.Index:
			x = y.X
		case *syntax.Ident:
			o, _ := c.local(Plain(y.Name))
			return o != nil && o.Mut && !o.Magic && c.isInterface(o.Type)
		default:
			return false
		}
	}
}

// isInterface reports whether t is an interface, or can be one as nothing is known of it.
func (c *checker) isInterface(t Type) bool {
	n, ok := c.base(t).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	return o == nil || o.Kind == InterfaceObj
}

// casting returns the smart casts that hold when cond is true, or when it is
// false. V does not look behind a `!`.
func (c *checker) casting(cond syntax.Expr, truth bool) []cast {
	switch x := cond.(type) {
	case *syntax.Ident: // both := a is T && b is T
		if len(c.conditions) == 0 {
			return nil
		}
		o, _ := c.local(Plain(x.Name))
		for _, k := range c.conditions {
			if k.of == o {
				return c.casting(k.x, truth)
			}
		}
	case *syntax.Paren:
		return c.casting(x.X, truth)
	case *syntax.Builtin:
		if (x.Kind == syntax.KwLikely || x.Kind == syntax.KwUnlikely) && len(x.Args) == 1 {
			return c.casting(x.Args[0], truth)
		}
	case *syntax.Binary:
		switch x.Op {
		case syntax.AndAnd:
			a, b := c.casting(x.X, truth), c.casting(x.Y, truth)
			if truth {
				return append(a, b...)
			}
		case syntax.OrOr:
			if !truth { // otherwise it is one or the other, which tells nothing
				return append(c.casting(x.X, truth), c.casting(x.Y, truth)...)
			}
		case syntax.KwIs, syntax.NotIs:
			p := asked(x.X)
			if p == "" || (x.Op == syntax.KwIs) != truth {
				return nil
			}
			e := *c.env
			e.c = nil
			t := e.typ(x.Y)
			if t == nil && e.isVariant(x.Y) { // the value is still one of the sum type
				if _, ok := x.X.(*syntax.Ident); !ok {
					return nil
				}
				return []cast{{path: p + oneVariant, t: e.typ(x.Y.(*syntax.Selector).X)}}
			}
			if t != nil && !c.isInterface(t) && c.castsByMut(x.X) {
				return nil
			}
			if id, ok := x.X.(*syntax.Ident); ok {
				o, _ := c.local(p)
				if o != nil && t == nil { // `x is $map` or, in a $for, `x is variant`
					if _, param := deref(o.Type).(*TypeParam); param {
						return nil
					}
				} else if o != nil && c.describes(o.Type) {
					p = Plain(id.Name) + ".typ"
				}
			}
			several, again := c.casts > 0 && c.isSeveral(x.X), c.narrowsAgain(x.X)
			return []cast{{path: p, t: t, split: several && !again, again: several && again && isA[*syntax.Index](bare(x.X))}}
		case syntax.Ne, syntax.Eq:
			of, nothing := besideNothing(x)
			if of != nil && (x.Op == syntax.Ne) == truth {
				if p := path(of); p != "" {
					c.mute++
					quiet := c.info
					c.info = nil
					t := c.expr(of, nil)
					c.info = quiet
					c.mute--
					if o, ok := t.(*Option); ok {
						if _, ptr := c.under(o.Elem).(*Pointer); ptr || nothing == syntax.KwNone {
							return []cast{{path: p, t: o.Elem, opened: true}}
						}
					}
				}
			}
		}
	}
	return nil
}

// oneVariant goes after the name of a variable that is known to have one of the named variants
// of its type: V does not ask a match for the others. It does for a field.
const oneVariant = ".(variant)"

// namesVariants reports whether t is a sum type with named variants.
func (c *checker) namesVariants(t Type) bool {
	n, ok := t.(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	return o != nil && o.Kind == SumObj && len(c.w.info(o).names) > 0
}

// describes reports whether t is what a `$for` gives to tell about a field, a variant or a
// parameter: `field is string` asks for the type of the field.
func (c *checker) describes(t Type) bool {
	n, ok := t.(*Named)
	return ok && n.Pkg == c.w.Builtin.Key && (n.Name == "FieldData" || n.Name == "VariantData" || n.Name == "FunctionParam")
}

// instantiate takes from the condition of a `$if` what the type parameters are if it is
// true: V checks the branch only for them.
func (c *checker) instantiate(cond syntax.Expr) {
	switch x := cond.(type) {
	case *syntax.Paren:
		c.instantiate(x.X)
	case *syntax.Binary:
		switch x.Op {
		case syntax.AndAnd:
			c.instantiate(x.X)
			c.instantiate(x.Y)
		case syntax.KwIs:
			e := *c.env
			e.c = nil
			c.instanceOf(e.typ(x.X), e.typ(x.Y))
		}
	}
}

func (c *checker) instanceOf(param, t Type) {
	if p, ok := param.(*TypeParam); ok && t != nil {
		if c.info != nil {
			c.info.tells(p.Name, t)
			if c.info.plain {
				return
			}
		}
		all := map[string]Type{p.Name: t}
		for name, t := range c.instance {
			if name != p.Name {
				all[name] = t
			}
		}
		c.instance = all
	}
}

// leaving returns the type that a value of type t has after a branch that tells what a type
// parameter is, nil if it is only true there. outer is what was told before the branch.
func (c *checker) leaving(t Type, outer map[string]Type) Type {
	for name, is := range c.instance {
		if _, before := outer[name]; !before && known(is) && has(t, func(t Type) bool { return known(t) && identical(t, is) }) {
			return nil
		}
	}
	return t
}

// isNothing reports whether x is `none`, or `nil`, that an option can be compared to as well.
func isNothing(x syntax.Expr) bool {
	l, ok := x.(*syntax.Lit)
	return ok && (l.Kind == syntax.KwNone || l.Kind == syntax.KwNil)
}

// besideNothing returns what x compares to `none` or `nil`, on any side, and which of them it is.
func besideNothing(x *syntax.Binary) (of syntax.Expr, nothing syntax.Kind) {
	switch {
	case isNothing(x.Y):
		return x.X, x.Y.(*syntax.Lit).Kind
	case isNothing(x.X):
		return x.Y, x.X.(*syntax.Lit).Kind
	}
	return nil, 0
}

// emptied is the smart cast of x where `x == none` is true, or `x != none` false: it has no
// type yet.
func (c *checker) emptied(cond syntax.Expr, truth bool) []cast {
	if x, ok := bare(cond).(*syntax.Binary); ok && (x.Op == syntax.Eq && truth || x.Op == syntax.Ne && !truth) {
		if of, nothing := besideNothing(x); nothing == syntax.KwNone && path(of) != "" {
			return []cast{{path: path(of), anew: true, empty: true}}
		}
	}
	return nil
}

// narrows reports whether x is a condition that a smart cast can come from.
func (c *checker) narrows(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Ident: // another one
		if len(c.conditions) == 0 {
			return false
		}
		o, _ := c.local(Plain(x.Name))
		return o != nil && slices.ContainsFunc(c.conditions, func(k condition) bool { return k.of == o })
	case *syntax.Paren:
		return c.narrows(x.X)
	case *syntax.Unary:
		return x.Op == syntax.Not && c.narrows(x.X)
	case *syntax.Binary:
		switch x.Op {
		case syntax.KwIs, syntax.NotIs:
			return true
		case syntax.AndAnd, syntax.OrOr:
			return c.narrows(x.X) || c.narrows(x.Y)
		case syntax.Eq, syntax.Ne:
			return isNothing(x.Y) || isNothing(x.X)
		}
	}
	return false
}

// asks reports whether the condition x is about the type of the variable at a place.
func asks(x syntax.Expr, at int) bool {
	switch x := x.(type) {
	case *syntax.Paren:
		return asks(x.X, at)
	case *syntax.Unary:
		return asks(x.X, at)
	case *syntax.Binary:
		switch x.Op {
		case syntax.AndAnd, syntax.OrOr:
			return asks(x.X, at) || asks(x.Y, at)
		case syntax.KwIs, syntax.NotIs, syntax.Eq, syntax.Ne:
			return x.X.Pos() == at && path(x.X) != "" && (isNothing(x.Y) || x.Op == syntax.KwIs || x.Op == syntax.NotIs)
		}
	}
	return false
}

// lasting reports whether nothing can change what the condition x depends on: V does not
// take smart casts from a variable that holds another one.
func (c *checker) lasting(x syntax.Expr) bool {
	lasts := true
	var visit func(syntax.Node) bool
	visit = func(n syntax.Node) bool {
		var of syntax.Expr
		switch n := n.(type) {
		case *syntax.Ident:
			if o, _ := c.local(Plain(n.Name)); o != nil && o.Mut {
				lasts = false
			}
		case *syntax.Unary:
			lasts = lasts && n.Op != syntax.Star
		case *syntax.Selector:
			of = n.X
		case *syntax.Index:
			of = n.X
		}
		if of != nil && lasts {
			_, ptr := c.under(c.typeQuietly(of)).(*Pointer)
			lasts = !ptr
		}
		if s, ok := n.(*syntax.Selector); ok { // the name of a field is not that of a variable
			syntax.Walk(s.X, visit)
			return false
		}
		return lasts
	}
	syntax.Walk(x, visit)
	return lasts
}

func (c *checker) ifExpr(x *syntax.If, want Type, valued bool) Type {
	if valued && x.Comptime {
		c.givesNothing(x)
	}
	var result Type
	typed := false
	several := c.several == syntax.Expr(x)
	_, many := want.(*Tuple)
	values := tails{several: several || many}
	outer := c.instance
	var first *syntax.Block // the one that says the type, if nothing else does
	letters := true         // the characters that the branches give are written there
	compiled := true        // the branch that is being read, for sure
	join := func(b *syntax.Block) {
		if !valued {
			p := c.place.inner()
			p.stays, p.unseen = x.Comptime, p.unseen || !compiled
			c.blockIn(b, p)
			return
		}
		if len(b.Stmts) == 0 && len(x.Branches) > 1 && !x.Comptime {
			c.block(b)
			c.endsWith(&values, b, Void)
			return
		}
		wanted := c.wanted(b, want, result)
		c.lines = several
		t, ends := c.blockValue(b, wanted)
		t = c.leaving(t, outer)
		if ends || x.Comptime && t == nil { // the files for a flag may be the ones that tell
			return
		}
		c.endsWith(&values, b, t)
		values.lines = values.lines || len(b.Stmts) > 1
		letters = letters && (t != Rune || endsInRune(b))
		both, plain := c.unlike(first, b, t)
		switch {
		case !typed:
			if result, typed = t, true; want == nil && !x.Comptime {
				first = b
			}
		case both != nil:
			result, first = both, plain
		case letters && (result == U8 && t == Rune || result == Rune && t == U8):
			result = U8
		case result == IntLit && ranks[t] != 0: // the first number counts, although it is only written
			result = Int
		default:
			result = c.join(&values, earlier(result, want, t), t, want == nil)
		}
	}
	fails := false    // the branch before leaves an error
	gone := false     // V does not get to the next branches of a $if
	forTypes := true  // no condition of a $if up to here asks about the platform or a flag
	var before []cast // what follows from the earlier conditions being false
	left := c.limits  // what the type parameters can be if no condition up to here is true
	for i, b := range x.Branches {
		live := project.Yes
		if x.Comptime {
			live = BranchTruth(x, i, c.w.Target)
			compiled = live == project.Yes
			// Whether the type can be that of this branch: if not, a quiet checker has nothing to do.
			tells := live != project.No && BranchTruth(x, i, c.w.Target.Usual()) != project.No
			if !tells && c.info == nil && c.mute > 0 {
				continue
			}
			if b.Cond != nil {
				c.asksNow(b.Cond)
				c.comptimeCond(b.Cond)
				if !gone {
					c.flag(b.Cond)
				}
				gone = gone || live == project.Yes
				forTypes = forTypes && ofTypes(c.unit.File.Src[b.Cond.Pos():b.Cond.End()])
			}
			if c.given != nil {
				truth := c.holds(b.Cond)
				if truth == project.Yes {
					s := c.open(b)
					s.thin = true
					join(b.Body)
					c.close(s)
				}
				if truth != project.No { // nor does V look at the others if it cannot tell
					break
				}
				continue
			}
			if c.raw != nil {
				var in map[string]*limit
				if in, left = c.branchLimits(b.Cond, left); live == project.Yes || forTypes {
					c.inBranch(b, in, func() { join(b.Body) })
				}
				continue
			}
			body := func() {
				s, instance := c.open(b), c.instance
				s.thin = true
				if b.Cond != nil {
					c.narrow(c.casting(b.Cond, true), b.Cond.End())
					c.instantiate(b.Cond)
				}
				join(b.Body)
				c.instance = instance
				c.close(s)
			}
			if live == project.Yes {
				body()
				continue
			}
			was, old := typed, result
			if forTypes {
				done := c.severally()
				if b.Cond == nil && i > 0 && len(c.tparams) > 0 {
					c.refusal = refuses(b.Body)
				}
				body()
				done()
			} else {
				c.asleep(body)
			}
			if !tells || result == nil {
				typed, result = was, old
			}
			continue
		}
		s := c.open(b)
		s.branch, s.thin = int32(b.Pos())+1, b.Cond == nil && !fails
		if b.Cond == nil && i > 0 {
			s.branch = int32(x.Branches[i-1].Pos()) + 1
		}
		c.narrow(before, b.Pos())
		switch cond := b.Cond.(type) {
		case nil:
			if fails {
				c.magic("err", c.ierror(), b.Body)
			}
			join(b.Body)
		case *syntax.Guard:
			fails = hasError(cond.X, c.guard(cond))
			join(b.Body)
		default:
			if c.fn != nil && len(c.fn.own) > 0 {
				c.genericCond(cond)
			}
			fails = false
			c.condition(cond, "if")
			c.enclosedCond(cond, "if")
			c.alwaysSo(cond)
			c.saysMut(cond, true)
			c.narrow(unwrapped(c.casting(cond, true), cond, true), cond.End())
			c.narrow(c.emptied(cond, true), cond.End())
			join(b.Body)
		}
		c.close(s)
		if i+1 == len(x.Branches) && i > 0 && b.Cond != nil && c.stops(b.Body.Stmts, false) {
			c.saysMut(b.Cond, false)
		}
		if b.Cond != nil && i+1 < len(x.Branches) {
			c.saysMut(b.Cond, false)
			casts := c.casting(b.Cond, false)
			if len(x.Branches) == 2 && x.Branches[1].Cond == nil {
				casts = unwrapped(casts, b.Cond, false)
			}
			before = append(append(before, casts...), c.emptied(b.Cond, false)...)
		}
	}
	if !valued {
		return Void
	}
	if !x.Comptime {
		if values.clash > 0 && want == nil {
			if all := c.covering(&values); all != nil {
				result, values.clash = all, 0
			}
		}
		c.gathered(x, &values, want)
	}
	return result
}

// unlike reports what is an option in a branch and not in b, another one, where V does not make
// an option of the rest: an element of a list, or one of several values. t is the type of b.
// It returns that of both then, and the branch with plain values.
func (c *checker) unlike(a, b *syntax.Block, t Type) (both Type, plain *syntax.Block) {
	if a == nil || c.info == nil {
		return nil, nil
	}
	if all, others := severalOf(a), severalOf(b); len(all) > 0 && len(all) == len(others) {
		tup := &Tuple{}
		for i, x := range all {
			y := others[i]
			tx, ty := c.option(c.info.typeOf(x)), c.option(c.info.typeOf(y))
			_, may := unwrap(tx)
			_, mayToo := unwrap(ty)
			isPlain := func(t Type) bool { return known(t) && t != None && t != Nil && t != Void && !c.isError(t) }
			switch {
			case may && !mayToo && isPlain(ty) && !converted(x):
				c.unhandled(x, tx)
				tx, plain = ty, b
			case mayToo && !may && isPlain(tx) && !converted(y):
				c.unhandled(y, ty)
				plain = a
			default:
				tx = c.merge(tx, ty)
			}
			tup.Elems = append(tup.Elems, tx)
		}
		if plain == nil {
			return nil, nil
		}
		return tup, plain
	}
	list := literalOf(a)
	if list == nil {
		return nil, nil
	}
	o, ok := c.info.typeOf(list.Elems[0]).(*Option)
	elem := elemOf(c.under(t))
	if l := literalOf(b); l != nil {
		elem = settle(c.info.typeOf(l.Elems[0]))
	}
	if !ok || !known(elem) || isOption(elem) || elem == None || !c.assignable(o.Elem, elem) {
		return nil, nil
	}
	for _, e := range list.Elems {
		c.assign(e, o.Elem, c.info.typeOf(e), "element")
	}
	return &Array{o.Elem}, b
}

// converted reports whether x is written with its type, as in ?int(1): V says that the branches
// are not alike then, and not that an error is not handled.
func converted(x syntax.Expr) bool {
	call, ok := x.(*syntax.Call)
	return ok && isCast(call)
}

// severalOf returns the values that a block ends with, if there are more than one.
func severalOf(b *syntax.Block) []syntax.Expr {
	if n := len(b.Stmts); n > 0 {
		if r, ok := b.Stmts[n-1].(*syntax.Return); ok && r.Bare() {
			return r.Results
		}
	}
	return nil
}

// literalOf returns the list that a block ends with, if it is written there and has something.
func literalOf(b *syntax.Block) *syntax.ArrayLit {
	if n := len(b.Stmts); n > 0 {
		if s, ok := b.Stmts[n-1].(*syntax.ExprStmt); ok {
			if l, ok := s.X.(*syntax.ArrayLit); ok && len(l.Elems) > 0 {
				return l
			}
		}
	}
	return nil
}

// wanted is the type expected from a branch, given the one that is expected from all of
// them and what the branches before it have.
func (c *checker) wanted(b *syntax.Block, want, result Type) Type {
	if n, ok := c.under(result).(*Named); want != nil && ok && isShortBlock(b) {
		if o := c.w.decl(c.pkg, n); o != nil && o.Kind == EnumObj {
			return result // the others say which enum of a sum type
		}
	}
	if want == nil {
		return result
	}
	return want
}

// genericCond reports `if T is int`, which only the compiler can answer.
func (c *checker) genericCond(x syntax.Expr) {
	for {
		b, ok := x.(*syntax.Binary)
		if !ok {
			return
		}
		id, ok := b.X.(*syntax.Ident)
		if ok && b.Op == syntax.KwIs && slices.ContainsFunc(c.fn.own, func(p *syntax.Ident) bool { return p.Name == id.Name }) {
			c.errorf(id, "condition", "`"+id.Name+"` is a type parameter: ask what it is with `$if`")
		}
		x = b.X
	}
}

func (c *checker) ierror() Type {
	if o := c.w.Builtin.names["IError"]; o != nil {
		return named(o, nil)
	}
	return nil
}

// endsInRune reports whether the value of a block is a character such as `a`.
func endsInRune(b *syntax.Block) bool {
	s, ok := b.Stmts[len(b.Stmts)-1].(*syntax.ExprStmt)
	if !ok {
		return false
	}
	l, ok := s.X.(*syntax.Lit)
	return ok && l.Kind == syntax.Rune
}

// merge is the type of a value that has type a on one path and b on another, as V
// chooses it: the first one, unless it is a plain number or a variant of the other.
func (c *checker) merge(a, b Type) Type {
	if t := c.translated(a, b); t != nil {
		return t
	}
	switch {
	case a == nil || b == nil:
		return nil
	case a == Nil:
		return b
	case b == Nil:
		return a
	case a == None:
		return optional(b)
	case b == None:
		return optional(a)
	case identical(a, b):
		return a
	case a == Void || b == Void:
		return nil
	}
	if ta, ok := a.(*Tuple); ok {
		tb, ok := b.(*Tuple)
		if !ok || len(ta.Elems) != len(tb.Elems) {
			return nil
		}
		t := &Tuple{}
		for i := range ta.Elems {
			t.Elems = append(t.Elems, c.merge(ta.Elems[i], tb.Elems[i]))
		}
		return t
	}
	if isNumber(c.under(a)) && isNumber(c.under(b)) {
		if a == IntLit || a == FloatLit && isFloat(c.under(b)) || b != IntLit && b != FloatLit && plain(a) && !plain(b) {
			return b
		}
		return a
	}
	first := c.assignable(a, b)
	if c.isSum(b) && !(first && c.isSum(a)) && c.assignable(b, a) {
		return b
	}
	if first {
		return a
	}
	if _, fails := a.(*Result); fails && c.isError(b) {
		return a
	}
	if _, fails := b.(*Result); fails && c.isError(a) {
		return b
	}
	return nil
}

// translated is the type of two numbers in a module that was C, by the rules of C: they
// count at least as an int, also a bool and an enum. It is nil for anything else.
func (c *checker) translated(a, b Type) Type {
	if !c.unit.File.Translated {
		return nil
	}
	promoted := func(t Type) (Type, numClass, int) {
		u := settle(c.under(t))
		kind, bits := numeric(u)
		if n := c.enumOf(u); n != nil {
			u, kind, bits = Int, signed, 32
			o := c.w.decl(c.pkg, n)
			if d, ok := o.Node.(*syntax.EnumDecl); ok && d.Base != nil {
				u = c.w.envOf(o).typ(d.Base)
				kind, bits = numeric(u)
			}
		}
		if u == Bool || u == Char || kind != notNumber && bits < 32 {
			return Int, signed, 32
		}
		return u, kind, bits
	}
	a, x, bitsA := promoted(a)
	b, y, bitsB := promoted(b)
	switch {
	case x == notNumber || y == notNumber:
		return nil
	case x == float || y == float:
		if (x != float || a == F32) && (y != float || b == F32) {
			return F32
		}
		return F64
	case bitsB > bitsA || bitsA == bitsB && x == signed && y == unsigned:
		return b
	}
	return a
}

// earlier is the type that the first branches have where one of type t comes: a literal of
// theirs decides it, unless the type is expected from the outside.
func earlier(result, want, t Type) Type {
	if want == nil && t != result {
		return settle(result)
	}
	return result
}

// optional is the type of a value that has type t or is none.
func optional(t Type) Type {
	switch t.(type) {
	case *Option:
		return t
	case *Result, *Tuple, *typeValue, *moduleRef:
		return nil
	}
	if t == None || t == Void {
		return t
	}
	return &Option{settle(t)}
}

// plain reports whether t is one of the numbers that give way to any other type of
// another branch.
func plain(t Type) bool {
	return isNumber(t) && t != Rune && t != Char && t != Isize && t != Usize
}

func (c *checker) comptimeCond(x syntax.Expr) {
	switch x := x.(type) {
	case *syntax.BadExpr:
		if x.X != nil {
			c.comptimeCond(x.X)
		}
	case *syntax.Paren:
		c.comptimeCond(x.X)
	case *syntax.Unary:
		c.comptimeCond(x.X)
	case *syntax.Binary:
		if x.Op == syntax.AndAnd || x.Op == syntax.OrOr {
			c.comptimeCond(x.X)
			c.comptimeCond(x.Y)
			return
		}
		c.mute++
		c.expr(x, nil)
		c.mute--
	case *syntax.Ident:
		name := Plain(x.Name)
		o, _ := c.local(name)
		if o == nil {
			if o = c.pkg.Lookup(name); o != nil && o.Kind != ConstObj {
				o = nil
			}
		}
		if o != nil && !project.IsFlag(name) && c.w.Target.Flag(name) == project.Maybe { // a bool that V can compute
			c.value(x, nil)
			return
		}
		c.role(x, Flag, nil)
	case *syntax.Postfix: // flag ?
		if id, ok := x.X.(*syntax.Ident); ok {
			c.role(id, Flag, nil)
			return
		}
		c.comptimeCond(x.X)
	default:
		c.mute++
		c.expr(x, nil)
		c.mute--
	}
}

// hasError reports whether `err` says why x, which has type t, gave no value. An
// option does not tell.
func hasError(x syntax.Expr, t Type) bool {
	switch x := x.(type) {
	case *syntax.Paren:
		return hasError(x.X, t)
	case *syntax.Index: // a missing key
		_, isResult := t.(*Result)
		return t == nil || isResult
	case *syntax.Unary: // a closed channel
		return true
	}
	return !isOption(t)
}

// canFail reports whether V takes x for what may have no value, by how it is written.
func canFail(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Call:
		_, converts := x.Fn.(*syntax.PrefixType)
		return !converts
	case *syntax.ComptimeCall:
		return x.Runs()
	case *syntax.Index, *syntax.Ident, *syntax.Selector, *syntax.Unary, *syntax.BadExpr, *syntax.Paren: // the parser tells of the last one
		return true
	}
	return false
}

// guard types `a := x` in the condition of an if. It returns the type of x.
func (c *checker) guard(g *syntax.Guard) Type {
	c.sure = g.X
	t := c.gives(g.X, nil)
	if k, ok := c.findCast(path(g.X)); ok && k.plain && len(c.tparams) == 0 {
		c.rule(g.X, Error, "guard", "an `if` tells before that `"+c.text(bare(g.X))+"` is not `none`, so it cannot be tested with `:=`")
	}
	if _, wrapped := unwrap(c.option(t)); !wrapped && c.isCast(g.X) { // tested against none before
		c.ignored = path(g.X) // but what is known of `m` counts in `m[key]`
		t = c.typeQuietly(g.X)
		c.ignored = ""
		c.retype(g.X, t)
	}
	if c.optionBehind(t) == nil {
		t = c.option(t)
	}
	inner, wrapped := unwrap(t)
	if _, isMut := g.X.(*syntax.MutExpr); isMut { // which was told
	} else if !canFail(g.X) {
		c.errorf(g.X, "guard", "this is neither an option nor a result, so it cannot be tested with `:=`")
	} else if !wrapped && known(t) && t != Void {
		switch x := bare(g.X).(type) {
		case *syntax.Call, *syntax.Ident, *syntax.Selector, *syntax.Unary: // the rest may have a key that is missing
			of, unary := x.(*syntax.Unary)
			if _, isCall := x.(*syntax.Call); (isCall || len(c.tparams) == 0) && !(unary && of.Op == syntax.Arrow) { // a closed channel
				c.errorf(g.X, "guard", "`"+c.fmt(settle(t))+"` is neither an option nor a result, so it cannot be tested with `:=`")
			}
		}
	}
	tup, _ := inner.(*Tuple)
	c.counted(g, inner, wrapped)
	if wrapped && isVoid(inner) && slices.ContainsFunc(g.Vars, func(v *syntax.Binding) bool { return v.Name.Name != "_" }) {
		c.rule(g.Vars[0], Error, "guard", "`"+c.fmt(t)+"` has no value to keep: write `if _ := ...` to know only whether it failed")
	}
	for i, v := range g.Vars {
		vt := inner
		if len(g.Vars) > 1 {
			vt = nil
			if tup != nil && i < len(tup.Elems) {
				vt = tup.Elems[i]
			}
		}
		if vt == Void {
			vt = nil
		}
		if n := Plain(v.Name.Name); n != "_" && c.hidden(n) != nil {
			c.errorf(v.Name, "redefined", "`"+n+"` is already defined")
		}
		_, key := g.X.(*syntax.Index)
		if p, ok := vt.(*TypeParam); ok && !wrapped && !key { // it must be an option: `$if T is` may tell of what
			is, _ := c.castOf(p.Name)
			vt = nil
			if o, ok := is.(*Option); ok {
				vt = o.Elem
			}
		}
		o := c.bind(v.Name, VarObj, settle(vt), v.Mut)
		o.Node = v
	}
	return t
}

func (c *checker) condition(x syntax.Expr, where string) {
	if where != "for" {
		c.byItself(x)
	}
	told := c.told()
	t := c.gives(x, Bool)
	if c.failed(told) && c.fn != nil && slices.ContainsFunc(c.info.diags[told:], func(d Diag) bool { return d.Code == "undefined" && asks(x, d.Span.Pos()) }) {
		c.fn.lost = true
	}
	c.isBool(x, t, where)
}

// isBool reports x, of type t, the condition of a statement, if it is not a `bool`.
func (c *checker) isBool(x syntax.Expr, t Type, where string) {
	if c.uncalled(x, t) {
		return
	}
	if c.notBool(x, t) || len(c.tparams) > 0 && c.given == nil && c.raw == nil && c.isMany(t) {
		c.errorf(x, "condition", "the condition of `"+where+"` must be a `bool`, not `"+c.fmt(settle(t))+"`")
	} else if _, wrapped := unwrap(t); wrapped {
		c.mustUnwrap(x, t)
	}
}

func (c *checker) matchExpr(x *syntax.Match, want Type, valued bool) Type {
	if x.Comptime && c.raw != nil && c.paramOf(x.Subject) != "" {
		left := c.limits
		for _, b := range x.Branches {
			in := left
			if !b.Else {
				t := c.matchCond(x, b)
				c.raw.conds = append(c.raw.conds, t)
				in, left = c.whatIf(t, left)
			}
			c.inBranch(b, in, func() { c.block(b.Body) })
		}
		return nil
	}
	if is := c.typeAsked(x.Subject); x.Comptime && c.given != nil && is != nil {
		for _, b := range x.Branches {
			truth := project.Yes
			if t := (typeTest{}); !b.Else {
				truth = project.Maybe
				if c.typesIn(b.Conds, &t) {
					truth = c.is(is, t)
				}
			}
			if truth == project.No {
				continue
			}
			if truth == project.Maybe {
				return nil
			}
			defer c.close(c.open(b))
			if !valued {
				c.block(b.Body)
				return Void
			}
			t, _ := c.blockValue(b.Body, c.wanted(b.Body, want, nil))
			return t
		}
		return nil
	}
	var now *syntax.MatchBranch // the one that V takes of a `$match`
	if x.Comptime {
		if valued {
			c.matchesNothing(x)
		}
		c.decidesNow(x)
		if !c.silent() && c.given == nil && c.raw == nil && c.onlyNames == 0 {
			now, _ = c.decided(x)
		}
		c.mute++
		defer func(old bool) { c.dormant = old; c.mute-- }(c.dormant)
	}
	c.takesMut(x.Subject)
	rescued, free := c.rescues == x, false
	c.rescues = nil
	st := c.expr(x.Subject, nil)
	if rescued {
		if in, wrapped := unwrap(c.option(st)); wrapped {
			st, free = in, true
			defer func() { c.rescued = in }()
		}
	}
	if !x.Comptime {
		c.notModule(x.Subject, st)
	}
	if x.Mut && !c.silent() {
		c.mutable(x.Subject, "cast it as `mut`")
		s := c.open(x)
		s.thin = true
		defer c.close(s)
		c.letChange(x.Subject)
	}
	c.comparesReference(x, st)
	param, onType := st.(*typeValue)
	if x.Comptime && !onType && !ofTypes(c.unit.File.Src[x.Subject.Pos():x.Subject.End()]) {
		c.dormant = true
	}
	if onType {
		st = nil
		if !x.Comptime {
			c.matchesType(x)
		}
	}
	if r, ok := st.(*Result); ok && slices.ContainsFunc(x.Branches, func(b *syntax.MatchBranch) bool { return slices.ContainsFunc(b.Conds, isEnumVal) }) {
		c.mustUnwrap(x.Subject, r) // V does not know the type of `.x` then
	}
	p, narrows := path(x.Subject), asked(x.Subject)
	subject := c.base(st)
	var result Type
	typed, hasElse := false, false
	var first *syntax.Block // the one that says the type, if nothing else does
	_, many := want.(*Tuple)
	values := tails{strict: true, free: free, several: many || c.several == syntax.Expr(x), on: p}
	if lit, ok := bare(x.Subject).(*syntax.Lit); ok && lit.Kind == syntax.KwTrue {
		values.on = lit.Text
	}
	seen := map[string]bool{}
	_, byName := x.Subject.(*syntax.Ident)
	byName = byName && c.namesVariants(subject)
	var tested []Type
	complete := true // every branch was understood
	var taken cases
	odd := false // what the branches are for is not compared with the subject
	if !x.Comptime && !onType {
		c.enclosedCond(x.Subject, "match")
		odd = c.cannotMatch(x, st)
		c.afterElse(x)
	}
	if len(x.Branches) == 1 && x.Branches[0].Else && !x.Comptime {
		at := x.Branches[0].P
		c.errorf(syntax.Span{P: at, E: at + int32(len("else"))}, "exhaustive", "this match has nothing but an `else`")
	}
	for _, b := range x.Branches {
		if !valued && c.apart(b) {
			complete = false
			continue
		}
		s, instance := c.open(b), c.instance
		s.branch, s.thin = int32(x.Pos())+1, true
		hasElse = hasElse || b.Else
		var casts, each []cast
		for _, cond := range b.Conds {
			if v := c.pattern(cond, subject, len(b.Conds) == 1); v != nil {
				if len(b.Conds) > 1 {
					c.errorf(cond, "variant", "a branch for several variants cannot name what they hold")
				}
				c.takenCase(cond.(*syntax.Call).Fn, subject, nil, &taken)
				seen[v.Name] = true
				continue
			}
			if id, ok := cond.(*syntax.Ident); ok && c.bareValue(id, subject) {
				seen[Plain(id.Name)] = true
				continue
			}
			c.takesRange(cond)
			of := c.variantOf(cond, subject)
			if of != nil {
				c.typed = cond
			}
			c.branch = cond
			ct := c.expr(cond, st)
			if of != nil {
				c.ofAnotherSum(cond, of, subject)
				seen[cond.(*syntax.Selector).Sel.Name] = true
				c.takenCase(cond, subject, nil, &taken)
				continue
			}
			if !x.Comptime && !onType {
				c.readsBranch(cond, ct, st)
			}
			if ct == Void {
				c.noValue(cond)
				ct = nil
			}
			switch v := ct.(type) {
			case *typeValue:
				tested = append(tested, v.T)
				if narrows != "" {
					casts = append(casts, cast{path: narrows, t: v.T})
				}
				if v.T == nil {
					complete = false
				}
				if sum, ok := subject.(*Named); ok && !onType {
					c.checkVariant(cond, sum, v.T)
					c.farVariant(cond, st, v.T)
					c.cannotBe(cond, sum, v.T, false)
				}
				if !x.Comptime && !onType {
					c.notByType(cond, x.Subject, st, v.T)
					c.takenCase(cond, subject, v.T, &taken)
				}
			default:
				switch e := cond.(type) {
				case *syntax.EnumVal:
					seen[Plain(e.Name.Name)], seen["."+Plain(e.Name.Name)] = true, true
				case *syntax.Selector:
					seen[Plain(e.Sel.Name)] = true
				case *syntax.Lit:
					seen[e.Text] = true
				default:
					complete = false
				}
				if b, ok := c.under(st).(*Basic); ok && b.num == unsigned && ct == IntLit {
					c.inRange(cond, st, toOperate)
				}
				if r, ok := cond.(*syntax.Range); ok && !odd && !x.Comptime && c.info != nil {
					c.rangeCase(r, st)
				}
				if !x.Comptime {
					c.takenCase(cond, subject, nil, &taken)
					c.alwaysThis(x.Subject, cond, b != x.Branches[len(x.Branches)-1])
				}
				if ct == nil {
					if !isEnumVal(cond) { // it may be a type
						complete = false
						if narrows != "" {
							casts = append(casts, cast{path: narrows})
						}
					}
				} else if _, isRange := cond.(*syntax.Range); !isRange && !odd && st != nil && (!c.comparable(st, ct) && !c.unmixable(st, ct) || ct == None && c.neverNone(st) || c.neverMatches(x.Subject, cond, st, ct)) {
					c.errorf(cond, "mismatch", "cannot match `"+c.fmt(settle(ct))+"` against `"+c.fmt(settle(st))+"`")
				}
			}
		}
		if byName && !b.Else {
			c.narrow([]cast{{path: p + oneVariant, t: subject}}, b.Body.Pos())
		}
		if len(casts) > 0 && b == x.Branches[0] {
			c.asksCopy(x.Subject, true)
		}
		several := len(casts) > 0 && c.casts > 0 && c.isSeveral(x.Subject)
		if _, isName := bare(x.Subject).(*syntax.Ident); several && isName && !c.isCopy(x.Subject) {
			if several = false; c.isSum(c.whole(x.Subject)) { // V reads each branch with all the types that it has outside of this one
				casts = nil
			}
		}
		if len(casts) == 1 {
			casts[0].split = several
			c.narrow(casts, b.Body.Pos())
		}
		if len(casts) > 1 {
			one := cast{path: p, split: several}
			if named, ok := subject.(*Named); ok && len(casts) == len(b.Conds) {
				o := c.w.decl(c.pkg, named)
				if o != nil && o.Kind == SumObj {
					for _, k := range casts {
						one.any = append(one.any, k.t)
					}
					each = casts
				} else if o != nil && o.Kind == InterfaceObj {
					one.t = st
					for _, k := range casts {
						one.also = append(one.also, k.t)
					}
				}
			}
			c.narrow([]cast{one}, b.Body.Pos())
		}
		if onType && x.Comptime && len(casts) == 1 && len(b.Conds) == 1 {
			c.instanceOf(param.T, casts[0].t)
		}
		outer, told := c.matched, c.told()
		if values := enumValues(b.Conds); p != "" && len(values) > 0 {
			c.matched = &matched{p, values, outer}
		}
		dormant := c.dormant
		if b == now {
			c.dormant = false
			c.mute--
		}
		if valued {
			t, ends := c.blockValue(b.Body, c.wanted(b.Body, want, result))
			t = c.leaving(t, instance)
			if !ends {
				c.endsWith(&values, b.Body, t)
			}
			if !ends && len(b.Body.Stmts) > 0 {
				if !typed {
					if result, typed = t, true; want == nil && !x.Comptime {
						first = b.Body
					}
				} else if both, plain := c.unlike(first, b.Body, t); both != nil {
					result, first = both, plain
				} else {
					result = c.join(&values, earlier(result, want, t), t, want == nil)
				}
			}
		} else if x.Comptime && !c.dormant && b != now {
			c.mute--
			done := c.severally()
			c.block(b.Body)
			done()
			c.mute++
		} else {
			c.block(b.Body)
		}
		if b == now {
			c.dormant = dormant
			c.mute++
		}
		c.asEach(x.Subject, b, each, told, valued, want)
		c.matched, c.instance = outer, instance
		c.close(s)
	}
	if !hasElse && !onType && !x.Comptime {
		told := c.told()
		if c.coversRange(x, st, valued) {
			complete = false
		} else {
			c.needsElse(x, c.under(st), seen, valued)
			told = c.told()
		}
		if complete {
			c.exhaustive(x, subject, seen, tested, valued)
		}
		if len(x.Branches) == 0 && !c.failed(told) {
			c.errorf(syntax.Span{P: x.P, E: x.P + int32(len("match"))}, "exhaustive", "this match has no branches")
		}
	} else if hasElse && !onType && !x.Comptime && complete {
		c.idleElse(x, subject, tested, seen)
	}
	if !valued {
		return Void
	}
	if !x.Comptime {
		c.gathered(x, &values, want)
	}
	return result
}

// variantOf returns the sum type whose variant x names without what it holds, in a match of a value of type subject.
func (c *checker) variantOf(x syntax.Expr, subject Type) Type {
	sel, ok := x.(*syntax.Selector)
	if n, named := subject.(*Named); !ok || !named || !c.isSum(n) {
		return nil
	}
	m := c.named(sel)
	if m == nil {
		return nil
	}
	if f, ok := m.Type.(*Fn); ok {
		return f.Ret
	}
	return m.Type
}

// named returns the variant that x names, nil if it is none.
func (c *checker) named(x *syntax.Selector) *Member {
	info, outer := c.info, c.env.c
	c.info, c.env.c = nil, nil
	c.mute++
	_, m := c.selector(x, false)
	c.mute--
	c.info, c.env.c = info, outer
	if m == nil || m.Obj == nil || m.Obj.Kind != VariantObj {
		return nil
	}
	return m
}

// ofAnotherSum reports x, a variant of the type of, if no value of the type subject can be that.
func (c *checker) ofAnotherSum(x syntax.Expr, of, subject Type) {
	n, ok := of.(*Named)
	s, isSum := c.base(subject).(*Named)
	if c.isInterface(subject) || !known(subject) {
		return
	}
	if !isSum && ok {
		c.mistake(x, "mismatch", "cannot match `"+c.fmt(of)+"` against `"+c.fmt(settle(subject))+"`")
	}
	if !ok || !isSum || !c.isSum(s) || len(n.Args) == 0 && c.w.decl(c.pkg, n) == c.w.decl(c.pkg, s) {
		return
	}
	if !c.assignable(subject, of) {
		c.errorf(x, "variant", "`"+c.text(x)+"` is not a variant of `"+c.fmt(subject)+"`")
	}
}

// pattern reads the branch `Shape.Circle(r)` of a match, which names what the
// variant holds. It returns nil for anything else.
func (c *checker) pattern(x syntax.Expr, subject Type, alone bool) *Object {
	call, ok := x.(*syntax.Call)
	if !ok {
		return nil
	}
	sel, ok := call.Fn.(*syntax.Selector)
	if !ok {
		return nil
	}
	m := c.named(sel)
	if m == nil {
		return nil
	}
	c.typed = sel // it is no value
	c.expr(sel, nil)
	if f, ok := m.Type.(*Fn); ok {
		c.ofAnotherSum(sel, f.Ret, subject)
	}
	f, _ := m.Type.(*Fn)
	if f == nil && c.ruled() {
		at := syntax.Node(call)
		if len(call.Args) > 0 {
			at = call.Args[0]
		}
		c.errorf(at, "count", "`"+c.fmt(named(m.Obj.Owner, nil))+"."+m.Name+"` holds nothing that could be taken here")
	}
	if n, ok := subject.(*Named); ok && len(n.Args) > 0 { // Option.Some(x) of an Option[int]
		if own, found := c.static(n, sel.Sel.Name, false); found == present && own.Obj == m.Obj {
			f, _ = own.Type.(*Fn)
		}
	}
	if f != nil && c.ruled() {
		if len(call.Args) != 1 || !isA[*syntax.Ident](call.Args[0].X) {
			c.errorf(call, "count", "a branch gives one name to what the variant holds, as in `"+c.text(sel)+"(value)`")
		}
	}
	for i, a := range call.Args {
		if id, ok := a.X.(*syntax.Ident); ok {
			if name := Plain(id.Name); alone && name != "_" && c.redefines(name) {
				c.errorf(id, "redefined", "`"+name+"` is already defined: give another name to what the variant holds")
			}
			var t Type
			if f != nil && i < len(f.Params) {
				t = f.Params[i].Type
			}
			c.bind(id, VarObj, t, a.Mut).used = true
		}
	}
	return m.Obj
}

// bareValue reports whether a branch has the name of an enum value without its dot, which
// V takes.
func (c *checker) bareValue(id *syntax.Ident, subject Type) bool {
	n, ok := subject.(*Named)
	if !ok {
		return false
	}
	name := Plain(id.Name)
	if o := c.w.decl(c.pkg, n); o == nil || o.Kind != EnumObj || c.lookupQuiet(name) != nil {
		return false
	}
	if o, _ := c.local(name); o != nil {
		return false
	}
	m, f := c.static(n, id.Name, false)
	if f != present || m.Method {
		return false
	}
	c.useMember(id, &m)
	return true
}

func isEnumVal(x syntax.Expr) bool { _, ok := x.(*syntax.EnumVal); return ok }

// matched holds the enum values that the branches of `match` around let an
// expression have.
type matched struct {
	path   string
	values []string
	outer  *matched
}

// enumValues returns the names of the enum values that a branch is for, or nil if
// it is for anything else.
func enumValues(conds []syntax.Expr) (names []string) {
	for _, x := range conds {
		switch x := x.(type) {
		case *syntax.EnumVal:
			names = append(names, Plain(x.Name.Name))
		case *syntax.Selector:
			names = append(names, Plain(x.Sel.Name))
		default:
			return nil
		}
	}
	return names
}

// needsElse reports a match without an else over a type of which it cannot name every
// value: V wants one for the enums whose values can be combined, and takes no condition but
// `true` and `false` for the values of a bool.
func (c *checker) needsElse(x *syntax.Match, subject Type, seen map[string]bool, valued bool) {
	switch t := subject.(type) {
	case *Basic:
		if t != Bool {
			return
		}
		var missing []string
		for _, v := range []string{"true", "false"} {
			if !seen[v] {
				missing = append(missing, v)
			}
		}
		c.gap(Error, x, missing, valued)
	case *Named:
		if o := c.w.decl(c.pkg, t); o != nil && o.Kind == EnumObj && o.HasAttr("flag") {
			c.gap(Error, x, []string{"else"}, valued, "the values of the enum can be combined")
		}
	}
}

// exhaustive reports the enum values or variants a match forgets.
func (c *checker) exhaustive(x *syntax.Match, subject Type, seen map[string]bool, tested []Type, valued bool) {
	n, ok := subject.(*Named)
	if !ok {
		return
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || slices.ContainsFunc(tested, func(t Type) bool { return c.sameType(t, subject) }) {
		return
	}
	if o.HasAttr("non_exhaustive") && o.Pkg != c.pkg && !o.HasAttr("flag") {
		c.gap(Error, x, []string{"else"}, valued, "`"+c.fmt(n)+"` may have more in the future")
		return
	}
	var missing []string
	severity := Error
	switch o.Kind {
	case EnumObj:
		if o.HasAttr("flag") || o.HasAttr("_allow_multiple_values") {
			return
		}
		if len(x.Branches) > 0 && (len(c.tparams) > 0 || c.given != nil) {
			severity = Warning // V does not ask for them in generic code
		}
		possible := func(string) bool { return true }
		for m := c.matched; m != nil; m = m.outer {
			if m.path == path(x.Subject) {
				possible = func(name string) bool { return slices.Contains(m.values, name) }
				break
			}
		}
		named := 0
		for name := range seen {
			if !strings.HasPrefix(name, ".") {
				named++
			}
		}
		for _, f := range c.w.info(o).fields {
			if seen[f.Name] {
				named--
			} else if possible(f.Name) {
				missing = append(missing, "."+f.Name)
			}
		}
		if named > 0 { // a misspelled one may be what is missing
			return
		}
	case SumObj:
		if names := c.w.info(o).names; len(names) > 0 {
			if t, _ := c.castOf(path(x.Subject) + oneVariant); t != nil {
				return
			}
			for _, v := range names {
				if !seen[v.Name] {
					missing = append(missing, c.fmt(named(o, nil))+"."+v.Name)
				}
			}
			break
		}
		missing, _ = c.untested(o, n, tested, seen)
	default:
		return
	}
	c.gap(severity, x, missing, valued)
}

// untested returns the variants of n, a sum type declared as o, that are not in tested, and the ones with a name that
// are not in seen, unless some of them is not known.
func (c *checker) untested(o *Object, n *Named, tested []Type, seen map[string]bool) (missing []string, ok bool) {
	args := typeArgs(o.TypeParams(), n.Args)
	done := map[*Object]bool{o: true}
	ok = true
	var walk func(vs []Type)
	walk = func(vs []Type) {
		for _, v := range vs {
			v = subst(v, args)
			if v == nil {
				missing, ok = nil, false
				return
			}
			same := func(t Type) bool { return c.sameType(t, v) }
			if slices.ContainsFunc(tested, same) {
				continue
			}
			if inner, isNamed := v.(*Named); isNamed {
				if io := c.w.decl(c.pkg, inner); io != nil && io.Kind == SumObj {
					if !done[io] {
						done[io] = true
						walk(c.w.info(io).variants)
						for _, v := range c.w.info(io).names {
							if !seen[v.Name] {
								missing = append(missing, c.fmt(inner)+"."+v.Name)
							}
						}
					}
					continue
				}
			}
			missing = append(missing, c.fmt(v))
		}
	}
	walk(c.w.info(o).variants)
	return missing, ok
}

// idleElse reports the `else` of a match over a sum type whose other branches are for all its variants: the types tested, or the names seen.
func (c *checker) idleElse(x *syntax.Match, subject Type, tested []Type, seen map[string]bool) {
	n, ok := subject.(*Named)
	if !ok || !c.plain() || !known(n) || c.isCast(x.Subject) {
		return
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != SumObj || o.Unsure || o.HasAttr("non_exhaustive") && o.Pkg != c.pkg {
		return
	}
	for _, t := range tested {
		if n, ok := t.(*Named); ok && c.isAlias(n) || !known(t) { // V does not count with those
			return
		}
	}
	if slices.ContainsFunc(c.w.info(o).variants, func(t Type) bool { n, ok := t.(*Named); return ok && c.isAlias(n) }) {
		return
	}
	if names := c.w.info(o).names; len(names) > 0 {
		if slices.ContainsFunc(names, func(v *Object) bool { return !seen[v.Name] }) {
			return
		}
	} else if !slices.ContainsFunc(tested, func(t Type) bool { return c.sameType(t, subject) }) {
		if missing, sure := c.untested(o, n, tested, seen); !sure || len(missing) > 0 {
			return
		}
	}
	for _, b := range x.Branches {
		if b.Else {
			c.rule(syntax.Span{P: b.P, E: b.P + int32(len("else"))}, Error, "exhaustive", "this `else` is never used: the other branches are for everything that a `"+c.fmt(n)+"` holds")
			return
		}
	}
}

// gap reports what a match lacks, and why if that is an `else`.
func (c *checker) gap(severity Severity, x *syntax.Match, missing []string, valued bool, why ...string) {
	if len(missing) == 0 {
		return
	}
	list := "`" + strings.Join(missing[:min(len(missing), 5)], "`, `") + "`"
	if len(missing) > 5 {
		list += " and " + strconv.Itoa(len(missing)-5) + " more"
	}
	if c.mute == 0 && c.info != nil {
		c.info.gaps = append(c.info.gaps, Gap{x, missing, valued})
	}
	at := syntax.Span{P: int32(x.Pos()), E: int32(x.Pos()) + int32(len("match"))}
	if missing[0] == "else" {
		c.report(at, severity, "exhaustive", "this match needs an `else {}` branch: "+why[0])
		return
	}
	them := "them"
	if len(missing) == 1 {
		them = "it"
	}
	c.report(at, severity, "exhaustive", "this match does not cover "+list+". Add "+them+" or an `else {}` branch")
}

// sameType is identical for the branches of a match, which may spell a type
// through an alias and need not repeat parameter names.
func (c *checker) sameType(a, b Type) bool {
	if identical(a, b) || identical(c.under(a), c.under(b)) {
		return true
	}
	f, ok1 := a.(*Fn)
	g, ok2 := b.(*Fn)
	return ok1 && ok2 && len(f.Params) == len(g.Params) && identical(f.Ret, g.Ret)
}

// checkVariant reports a match branch or `is` test that can never hold.
func (c *checker) checkVariant(at syntax.Node, n *Named, v Type) {
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != SumObj {
		return
	}
	if p, ok := v.(*TypeParam); ok {
		c.sameLetter(n, o, p)
	}
	if !known(v) {
		return
	}
	if !c.hasVariant(n, v) {
		c.errorf(at, "variant", "`"+c.fmt(v)+"` is not a variant of `"+c.fmt(n)+"`")
	}
}

// farVariant reports the reference v that x, of type t, is asked for or converted to, if t is a sum
// type that has the value instead.
func (c *checker) farVariant(at syntax.Node, t, v Type) {
	p, ok := v.(*Pointer)
	n, isSum := c.under(t).(*Named)
	if !ok || !isSum || !c.isSum(t) || !c.plain() || !known(v) || c.isInterface(p.Elem) || c.isSum(p.Elem) {
		return
	}
	o := c.w.decl(c.pkg, n)
	args := typeArgs(o.TypeParams(), n.Args)
	value := false
	for _, x := range c.w.info(o).variants {
		if x = subst(x, args); !known(x) || identical(c.under(x), c.under(v)) || c.isSum(x) || c.isInterface(x) {
			return
		}
		value = value || identical(c.under(x), c.under(p.Elem))
	}
	if value {
		c.errorf(at, "variant", "`"+c.fmt(t)+"` has `"+c.fmt(p.Elem)+"`, not a reference to one")
	}
}

// sameLetter records that a type parameter of a function goes with the one of a sum type that
// is a variant of it: V looks for that variant by its letter.
func (c *checker) sameLetter(n *Named, o *Object, p *TypeParam) {
	_, ids := heading(o.Node)
	for i, id := range ids {
		variant := func(x Type) bool { return identical(x, p) }
		if id == nil || id.Name != p.Name || i >= len(n.Args) || !variant(n.Args[i]) || !slices.ContainsFunc(c.w.info(o).variants, variant) || c.info == nil {
			continue
		}
		for _, x := range slices.Backward(c.typeParams) {
			if x.Name == p.Name {
				c.info.ties = append(c.info.ties, [2]*Object{x, {Kind: TypeParamObj, Name: id.Name, Unit: o.Unit, Span: id.Span, Node: id}})
				return
			}
		}
	}
}

// hasVariant reports whether what sum type n holds can be a v, true when in doubt.
func (c *checker) hasVariant(n *Named, v Type) bool {
	if c.isVariant(n, v, map[*Object]bool{}) {
		return true
	}
	vn, ok := c.under(v).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, vn)
	return o == nil || o.Kind == InterfaceObj || o.Kind == SumObj
}

// isVariant reports whether sum type n, or one that it holds, lists v, true when in doubt.
func (c *checker) isVariant(n *Named, v Type, done map[*Object]bool) bool {
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != SumObj || done[o] {
		return o == nil
	}
	done[o] = true
	args := typeArgs(o.TypeParams(), n.Args)
	for _, x := range c.w.info(o).variants {
		x = subst(x, args)
		if x == nil || identical(x, v) || identical(deref(x), deref(v)) || identical(c.under(x), c.under(v)) ||
			(x == Usize || x == Uint) && (v == Usize || v == Uint) { // these are one for V
			return true
		}
		if in, ok := elemOf(c.under(x)).(*Named); ok && in.Name == n.Name && in.Pkg == n.Pkg { // []Any for an Any
			if e := elemOf(c.under(v)); e != nil && c.isVariant(n, e, map[*Object]bool{}) {
				return true
			}
		}
		if inner, ok := c.under(x).(*Named); ok {
			if io := c.w.decl(c.pkg, inner); io != nil && (io.Kind == SumObj && c.isVariant(inner, v, done) || io.Kind == InterfaceObj) {
				return true
			}
		}
	}
	return false
}
