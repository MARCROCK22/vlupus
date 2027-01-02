package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of channels, of what a `select` waits for and of threads.

// waited reports whether t, without its aliases, is a channel or a thread, which no operator takes.
func waited(t Type) bool {
	switch t.(type) {
	case *Chan, *Thread:
		return true
	}
	return false
}

// received reports what `<-` takes a value from, of type t, if it is no channel.
func (c *checker) received(x *syntax.Unary, t Type) {
	if _, isParam := t.(*TypeParam); isParam || !known(t) || c.raw != nil {
		return
	}
	if n, ok := c.under(t).(*Named); ok && n.foreign() {
		return
	}
	if _, wrapped := unwrap(t); wrapped {
		c.mustUnwrap(x.X, t)
		return
	}
	c.reject(x, "operand", "`<-` receives from a channel, and `"+c.fmt(settle(t))+"` is not one")
}

// sends reports x, of type t, where a value is sent, if it is no channel.
func (c *checker) sends(x syntax.Expr, t Type) {
	if !known(t) || !c.plain() {
		return
	}
	if n, ok := c.under(t).(*Named); ok && n.foreign() {
		return
	}
	c.rule(x, Error, "operand", "`<-` sends to a channel, and `"+c.fmt(settle(t))+"` is not one")
}

// notSent reports y, of type t, if a channel of elem does not take it: an option has to be one already,
// or the very value of it, and a reference to a sum type is not made of a value. It is true as well if V takes
// it although elem is of something else.
func (c *checker) notSent(y syntax.Expr, elem, t Type) bool {
	if !c.plain() || !known(elem) || !known(t) {
		return false
	}
	switch e := c.under(elem).(type) {
	case *Option:
		switch {
		case t == None:
			c.errorf(y, "mismatch", "value sent: write `"+c.fmt(elem)+"(none)`, since V does not know of what a `none` alone is")
			return true
		case isAddress(c.under(t)) && !isAddress(c.under(e.Elem)) && identical(deref(c.under(t)), c.under(e.Elem)):
			c.errorf(y, "mismatch", "value sent: expected `"+c.fmt(elem)+"`, not `"+c.fmt(t)+"`")
			return true
		}
		return identical(deref(c.under(e.Elem)), c.under(t))
	case *Pointer:
		turns := c.turning(y)
		if c.isSum(e.Elem) && turns == nil && c.isReference(y) && identical(e.Elem, t) {
			return false // a `mut` parameter is one already
		}
		if (c.isSum(e.Elem) || turns != nil && c.interfaceOf(t) == nil) && !isAddress(c.under(t)) && t != Nil && c.assignable(e.Elem, t) {
			c.errorf(y, "mismatch", "value sent: expected `"+c.fmt(elem)+"`, not `"+c.fmt(settle(t))+"`")
			return true
		}
	}
	return false
}

// negative reports x, the size of what a channel holds, if it is less than 0.
func (c *checker) negative(x syntax.Expr) {
	if lit, ok := x.(*syntax.Lit); ok && lit.Kind == syntax.Number || !c.plain() {
		return
	}
	if n, ok := c.constInt(x); ok && n < 0 {
		c.rule(x, Error, "mismatch", "the `cap` of a channel cannot be negative")
	}
}

// exchanged checks what the methods `try_push` and `try_pop` of a channel are given, which has to be of the very
// type of its values.
func (c *checker) exchanged(x *syntax.Call, m *Object) {
	s, ok := x.Fn.(*syntax.Selector)
	if !ok || len(x.Args) != 1 || !c.plain() {
		return
	}
	ch, ok := c.base(c.info.typeOf(s.X)).(*Chan)
	if !ok || !known(ch.Elem) {
		return
	}
	arg := x.Args[0]
	t := c.info.typeOf(arg.X)
	if m.Name == "try_pop" && !arg.Mut {
		if p := c.w.Signature(m); len(p.Params) == 1 {
			c.needsMut(arg.X, t, m.Name, &p.Params[0])
		}
		return
	}
	if m.Name == "try_pop" && !c.isPlace(arg.X) && known(t) && (!isAddress(c.under(t)) || identical(t, ch.Elem)) {
		c.rule(arg.X, Error, "mismatch", "`try_pop` needs something that can change, to keep the value there: give it a `mut` variable")
		return
	}
	if isShort(bare(arg.X)) { // V takes it for an `int`
		c.rule(arg.X, Error, "mismatch", "`"+m.Name+"` does not know what `"+c.text(arg.X)+"` is of: write `"+c.fmt(ch.Elem)+c.text(arg.X)+"`")
		return
	}
	if !known(t) || t == Nil || t == None || t == IntLit && ch.Elem == Int {
		return
	}
	if t = settle(t); identical(c.under(t), c.under(ch.Elem)) || identical(c.under(deref(t)), c.under(ch.Elem)) {
		// V does not take a literal of a number with decimals
		if lit, ok := bare(arg.X).(*syntax.Lit); !ok || identical(t, ch.Elem) && ch.Elem != F64 || lit.Kind != syntax.Number && identical(t, ch.Elem) {
			return
		}
	}
	if in, wrapped := unwrap(ch.Elem); wrapped && identical(t, in) {
		return
	}
	if n, ok := c.under(ch.Elem).(*Named); ok {
		if o := c.w.decl(c.pkg, n); o == nil || o.Kind == InterfaceObj || o.Kind == SumObj {
			return
		}
	}
	c.rule(arg.X, Error, "mismatch", "`"+m.Name+"` of a `"+c.fmt(ch)+"` takes a `"+c.fmt(ch.Elem)+"`, not `"+c.fmt(t)+"`")
}

// waitsFor checks what a branch of a `select` waits for.
func (c *checker) waitsFor(s syntax.Stmt) {
	switch s := s.(type) {
	case *syntax.AssignStmt:
		if len(s.Lhs) != 1 || c.silent() {
			return
		}
		if s.Op != syntax.Assign {
			c.rule(s, Error, "assign", "a `select` only receives with `=` or `:=`, not with `"+s.Op.String()+"`")
		} else if id, ok := s.Lhs[0].(*syntax.Ident); ok && id.Name == "_" {
			c.rule(id, Error, "assign", "use `_ := <-ch` for a value that is not needed")
		}
	case *syntax.ExprStmt:
		switch x := bare(s.X).(type) {
		case *syntax.Unary:
			if x.Op == syntax.Arrow {
				return
			}
		case *syntax.Binary:
			if x.Op == syntax.Arrow {
				return
			}
		case *syntax.Postfix, *syntax.OrExpr:
			return
		}
		if c.silent() {
			return
		}
		t := c.info.typeOf(s.X)
		if _, isType := t.(*typeValue); isType {
			c.notType(s.X, t)
			return
		}
		if t != Void && !known(t) || waited(c.under(t)) && !c.plain() {
			return
		}
		if u, ok := c.under(t).(*Basic); ok && isNumber(u) && !isFloat(u) {
			return
		}
		what := "`" + c.fmt(settle(t)) + "`"
		if t == Void {
			what = "nothing"
		}
		c.rule(s.X, Error, "mismatch", "a `select` waits for a channel or for a time in nanoseconds, such as `time.second`, not for "+what)
	}
}

// spawned checks what runs in another thread. calls has how many calls there were before it.
func (c *checker) spawned(x *syntax.Spawn, calls int) {
	if !c.plain() {
		return
	}
	y := x.X
	switch in := y.(type) {
	case *syntax.OrExpr:
		y = in.X
	case *syntax.Postfix:
		if in.Op == syntax.Question || in.Op == syntax.Not {
			y = in.X
		}
	case *syntax.ComptimeCall, *syntax.BadExpr:
		return
	}
	call, ok := y.(*syntax.Call)
	switch {
	case !ok || syntax.Casts(call.Fn) || c.isTypeExpr(call.Fn):
		c.rule(x.X, Error, "spawn", "only a call of a function runs in another thread, as in `spawn work()`")
		return
	case y != x.X:
		c.rule(x.X, Error, "spawn", "handle the error where the thread ends: `t.wait() or { ... }`")
		return
	}
	i := slices.IndexFunc(c.info.calls[calls:], func(o CallInfo) bool { return o.Call == call })
	if i < 0 {
		return
	}
	info := c.info.calls[calls+i]
	if s, ok := call.Fn.(*syntax.Selector); ok && info.Obj != nil && info.Obj.Kind == MethodObj && info.Obj.Mut && !shares(info.Obj) {
		if n, ok := c.w.OwnerOf(info.Obj).(*Named); (!ok || n.Name != "array") && !c.staysIn(s.X) {
			c.rule(s.X, Error, "spawn", "another thread changes this, so it has to be a reference, such as `mut x := &T{}`")
		}
	}
	if info.Obj == nil || info.Obj.Kind != FnObj && info.Obj.Kind != MethodObj { // V does not look at those of a function value
		return
	}
	for i, a := range call.Args {
		if !a.Mut || i >= len(info.Fn.Params) || !info.Fn.Params[i].Mut || info.Fn.Params[i].Kind == syntax.KwShared || c.staysIn(a.X) {
			continue
		}
		switch c.base(c.info.typeOf(a.X)).(type) {
		case *Array, *Map:
			continue
		}
		if _, slot := c.under(info.Fn.Params[i].Type).(*Pointer); !slot {
			c.rule(a.X, Error, "spawn", "another thread changes this, so it has to be a reference, such as `mut x := &T{}`")
		}
	}
}

// shares reports whether the method o locks what it is called on by itself, as its receiver is `shared`.
func shares(o *Object) bool {
	d, ok := o.Node.(*syntax.FnDecl)
	return ok && d.Receiver != nil && d.Receiver.Kind == syntax.KwShared
}

// staysIn reports whether another thread can change x, as it is a reference.
func (c *checker) staysIn(x syntax.Expr) bool {
	if o := c.variable(x); o != nil && o.Magic { // the context that veb gives
		return true
	}
	return !known(c.info.typeOf(x)) || c.isPointer(x) || c.isReference(x)
}

// isPlace reports whether a value can be kept in x, which is no name.
func (c *checker) isPlace(x syntax.Expr) bool {
	switch y := bare(x).(type) {
	case *syntax.Unary, *syntax.Ident:
		return true
	case *syntax.Call, *syntax.StructLit:
		return false
	case *syntax.Index:
		if _, ok := c.base(c.info.typeOf(y.X)).(*Map); ok {
			return false
		}
	}
	id, ok := partOf(x).(*syntax.Ident)
	if !ok {
		return true
	}
	o, _ := c.local(Plain(id.Name))
	return o == nil || o.Mut || o.Magic
}
