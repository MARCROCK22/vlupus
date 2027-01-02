package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of variables and fields that are `shared`: a `lock` around what changes
// them, and an `rlock` around what reads them.

// shares reports whether something of what is read here can be `shared`, so that the code without it
// pays nothing.
func (c *checker) shares() bool {
	return (c.sharing || c.w.shares.Load()) && c.info != nil && c.plain()
}

// locking reads what a lock is taken on, and returns what ends it.
func (c *checker) locking(x *syntax.Lock) func() {
	n, bases, plain := len(c.locked), len(c.bases), c.info != nil && c.plain()
	if plain && c.locks > 0 {
		c.rule(syntax.Span{P: x.P, E: x.P + int32(len(lockWord(c.unit.File.Src[x.P:])))}, Error, "lock", "a `lock` cannot be inside of another: list everything in the first one")
	}
	reads, end := false, int(x.P)
	for _, e := range x.Exprs {
		if before := c.unit.File.Src[end:e.Pos()]; strings.Contains(before, "lock") {
			reads = strings.Contains(before, "rlock")
		}
		end = e.End()
		t := c.value(e, nil)
		p := path(e)
		if plain && t != nil {
			c.lockable(e, p)
		}
		if p != "" {
			c.locked, c.reading = append(c.locked, p), append(c.reading, reads)
		}
		c.leadsTo(e)
	}
	if len(x.Exprs) == 0 { // nothing is locked
		return func() {}
	}
	c.locks++
	return func() {
		c.locks--
		c.locked, c.reading, c.bases = c.locked[:n], c.reading[:n], c.bases[:bases]
	}
}

// leadsTo notes what x, which is locked, is reached through: the `list`, `list[i]` and `i` of `list[i].all`.
func (c *checker) leadsTo(x syntax.Expr) {
	for {
		switch y := bare(x).(type) {
		case *syntax.Selector:
			x = y.X
		case *syntax.Index:
			x = y.X
			for _, a := range y.Args {
				if isA[*syntax.Ident](a) {
					c.bases = append(c.bases, c.text(a))
				}
			}
		default:
			return
		}
		c.bases = append(c.bases, c.text(x))
	}
}

// staysPut reports x, which changes, if what has a `lock` is reached through it.
func (c *checker) staysPut(x syntax.Expr) {
	if len(c.bases) > 0 && c.plain() && slices.Contains(c.bases, c.text(bare(x))) {
		c.rule(x, Error, "lock", "`"+c.text(x)+"` cannot change here: what this `lock` is for is reached through it")
	}
}

func lockWord(text string) string {
	if strings.HasPrefix(text, "rlock") {
		return "rlock"
	}
	return "lock"
}

// lockable reports x, that p names, if there can be no lock on it.
func (c *checker) lockable(x syntax.Expr, p string) {
	switch y := bare(x).(type) {
	case *syntax.Ident:
		o, _ := c.local(Plain(y.Name))
		if o == nil {
			if g := c.lookupQuiet(Plain(y.Name)); g == nil || g.Kind != ConstObj && g.Kind != FnObj {
				return
			}
		} else if o.Shared() || o.Magic {
			break
		}
		c.rule(x, Error, "lock", "`"+y.Name+"` is not `shared`: only that needs a `lock`, and can have one")
		return
	case *syntax.Selector:
		f := c.fieldAt(y)
		if f == nil {
			if n, ok := c.info.typeOf(y).(*Named); ok && isEnum(c.w.decl(c.pkg, n)) {
				c.rule(x, Error, "lock", "only a variable or a field that is `shared` can have a `lock`, not `"+c.text(x)+"`")
			}
			return
		}
		if !f.Shared() {
			c.rule(x, Error, "lock", "the field `"+f.Name+"` is not `shared`: only that needs a `lock`, and can have one")
			return
		}
		for in := y.X; ; {
			switch z := bare(in).(type) {
			case *syntax.Selector:
				in = z.X
				continue
			case *syntax.Index:
				in = z.X
				continue
			case *syntax.Call:
				c.rule(x, Error, "lock", "a `lock` needs something that stays: keep what `"+calleeName(z)+"()` returns in a variable")
				return
			}
			break
		}
	default:
		if i, ok := y.(*syntax.Index); ok && c.sharedElements(i.X) {
			return
		}
		c.rule(x, Error, "lock", "only a variable or a field that is `shared` can have a `lock`, not `"+c.text(x)+"`")
		return
	}
	if slices.Contains(c.locked, p) {
		c.rule(x, Error, "lock", "`"+p+"` is already locked")
	}
}

// sharedElements reports whether x is a field with a list of what is `shared`, as `[]shared User`.
func (c *checker) sharedElements(x syntax.Expr) bool {
	s, ok := bare(x).(*syntax.Selector)
	if !ok {
		return false
	}
	f := c.fieldAt(s)
	if f == nil {
		return false
	}
	d, ok := f.Node.(*syntax.Field)
	if !ok {
		return false
	}
	l, ok := d.Type.(*syntax.ArrayType)
	return ok && isShared(l.Elem)
}

// fieldAt returns the field that s, which was read before, is.
func (c *checker) fieldAt(s *syntax.Selector) *Object {
	for i := len(c.usesHere()) - 1; i >= 0 && c.info.uses[i].Span.Pos() >= s.Pos(); i-- {
		if u := &c.info.uses[i]; u.Span.End() == s.End() {
			if u.Obj != nil && u.Obj.Kind == FieldObj {
				return u.Obj
			}
			return nil
		}
	}
	return nil
}

// sharedField reports whether s is a field that only a lock can read.
func (c *checker) sharedField(s *syntax.Selector) bool {
	f := c.fieldAt(s)
	return f != nil && f.Shared()
}

// hold returns whether what p names is locked here, and whether that is only to read it.
func (c *checker) hold(p string) (held, reading bool) {
	for i, x := range slices.Backward(c.locked) {
		if x == p {
			return true, c.reading[i]
		}
	}
	return false, false
}

// sharedMap reports whether x is a map that is `shared` and not locked, which V locks by itself for
// what is done to one of its values.
func (c *checker) sharedMap(x syntax.Expr) bool {
	switch y := x.(type) {
	case *syntax.Ident:
		if o, _ := c.local(Plain(y.Name)); o == nil || !o.Shared() {
			return false
		}
	case *syntax.Selector:
		in := y.X
		for {
			s, ok := in.(*syntax.Selector)
			if !ok {
				break
			}
			in = s.X
		}
		if _, ok := in.(*syntax.Ident); !ok || !c.sharedField(y) {
			return false
		}
	default:
		return false
	}
	if _, ok := c.base(c.info.typeOf(x)).(*Map); !ok {
		return false
	}
	held, _ := c.hold(path(x))
	return !held
}

// valueOfShared reports whether x is m[key], or m[key][other], for an m that sharedMap has.
func (c *checker) valueOfShared(x syntax.Expr) bool {
	ix, ok := x.(*syntax.Index)
	for ok {
		in, more := ix.X.(*syntax.Index)
		if !more {
			return c.sharedMap(ix.X)
		}
		ix = in
	}
	return false
}

// readsAlone reports whether V locks what x reads by itself.
func (c *checker) readsAlone(x syntax.Expr) bool {
	switch y := x.(type) {
	case *syntax.Index:
		return c.valueOfShared(y)
	case *syntax.OrExpr:
		return c.valueOfShared(y.X)
	case *syntax.Selector:
		return y.Sel.Name == "len" && c.sharedMap(y.X)
	}
	return false
}

// unlocked returns what has to be locked to get to x, and how it is called. alone tells that V locks
// some of it by itself.
func (c *checker) unlocked(x syntax.Expr, alone bool) (syntax.Node, string) {
	if alone && c.locks == 0 && c.readsAlone(x) {
		return nil, ""
	}
	switch y := x.(type) {
	case *syntax.Ident:
		if o, _ := c.local(Plain(y.Name)); o != nil && o.Shared() {
			if held, _ := c.hold(o.Name); !held {
				return y, o.Name
			}
		}
	case *syntax.Paren:
		return c.unlocked(y.X, alone)
	case *syntax.Index:
		return c.unlocked(y.X, alone)
	case *syntax.Selector:
		field := c.sharedField(y)
		if field {
			if held, _ := c.hold(path(y)); held {
				return nil, ""
			}
		}
		if at, name := c.unlocked(y.X, alone); at != nil {
			return at, name
		}
		if field {
			return y.Sel, c.text(y)
		}
	}
	return nil, ""
}

// needsLock reports that something in x is `shared` and read without a lock.
func (c *checker) needsLock(x syntax.Expr) bool {
	at, name := c.unlocked(x, true)
	if at == nil {
		return false
	}
	c.rule(at, Error, "lock", "`"+name+"` is `shared`: read it in "+c.lockFor(name, "rlock"))
	return true
}

// lockFor tells how to lock name.
func (c *checker) lockFor(name, word string) string {
	if c.locks > 0 {
		return "the lock around this too: add it to its list"
	}
	return "`" + word + " " + name + " { ... }`"
}

// sharedElement returns the element of a list of `shared` values that x is, or is a part of.
func (c *checker) sharedElement(x syntax.Expr) *syntax.Index {
	for {
		switch y := x.(type) {
		case *syntax.Index:
			if _, ok := y.X.(*syntax.Ident); ok && c.locksItself(y.X) {
				return y
			}
			x = y.X
		case *syntax.Selector:
			x = y.X
		case *syntax.Paren:
			x = y.X
		default:
			return nil
		}
	}
}

// A change is what is done to something.
type change uint8

const (
	assigned change = iota
	stepped         // ++ and --
	appended
	together // with others, in one assignment
)

// changesUnlocked reports the change how of x, if that is `shared` or a part of it, and there is no
// lock to change it.
func (c *checker) changesUnlocked(x syntax.Expr, how change) {
	if e := c.sharedElement(x); e != nil {
		if o, _ := c.local(Plain(rootOf(e.X))); o != nil && !o.Mut && o.Kind == VarObj { // which has been said
			return
		}
		c.rule(e, Error, "lock", "the elements of `"+c.text(e.X)+"` are `shared`: give this one a name, with `shared x := "+c.text(e)+"`, and lock that")
		return
	}
	if how != appended || c.valueOfShared(x) {
		if how != together && c.locks == 0 && c.valueOfShared(x) {
			return // V locks it
		}
	}
	if ix, ok := x.(*syntax.Index); ok && how == stepped {
		if _, ok := ix.X.(*syntax.Ident); ok {
			return
		}
	}
	var found syntax.Node
	var name string
	var read bool
	for y := x; y != nil; {
		switch z := y.(type) {
		case *syntax.Paren:
			y = z.X
			continue
		case *syntax.Index:
			y = z.X
			continue
		case *syntax.Selector:
			if c.sharedField(z) {
				held, reading := c.hold(path(z))
				if held && !reading {
					return
				}
				found, name, read = z.Sel, c.text(z), held
			}
			y = z.X
			continue
		case *syntax.Ident:
			if o, _ := c.local(Plain(z.Name)); o != nil && o.Shared() {
				held, reading := c.hold(o.Name)
				if held && !reading || how == appended {
					return
				}
				found, name, read = z, o.Name, held
			}
		}
		break
	}
	switch {
	case found == nil:
	case read:
		c.rule(found, Error, "lock", "an `rlock` only lets `"+name+"` be read: change it in a `lock`")
	default:
		c.rule(found, Error, "lock", "`"+name+"` is `shared`: change it in "+c.lockFor(name, "lock"))
	}
}

// locksBoth reports another map in value that V would have to lock while it changes x, an element of a `shared` one.
func (c *checker) locksBoth(x, value syntax.Expr) {
	if c.locks > 0 || !c.valueOfShared(x) {
		return
	}
	of := x
	for {
		ix, ok := of.(*syntax.Index)
		if !ok {
			break
		}
		of = ix.X
	}
	first, done := path(of), false
	if c.sharesInCall(value, first) {
		return
	}
	syntax.Walk(value, func(n syntax.Node) bool {
		var other syntax.Expr
		switch y := n.(type) {
		case *syntax.FnLit:
			return false
		case *syntax.Index:
			other = y.X
		case *syntax.Selector:
			if y.Sel.Name == "len" {
				other = y.X
			}
		}
		if other == nil || done {
			return !done
		}
		if p := path(other); p != "" && p != first && c.sharedVariable(other) {
			c.rule(n, Error, "lock", "V locks only one map by itself for a statement: use `lock "+first+", "+p+" { ... }`")
			done = true
		}
		return !done
	})
}

// sharesInCall reports the first call in x that is given something `shared`, where V locks name by itself.
func (c *checker) sharesInCall(x syntax.Expr, name string) (found bool) {
	syntax.Walk(x, func(n syntax.Node) bool {
		switch y := n.(type) {
		case *syntax.FnLit:
			return false
		case *syntax.Call:
			for _, a := range y.Args {
				if a.Mut && !found && strings.HasPrefix(c.unit.File.Src[a.Pos():], "shared ") {
					c.rule(y, Error, "lock", "V locks `"+name+"` by itself here, and `"+calleeName(y)+"` would wait for it: call it before, and keep what it gives in a variable")
					found = true
				}
			}
		}
		return !found
	})
	return found
}

// keepsLocked locks the map of x, one of its values, for the `or` block after it, as V does. It returns what ends that.
func (c *checker) keepsLocked(x syntax.Expr) (unlock func()) {
	ix, ok := bare(x).(*syntax.Index)
	if !ok || c.info == nil || c.locks > 0 || !c.shares() || !c.sharedMap(ix.X) {
		return nil
	}
	n := len(c.locked)
	c.locked, c.reading = append(c.locked, path(ix.X)), append(c.reading, true)
	c.locks++
	return func() {
		c.locks--
		c.locked, c.reading = c.locked[:n], c.reading[:n]
	}
}

// sharedReceiver reports the call of the method m, whose receiver is `shared`, of x, if that is not.
func (c *checker) sharedReceiver(x syntax.Expr, m *Member) {
	if !c.plainlyOrUnsafe() {
		return
	}
	switch y := bare(x).(type) {
	case *syntax.Ident:
		if o, _ := c.local(Plain(y.Name)); o == nil || o.Shared() {
			return
		}
	case *syntax.Selector:
		if f := c.fieldAt(y); f == nil || f.Shared() {
			return
		}
	case *syntax.Index:
		if c.sharedElement(y) != nil {
			return
		}
	default:
		return
	}
	c.rule(x, Error, "lock", "`"+m.Name+"` locks what it is called on, and `"+c.text(x)+"` is not `shared`")
}

// sharedVariable reports whether x is a variable with a map that is `shared`.
func (c *checker) sharedVariable(x syntax.Expr) bool {
	id, ok := x.(*syntax.Ident)
	if !ok {
		return false
	}
	o, _ := c.local(Plain(id.Name))
	if o == nil || !o.Shared() {
		return false
	}
	_, ok = c.base(o.Type).(*Map)
	return ok
}

// orShared reports the value that the block of x ends with, if it has to be a variable that is `shared`, which is what the function
// that is called gives.
func (c *checker) orShared(x *syntax.OrExpr) bool {
	call, ok := x.X.(*syntax.Call)
	if !ok || !c.ruled() {
		return false
	}
	id, ok := call.Fn.(*syntax.Ident)
	s, gives := last(x.Body).(*syntax.ExprStmt)
	if !ok || !gives {
		return false
	}
	o := c.lookupQuiet(Plain(id.Name))
	if o == nil || o.Kind != FnObj {
		return false
	}
	d, ok := o.Node.(*syntax.FnDecl)
	if !ok {
		return false
	}
	wrapped, ok := d.Ret.(*syntax.PrefixType)
	if !ok || wrapped.Op != syntax.Question && wrapped.Op != syntax.Not || !isShared(wrapped.X) {
		return false
	}
	if id, ok := bare(s.X).(*syntax.Ident); ok {
		if o, _ := c.local(Plain(id.Name)); o == nil || o.Shared() {
			return false
		}
	}
	c.errorf(s.X, "or-value", "this `or` must give what is `shared`, as `"+id.Name+"` does: keep it in a variable first, as in `shared x := "+c.text(s.X)+"`")
	return true
}

// calledUnlocked reports a call of the method m of x, if x is `shared` and not locked.
func (c *checker) calledUnlocked(x syntax.Expr, m *Member) {
	var raw bool
	switch c.base(c.info.typeOf(x)).(type) {
	case *Array, *Map, *Fixed:
		raw = true
	case nil, *Chan, *Thread:
		return
	}
	if shares(m.Obj) {
		if c.locks > 0 {
			c.rule(x, Error, "lock", "`"+m.Name+"` locks what it is called on: call it out of this lock")
		}
		return
	}
	if !raw && !m.Mut || m.Name == "str" {
		c.needsLock(x)
		return
	}
	if !m.Mut || raw && c.locks == 0 && (m.Name == "delete" || m.Name == "clear") && c.sharedMap(x) {
		return
	}
	at, name := c.unlocked(x, false)
	if at == nil {
		if id, ok := x.(*syntax.Ident); ok && raw {
			c.onlyRead(id)
		}
		return
	}
	c.rule(at, Error, "lock", "`"+name+"` is `shared`, and `"+m.Name+"` changes it: call it in "+c.lockFor(name, "lock"))
}

// passedUnlocked reports the argument a for p, a parameter of o, if it is `shared` and not locked.
// V does not look at what the methods of lists get.
func (c *checker) passedUnlocked(a *syntax.Arg, p *Param, o *Object) bool {
	if p.Kind == syntax.KwShared {
		return false
	}
	if o.Kind == MethodObj && o.Pkg == c.w.Builtin {
		if n, ok := c.w.OwnerOf(o).(*Named); ok && n.Name == "array" {
			return false
		}
	}
	if !p.Mut || !a.Mut {
		return c.needsLock(a.X)
	}
	at, name := c.unlocked(a.X, false)
	if at == nil {
		id, ok := a.X.(*syntax.Ident)
		return ok && c.onlyRead(id)
	}
	c.rule(at, Error, "lock", "`"+name+"` is `shared`: pass it as `mut` in "+c.lockFor(name, "lock"))
	return true
}

// givenAsShared reports the argument a for p, a parameter of the function called name, if only one of
// them is `shared`. It can have been written as `mut` too.
func (c *checker) givenAsShared(a *syntax.Arg, p *Param, name string) bool {
	if c.info == nil || !c.plain() {
		return false
	}
	shared := strings.HasPrefix(c.unit.File.Src[a.Pos():], "shared")
	why := ""
	switch {
	case !shared && p.Kind != syntax.KwShared:
		return false
	case !shared:
		why = "`" + name + "` needs this argument to be `shared`, as in `shared " + c.text(a.X) + "`"
	case p.Kind != syntax.KwShared && p.Mut:
		why = "`" + name + "` takes no `shared` argument: pass it as `mut` in a `lock`"
	case p.Kind != syntax.KwShared:
		why = "`" + name + "` takes no `shared` argument: read it in an `rlock`"
	default:
		switch x := bare(a.X).(type) {
		case *syntax.Ident:
			if o, _ := c.local(Plain(x.Name)); o == nil || o.Shared() {
				return false
			}
		case *syntax.Selector:
			if f := c.fieldAt(x); f == nil || f.Shared() {
				return false
			}
		default:
			return false
		}
		why = "`" + c.text(a.X) + "` is not `shared`, which `" + name + "` needs: declare it as `shared`"
	}
	c.rule(a, Error, "lock", why)
	return true
}

// takenUnlocked reports x, the value of a new variable, if it is `shared` and there is no lock.
func (c *checker) takenUnlocked(x syntax.Expr) {
	id, ok := x.(*syntax.Ident)
	if !ok || c.locks > 0 {
		return
	}
	if o, _ := c.local(Plain(id.Name)); o != nil && o.Shared() {
		c.rule(x, Error, "lock", "`"+id.Name+"` is `shared`: read it in `rlock "+id.Name+" { ... }`")
	}
}

// onlyRead reports x, that is changed, if the lock around it only lets it be read.
func (c *checker) onlyRead(x *syntax.Ident) bool {
	held, reading := c.hold(Plain(x.Name))
	if !held || !reading {
		return false
	}
	c.rule(x, Error, "lock", "an `rlock` only lets `"+x.Name+"` be read: change it in a `lock`")
	return true
}

// loopedUnlocked reports x, a list whose elements a loop changes, if it needs a lock for that.
func (c *checker) loopedUnlocked(x syntax.Expr) {
	id, ok := x.(*syntax.Ident)
	if !ok {
		return
	}
	if o, _ := c.local(Plain(id.Name)); o == nil || !o.Shared() || c.onlyRead(id) {
		return
	}
	if held, _ := c.hold(Plain(id.Name)); !held {
		c.rule(x, Error, "lock", "`"+id.Name+"` is `shared`: change its elements in "+c.lockFor(id.Name, "lock"))
	}
}

// holdsPointers reports whether x is a list of references to what is no struct, as `[]shared &int`, whose addresses V shows.
func (c *checker) holdsPointers(x syntax.Expr) bool {
	list, ok := c.base(c.typeQuietly(x)).(*Array)
	if !ok {
		return true
	}
	p, ok := c.under(list.Elem).(*Pointer)
	return ok && !c.isStruct(c.pointedLast(p))
}

// printed reports x, that is printed, if it is `shared` and not locked.
func (c *checker) printed(x syntax.Expr) {
	if e := c.sharedElement(x); e != nil {
		c.rule(e, Error, "lock", "the elements of `"+c.text(e.X)+"` are `shared`: give this one a name, with `shared x := "+c.text(e)+"`, and read that in an `rlock`")
		return
	}
	if (c.locksItself(x) || c.sharedElements(x)) && !c.holdsPointers(x) {
		c.rule(x, Error, "lock", "the elements of `"+c.text(x)+"` are `shared`, and V cannot show them together: give each one a name, as in `shared x := "+c.text(x)+"[0]`, and show that in an `rlock`")
		return
	}
	if n, ok := c.under(deref(c.typeQuietly(x))).(*Named); ok && c.isStruct(n) {
		if o := c.w.decl(c.pkg, n); o != nil && o.Lang == "" {
			for _, f := range c.w.info(o).fields {
				if d, ok := f.Node.(*syntax.Field); ok && holdsShared(d.Type) && !c.hasOwnStr(n) {
					c.rule(x, Error, "lock", "V shows addresses for what `"+f.Name+"` has, as its elements are `shared`: show the fields that can be read, one by one")
					return
				}
			}
		}
	}
	c.needsLock(x)
}
