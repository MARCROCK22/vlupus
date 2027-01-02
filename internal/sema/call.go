package sema

import (
	"cmp"
	"math"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

func (c *checker) call(x *syntax.Call, want Type) Type {
	if p, ok := x.Fn.(*syntax.PrefixType); ok && p.Op == syntax.Amp && len(x.Args) == 1 && !c.silent() {
		if id, ok := p.X.(*syntax.Ident); ok && id.Name == "map" { // the map of the runtime
			c.mute++ // `map` alone is reported in all other places
			of := c.expr(p, nil)
			c.mute--
			c.value(x.Args[0].X, nil)
			if t, ok := of.(*typeValue); ok {
				return t.T
			}
			return nil
		}
	}
	if id, ok := x.Fn.(*syntax.Ident); ok && id.Name == "map" && len(x.Args) == 1 && c.ruled() {
		told := c.told()
		how := ""
		switch t := c.value(x.Args[0].X, nil); {
		case c.pkg.Lookup("map") != nil:
			return nil
		case !known(t) || c.failed(told):
			return nil
		case isA[*Map](c.under(t)):
			how = ": use `" + c.text(x.Args[0].X) + "` as it is"
		}
		c.errorf(x, "cast", "V casts nothing to `map`, which is a type of the runtime"+how)
		return nil
	}
	var ft Type
	var m *Member
	c.callee = x.Fn
	if ix, ok := x.Fn.(*syntax.Index); ok { // name[T]()
		c.callee = ix.X
		c.optionFor(ix.Args)
	}
	if ofValue(x.Fn) {
		c.rule(x.Fn, Error, "comptime", "V converts nothing to the type of a value: write the type")
	}
	if c.partOf(x.Fn) {
		c.errorf(x.Fn, "cast", "V casts nothing to `"+c.text(x.Fn)+"`")
	}
	told := c.told()
	c.givenEarly(x)
	c.recvArgs, c.explicit = nil, nil
	if sel, ok := x.Fn.(*syntax.Selector); ok {
		ft, m = c.selector(sel, true)
		recv := c.recv
		if c.reported(told, "unhandled", sel.X) { // V does not look at the arguments then
			c.mute++
			defer func() { c.mute-- }()
		}
		c.record(sel, ft)
		if elem, ok := takesElements(sel, x, c.base(recv)); ok {
			return c.arrayCall(x, sel, ft, m, elem, want)
		}
		c.throughTwo(sel, recv)
		c.otherReceiver(sel, recv, m)
		if list, ok := c.base(recv).(*Array); ok {
			switch name := sel.Sel.Name; name {
			case "sort", "sorted":
				if len(x.Args) == 0 && !c.ordered(list.Elem) {
					c.errorf(sel.Sel, "condition", "`"+c.fmt(list.Elem)+"` does not define `<`, so `"+name+"` needs a condition, such as `a.x < b.x`")
				}
			case "insert", "prepend":
				defer c.inserts(x, name, recv)
			case "sort_with_compare", "sorted_with_compare":
				defer c.comparator(x, name, recv, c.told())
			}
		} else if sel.Sel.Name == "from" && len(x.Args) == 1 && m != nil && m.Obj == nil {
			defer c.fromWhat(x)
		}
		if list, ok := sel.X.(*syntax.ArrayLit); sel.Sel.Name == "to_fixed_size" && m != nil && m.Obj == nil && isList(c.under(recv)) && (!ok || list.Fixed) {
			c.rule(sel.Sel, Error, "no-member", "`to_fixed_size` goes right after the elements, as in `[1, 2].to_fixed_size()`: V has to see how many there are")
			return nil
		} else if ok && sel.Sel.Name == "to_fixed_size" {
			if elem := elemOf(c.under(recv)); elem != nil {
				return &Fixed{Elem: elem, Len: int64(len(list.Elems))}
			}
		}
		if c.overUnknown(sel, x, recv) {
			return nil
		}
		if m != nil && m.Mut {
			if m.Obj != nil && m.Obj.Kind == MethodObj && shares(m.Obj) {
				c.sharedReceiver(sel.X, m)
			} else {
				c.mutableReceiver(sel.X, m)
			}
		}
		if m != nil && m.Obj != nil && m.Obj.Kind == MethodObj && c.shares() {
			c.calledUnlocked(sel.X, m)
		}
		if m != nil && m.Obj == nil && sel.Sel.Name == "str" {
			c.strOfDrawn(sel.X, recv)
			c.noText(sel, recv)
		}
		if c.casts > 0 && (c.isApart(sel.X) || sel.Sel.Name == "type_name" && c.isSeveral(sel.X) && !c.isSum(c.whole(sel.X))) {
			c.untold(sel.X)
		}
		if name := sel.Sel.Name; m != nil && m.Obj == nil && (name == "type_name" || name == "type_idx") {
			c.unlabeled(sel, recv)
		}
		if sel.Sel.Name == "str" && len(x.Args) == 0 && c.shares() && (c.locksItself(sel.X) || c.sharedElements(sel.X)) {
			c.printed(sel.X)
		}
		if sel.Sel.Name == "str" && recv != nil && c.under(recv) == Char {
			c.mistake(sel.Sel, "argument", noChar("str", c.text(sel.X)))
		}
		if sel.Sel.Name == "str" && len(x.Args) == 0 && (m == nil || m.Obj != nil && m.Obj.Kind == FieldObj) {
			_, module := recv.(*moduleRef)
			if _, ok := c.base(ft).(*Fn); !ok && !module {
				if c.shares() {
					c.printed(sel.X)
				}
				if c.lastUse(sel) == nil {
					c.role(sel.Sel, OwnMethod, nil)
				}
				return String // everything has a method str, whatever its fields
			}
		}
	} else {
		ft = c.expr(x.Fn, nil)
		if ft == nil && calleeName(x) == "__addr" && len(x.Args) == 1 {
			if c.safely() {
				c.rule(x, Error, "unsafe", "`__addr` can only be called in an `unsafe` block: use `&` to refer to something")
			}
			if t := c.value(x.Args[0].X, nil); t != nil {
				return &Pointer{settle(t)}
			}
			return nil
		}
		if s, ok := x.Fn.(*syntax.StringLit); ok && s.Prefix == 'c' {
			return String // c'text'() converts it
		}
		if v, ok := x.Fn.(*syntax.EnumVal); ok && c.ruled() {
			c.rule(v, Error, "not-callable", "`."+v.Name.Name+"` is a value of an enum, and not a function: nothing is before the `.`")
		}
	}
	var obj *Object
	fn := x.Fn
	if ix, ok := fn.(*syntax.Index); ok {
		fn = ix.X
	}
	if m != nil && m.Obj != nil {
		obj = m.Obj
	} else if c.info != nil {
		for i := len(c.info.uses) - 1; i >= 0 && c.info.uses[i].Span.End() >= fn.Pos(); i-- {
			if c.info.uses[i].Span.End() == fn.End() {
				obj = c.info.uses[i].Obj
				break
			}
		}
	} else if c.lastEnd == int32(fn.End()) {
		obj = c.last
	}
	if sel, ok := fn.(*syntax.Selector); ok && fn != x.Fn && obj != nil && obj.Kind == MethodObj && obj.Mut { // x.f[int]()
		c.mutableReceiver(sel.X, &Member{Obj: obj, Name: obj.Name})
	}
	if inner, wrapped := unwrap(c.option(ft)); wrapped {
		if _, ok := c.base(inner).(*Fn); ok {
			c.mustUnwrap(x.Fn, ft)
		}
		ft = inner
	}
	if c.reported(told, "private", x.Fn) {
		f, _ := ft.(*Fn)
		c.mute++ // V does not look at the rest of the call either, nor at what it gives
		c.callFn(x, f, obj, nil)
		c.mute--
		return nil
	}
	fixed := c.recvArgs
	if m != nil {
		fixed = m.args
	}
	as := c.argsOf(obj, c.explicit, fixed)
	switch t := ft.(type) {
	case *typeValue: // a cast
		n := len(x.Args)
		if n == 1 {
			if _, missing := x.Args[0].X.(*syntax.BadExpr); missing {
				n = 0
			}
		}
		if ch, ok := x.Fn.(*syntax.ChanType); ok && len(c.tparams) == 0 {
			what := "a channel: make one with `" + c.text(ch) + "{}`"
			if ch.Thread {
				what = "a thread: `spawn` gives one"
			}
			c.errorf(x.Fn, "cast", "nothing can be converted to "+what)
			return t.T
		}
		if _, isFn := bare(x.Fn).(*syntax.FnType); !isFn && isA[*syntax.Paren](x.Fn) && c.ruled() {
			c.errorf(x.Fn, "cast", "V does not convert to a type between parentheses: write `"+c.text(bare(x.Fn))+"(...)`")
			return t.T
		}
		switch fn := bare(x.Fn).(type) {
		case *syntax.FnType:
			c.withoutBody(fn)
		case *syntax.Ident:
			if isA[*Thread](t.T) {
				c.errorf(fn, "cast", "nothing can be converted to a thread: `spawn` gives one")
				return t.T
			}
		case *syntax.PrefixType:
			if fn.Op == syntax.Amp && c.castInPlace(x, x, fn.X) {
				return t.T
			}
			id, ok := fn.X.(*syntax.Ident)
			if !ok || fn.Op != syntax.Question || c.told() != told {
				break
			}
			o, _ := c.local(Plain(id.Name))
			if o == nil {
				o = c.lookupQuiet(Plain(id.Name))
			}
			if o != nil && !o.Kind.IsType() {
				c.errorf(id, "unknown-type", "`"+id.Name+"` is not a type, as what follows a `?` has to be")
				return nil
			}
		}
		_, isParam := t.T.(*TypeParam)
		if n == 0 {
			p, _ := bare(x.Fn).(*syntax.PrefixType)
			if isParam || (known(t.T) || p != nil && p.Op == syntax.Question) && len(c.tparams) == 0 { // V does not look at the others in the instances of a function
				c.errorf(x, "count", "`"+c.unit.File.Src[x.Fn.Pos():x.Fn.End()]+"()` needs a value")
			}
			return t.T
		}
		if _, _, own := c.bounds(t.T); n > 1 && (own || isA[*Basic](t.T) || syntax.Casts(x.Fn)) { // V takes the others for what comes after it
			c.errorf(syntax.Span{P: x.Args[1].P, E: x.Args[n-1].E}, "count", "a conversion to `"+c.fmt(t.T)+"` takes only one value, got "+strconv.Itoa(n))
		}
		for i, a := range x.Args {
			if i > 0 {
				c.value(a.X, nil)
				continue
			}
			if _, isIdent := a.X.(*syntax.Ident); isIdent && t.T == nil {
				c.expr(a.X, nil)
				continue
			}
			w := t.T
			if _, enum := a.X.(*syntax.EnumVal); !enum {
				w = c.under(t.T)
			}
			number, written := writtenIn(a.X)
			if written {
				c.converted = number.lit
			}
			if m, ok := bare(a.X).(*syntax.MapLit); ok { // V does not look at what it has
				w = nil
				c.emptyAs(m, t.T)
			}
			if s, ok := bare(a.X).(*syntax.Selector); ok && c.writtenInC(s, w) || c.decidesAlone(a.X, w) {
				w = nil
			}
			if v, ok := bare(a.X).(*syntax.EnumVal); ok && isNumber(c.under(t.T)) {
				if e := c.onlyEnumWith(v.Name.Name); e != nil {
					w = e
				}
			}
			c.byItself(a.X)
			from, to := c.castFrom, c.castTo
			c.castFrom, c.castTo = a.X, t.T
			at := c.gives(a.X, w)
			c.castFrom, c.castTo = from, to
			if n == 1 {
				c.madeReference(x, t.T, at)
			}
			if written {
				c.inRange(a.X, t.T, toConvert)
			}
			if _, _, ok := c.bounds(t.T); ok && c.plain() && (at == FloatLit || isFloat(c.under(at))) {
				c.errorf(a.X, "cast", "only an `int` can be a `"+c.fmt(t.T)+"`: write `int("+c.text(a.X)+")`")
			} else if named, ok := t.T.(*Named); ok && isOption(c.option(named)) && !isA[*syntax.PrefixType](x.Fn) {
				c.mistake(x.Fn, "cast", "`"+c.fmt(named)+"` is an option: write `?"+c.source(x)+"`")
			} else if b, ok := c.under(at).(*Basic); ok && b == String && known(t.T) && isNumber(c.under(t.T)) && c.under(t.T) != Isize {
				use := "." + c.fmt(c.under(t.T)) + "()"
				switch c.under(t.T) {
				case Rune:
					use = ".runes()"
				case Char:
					use = "[0]"
				}
				c.mistake(a.X, "cast", "a string cannot be cast to `"+c.fmt(t.T)+"`: use `"+use+"`")
			} else if r, fails := at.(*Result); fails && n == 1 && known(t.T) {
				c.mustUnwrap(a.X, r)
			} else if told := c.told(); n == 1 && !c.withoutArgs(x.Fn, t.T) && !takesAddress(t.T, at) && !c.followsAlias(x, t.T, at, want) && !c.badCast(a.X, t.T, at) {
				c.convert(a.X, t.T, at)
				if o, ok := t.T.(*Option); c.told() == told && ok {
					c.castOption(a.X, o, at)
				} else if c.told() == told {
					c.cast(a.X, t.T, at)
				}
				if c.told() == told && (at != Nil && (c.unsafe == 0 || null(a.X) == "") || !strings.HasSuffix(c.unit.File.Src[:x.Pos()], "&")) { // &[]int(nil)
					c.reshapes(a.X, t.T, t.T, at)
				}
				if c.told() == told {
					c.recast(x, t.T, at)
					c.castsPointer(x, t.T, at)
				}
			}
		}
		if len(c.bare) > 0 {
			c.bareFns()
		}
		return t.T
	case *Fn:
		told := c.told()
		gives := c.callFn(x, t, obj, as)
		if len(c.bare) > 0 {
			c.losesBare(x, t, obj)
		}
		if c.told() == told && !c.printsDrawn(x, obj) {
			c.printsChar(x, obj)
		}
		if c.fn != nil && c.fn.self != nil {
			c.printsAgain(x, obj)
		}
		if obj != nil && obj.Pkg == c.w.Builtin && (obj.Name == "try_push" || obj.Name == "try_pop") {
			c.exchanged(x, obj)
		}
		return gives
	}
	if u, ok := c.base(ft).(*Fn); ok && u != nil {
		if isA[*syntax.Ident](x.Fn) && !c.isReference(x.Fn) && c.plain() && isA[*Pointer](c.under(ft)) {
			c.rule(x.Fn, Error, "not-callable", "`"+c.fmt(ft)+"` is a pointer to a function: follow it first, as in `(*"+c.text(x.Fn)+")(...)`")
		}
		return c.callFn(x, u, obj, nil)
	}
	if ft == Void && isA[*syntax.Call](bare(x.Fn)) { // f()()
		c.noValue(x.Fn)
	} else if known(ft) && ft != Void && !ofValue(x.Fn) {
		if b, ok := c.base(ft).(*Basic); ok && b != Voidptr && b != Nil && b != None {
			c.errorf(x.Fn, "not-callable", "`"+c.fmt(settle(ft))+"` is not a function")
		} else if isA[*syntax.Lit](x.Fn) { // nil, none
			c.rule(x.Fn, Error, "not-callable", "`"+c.fmt(ft)+"` is not a function")
		} else if obj == nil || obj.Kind != VariantObj { // payload has told about a variant
			c.notCallable(x.Fn, ft)
		}
	}
	if isA[*syntax.Ident](x.Fn) || isA[*syntax.ComptimeSelector](x.Fn) { // V looks at what is given to a method only if there is one
		defer c.namesOnly()()
	} else {
		c.mute++
		defer func() { c.mute-- }()
	}
	for _, a := range x.Args {
		c.expr(a.X, nil)
	}
	if sel, ok := x.Fn.(*syntax.Selector); ok {
		if page, ok := sel.X.(*syntax.ComptimeCall); ok && page.Name.Name == "veb" { // $veb.html()
			return c.library("veb", "Result")
		}
	}
	return nil
}

// isMutParam reports whether id is a parameter that is `mut`.
func (c *checker) isMutParam(id *syntax.Ident) bool {
	o, _ := c.local(Plain(id.Name))
	return o != nil && o.Mut && o.Kind == ParamObj
}

// ofC reports x, of type from, if it is a struct of C that is converted to a number or a string. One that V
// only knows the name of may be anything.
func (c *checker) ofC(x syntax.Expr, to, from Type) bool {
	n, ok := c.under(from).(*Named)
	u := c.under(to)
	if !ok || !isNumber(u) && u != String {
		return false
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Lang != "C" || o.Kind != StructObj || o.Unsure || o.HasAttr("typedef") && len(c.w.info(o).fields) == 0 {
		return false
	}
	if id, ok := bare(x).(*syntax.Ident); ok && c.isMutParam(id) {
		return false
	}
	c.errorf(x, "cast", "a struct such as `"+c.fmt(from)+"` cannot be cast to `"+c.fmt(to)+"`")
	return true
}

// convert reports a struct that is converted to something that it cannot be.
func (c *checker) convert(x syntax.Expr, to, from Type) {
	if len(c.tparams) > 0 {
		return
	}
	if !isAddress(c.under(to)) && c.furtherAway(x, to, from, casted) {
		return
	}
	fits := true
	if n, o := c.iface(to); o != nil {
		fits = c.assignable(n, from) // which also tells what goes together
	}
	if _, isThread := c.under(from).(*Thread); isThread {
		if u, ok := c.under(to).(*Basic); ok && (isNumber(u) && u != Usize && u != Isize || u == String || u == Bool) {
			c.errorf(x, "cast", "a thread cannot be cast to `"+c.fmt(to)+"`: `.wait()` gives its value")
		}
		return
	}
	if c.ofC(x, to, from) || !c.isStruct(from) {
		return
	}
	for p, ok := x.(*syntax.Paren); ok; p, ok = x.(*syntax.Paren) {
		x = p.X
	}
	id, variable := x.(*syntax.Ident)
	if variable {
		if u := c.under(to); c.isMutParam(id) && (!isNumber(u) && u != String || isNumber(u) && !isFloat(u) && u != Rune) {
			return // it is a reference, which has a number
		}
	}
	if c.isItself(x, from) && c.plainlyOrUnsafe() && c.refusesStructs(to) {
		how := ""
		if isAddress(c.under(to)) {
			how = ": cast a reference to it, as in `" + c.fmt(to) + "(&x)`"
		}
		c.rule(x, Error, "cast", "a struct such as `"+c.fmt(from)+"` cannot be cast to `"+c.fmt(to)+"`"+how)
		return
	}
	switch u := c.under(to).(type) {
	case *Basic:
		if u == Uint || u == Usize || u == Isize || u == Char { // V takes anything for them
			return
		}
		if isNumber(u) || u == String {
			c.errorf(x, "cast", "a struct such as `"+c.fmt(from)+"` cannot be cast to `"+c.fmt(to)+"`")
		}
	case *Named:
		_, cast := c.castOf(path(x))
		if cast && c.wraps(from, u) {
			return // V converts what it holds
		}
		c.checkVariant(x, u, from)
		if o := c.w.decl(c.pkg, u); !cast && !fits {
			c.errorf(x, "cast", "`"+c.fmt(from)+"` does not implement `"+c.fmt(to)+"`")
		} else if o != nil && o.Kind == InterfaceObj {
			c.callsNothing(x, from, to)
		}
		if o := c.w.decl(c.pkg, u); !cast && fits && variable && o != nil && o.Kind == InterfaceObj && !slices.Contains(c.locked, path(x)) &&
			slices.ContainsFunc(c.w.Demands(c.pkg, o), func(m Member) bool { return !m.Method && m.Mut }) {
			c.immutable(id, "convert it to `"+c.fmt(to)+"`") // which would have the variable itself
		}
	}
}

// isItself reports whether x, of the struct t, surely is the struct itself and no reference to it.
func (c *checker) isItself(x syntax.Expr, t Type) bool {
	switch y := bare(x).(type) {
	case *syntax.StructLit, *syntax.ArrayLit, *syntax.MapLit, *syntax.StringLit, *syntax.If, *syntax.Match:
		return true
	case *syntax.Ident:
		if o, _ := c.local(Plain(y.Name)); o != nil {
			return !o.Refers() && o.Type != nil && identical(o.Type, t)
		}
		o := c.lookupQuiet(Plain(y.Name))
		return o != nil && o.Kind.isValue() && o.Type != nil && identical(o.Type, t)
	case *syntax.Selector, *syntax.Index, *syntax.Call:
		_, cast := c.castOf(path(y))
		return !cast
	case *syntax.Unary:
		return y.Op == syntax.Star
	}
	return false
}

// refusesStructs reports whether t is of numbers that stand for something: references, functions, values of an enum, or a list with
// its elements in their place. C converts no struct to one.
func (c *checker) refusesStructs(t Type) bool {
	switch u := c.under(t).(type) {
	case *Basic:
		return isRawPointer(u)
	case *Pointer:
		return known(u.Elem) && !c.isSum(u.Elem) && c.interfaceOf(u.Elem) == nil
	case *Option:
		e := c.under(u.Elem)
		return isNumber(e) || isA[*Fn](e)
	case *Fn, *Fixed:
		return true
	case *Named:
		return c.isKind(u, EnumObj)
	}
	return false
}

// withoutArgs reports x, the type t that something is cast to, if it lacks its type parameters.
func (c *checker) withoutArgs(x syntax.Expr, t Type) bool {
	t, wrapped := unwrap(t)
	p, far := t.(*Pointer)
	if far {
		t = p.Elem
	} else if l, ok := t.(*Array); ok && len(c.tparams) == 0 {
		t = l.Elem
	}
	n, ok := t.(*Named)
	if !ok || len(n.Args) > 0 {
		return false
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || far && o.Kind != InterfaceObj && (wrapped || len(c.tparams) > 0) || o.Kind != SumObj && o.Kind != StructObj && o.Kind != InterfaceObj || o.Lang != "" || o.Unsure || len(o.TypeParams()) == 0 {
		return false
	}
	c.needsArgs(x, o)
	return true
}

// wraps reports whether t is a struct with a field `value` of type of and nothing else.
func (c *checker) wraps(t, of Type) bool {
	n := c.under(t).(*Named)
	o := c.w.decl(c.pkg, n)
	in := c.w.info(o)
	return len(in.fields) == 1 && in.fields[0].Name == "value" && len(in.embeds) == 0 && identical(c.under(subst(in.fields[0].Type, typeArgs(o.TypeParams(), n.Args))), of)
}

// GivesPage reports whether a method that returns t handles requests of veb, which
// passes them the context `ctx` even if they do not declare it.
func GivesPage(t Type) bool {
	n, ok := t.(*Named)
	return ok && n.Name == "Result" && n.Mod == "veb"
}

// GivesContext reports whether o, the struct Context of a module, is what V looks for to
// give `ctx` to the methods that handle requests and do not declare it.
func (w *World) GivesContext(o *Object) bool {
	for _, m := range o.Pkg.methods {
		if sig := w.Signature(m); sig != nil && GivesPage(sig.Ret) && !slices.ContainsFunc(sig.Params, func(p Param) bool { return p.Name == "ctx" }) {
			return true
		}
	}
	return false
}

// isContext reports whether p is the context of a request. A function that returns page and has
// one does not get another.
func (c *checker) isContext(p *syntax.Param, page *Named) bool {
	if p.Name == nil {
		return false
	}
	o, _ := c.local(Plain(p.Name.Name))
	if o == nil || c.base(o.Type) == nil {
		return false
	}
	context := &Named{Pkg: page.Pkg, Mod: page.Mod, Name: "Context"}
	return identical(c.base(o.Type), context) || c.embeds(o.Type, context, false, map[*Object]bool{})
}

// answers reports the parameters of d, which answers requests, that veb cannot give. isContext tells which
// is the context of the request.
func (c *checker) answers(d *syntax.FnDecl, isContext func(*syntax.Param) bool) {
	for _, p := range d.Params {
		if p.Name == nil || p.Type == nil {
			continue
		}
		o, _ := c.local(Plain(p.Name.Name))
		if o == nil || !known(o.Type) {
			continue
		}
		if isContext(p) {
			if !p.Mut {
				c.rule(p.Name, Error, "parameter", "the context of a request has to be `mut`, as in `mut "+p.Name.Name+" "+c.fmt(deref(o.Type))+"`")
			}
			continue
		}
		u := c.under(o.Type)
		if u == String || u == Bool || isNumber(u) && !isFloat(u) && u != Rune && u != Char || c.interfaceOf(o.Type) != nil {
			continue
		}
		c.rule(p.Type, Error, "parameter", "veb gives `"+p.Name.Name+"` from the text of the request, so it can be a `string`, an integer or a `bool`, and not `"+c.fmt(o.Type)+"`")
	}
}

// mutableReceiver reports a call that changes a variable declared without `mut`.
func (c *checker) mutableReceiver(x syntax.Expr, m *Member) {
	if c.silent() {
		return
	}
	if len(c.tparams) > 0 { // V only looks at variables there
		if _, ok := x.(*syntax.Ident); !ok || m.Obj != nil && (len(m.Obj.TypeParams()) > 0 || m.Obj.Owner != nil && m.Obj.Owner.Kind == InterfaceObj) {
			return
		}
		if n, ok := deref(c.under(c.info.typeOf(x))).(*Named); ok && (m.Obj == nil || len(n.Args) > 0) {
			return // the methods of flags have no declaration
		}
	}
	if (m.Name == "delete" || m.Name == "clear") && c.locksMap(x) {
		return
	}
	unsafe := c.unsafe > 0
	written := !unsafe // whether V looks at a value that is in no variable
	if m.Obj != nil {
		if c.ofArray(m.Obj) { // and not one such as strings.Builder
			written = true
			if _, raw := c.under(c.info.typeOf(x)).(*Named); raw || !changesArray[m.Name] {
				return // builtin has the struct itself
			}
			unsafe = unsafe && m.Name == "sort" // V only lets this one change it then
		}
	}
	for !slices.Contains(c.locked, path(x)) {
		switch t := x.(type) { // V changes what they have in its place
		case *syntax.Paren:
			x = t.X
			continue
		case *syntax.Postfix:
			x = t.X
			continue
		case *syntax.OrExpr:
			x = t.X
			continue
		case *syntax.Unary:
			if t.Op == syntax.Amp {
				x = t.X
				continue
			}
		}
		t := c.under(c.info.typeOf(x))
		if in, wrapped := unwrap(t); wrapped {
			t = c.under(in)
		}
		if _, ok := t.(*Pointer); ok && m.Obj != nil { // and not a method of the flags
			return // a method can change what it refers to, but an assignment cannot
		}
		switch t := x.(type) {
		case *syntax.Index:
			if x = t.X; c.locksMap(x) {
				return
			}
		case *syntax.Selector:
			switch c.info.typeOf(t.X).(type) {
			case *moduleRef:
				if !unsafe {
					c.constantOf(t, "call `"+m.Name+"` on it")
				}
				return
			case *typeValue: // a value of an enum
				if written {
					c.unchangeable(x, m.Name)
				}
				return
			}
			x = t.X
		case *syntax.Ident:
			if !unsafe || m.Name == "move" && isA[*Map](c.base(c.info.typeOf(t))) {
				c.immutable(t, "call `"+m.Name+"` on it")
			}
			return
		case *syntax.Unary:
			if t.Op != syntax.Star {
				return
			}
			x = t.X
		default:
			if written {
				c.unchangeable(x, m.Name)
			}
			return
		}
	}
}

// ofArray reports whether m is a method of all arrays.
func (c *checker) ofArray(m *Object) bool {
	n, ok := c.w.OwnerOf(m).(*Named)
	return ok && n.Name == "array"
}

// changesArray has the methods of arrays that V refuses to call on an array
// declared without `mut`. It allows the rest that all arrays have, such as trim, although
// they change it.
var changesArray = map[string]bool{
	"clear": true, "delete": true, "delete_last": true, "insert": true, "move": true, "pop": true, "pop_left": true, "prepend": true,
	"reverse_in_place": true, "sort": true, "sort_with_compare": true, "try_push": true, "try_insert": true,
}

// callFn checks a call of a function of type f, which is obj if it is known. as has what is known of
// its type arguments, nil if nobody asks for them.
func (c *checker) callFn(x *syntax.Call, f *Fn, obj *Object, as map[string]Type) Type {
	if f == nil {
		for _, a := range x.Args {
			c.expr(a.X, nil)
		}
		return nil
	}
	name := calleeName(x)
	if obj != nil && c.info != nil {
		c.info.calls = append(c.info.calls, CallInfo{x, obj, name, f})
	} else if c.info != nil {
		c.info.calls = append(c.info.calls, CallInfo{x, nil, name, f})
	}
	if obj != nil && obj.Kind == MethodObj && GivesPage(f.Ret) && len(x.Args) > 0 && x.Args[0].Mut && (len(f.Params) == 0 || !f.Params[0].Mut) {
		// Handlers can be called with the context that they do not declare.
		f = &Fn{Params: append([]Param{{Name: "ctx", Mut: true}}, f.Params...), Variadic: f.Variadic, Ret: f.Ret}
	}
	if obj != nil && (obj.Kind == FnObj || obj.Kind == MethodObj) {
		c.dangerous(x, obj, name)
		if obj.HasAttr("noreturn") || obj.Pkg == c.w.Builtin && (obj.Name == "panic" || obj.Name == "exit") {
			c.ends = x
		}
		c.oldCall(x, obj)
		c.cannotCall(x, obj)
		if obj.Unsure { // another declaration may be the one in use
			defer c.namesOnly()()
			if f.Ret == Void {
				f = &Fn{Params: f.Params, Variadic: f.Variadic}
			}
		}
		if anyArgument[obj.Name] && obj.Pkg.Name == "builtin" {
			c.argCount(x, f, name, len(x.Args), false)
			if obj.Name == "copy" && len(x.Args) == 2 {
				c.copyCall(x.Args[0], x.Args[1], f, obj)
				return f.Ret
			}
			for i, a := range x.Args {
				c.whichEnum(a.X)
				t := c.value(a.X, nil)
				if r, ok := t.(*Result); ok {
					c.dropped(a.X, r)
				} else if t == Void {
					c.noValue(a.X)
				}
				if i < len(f.Params) && f.Params[i].Mut && !a.Mut {
					c.needsMut(a.X, t, name, &f.Params[i])
				} else if i < len(f.Params) && (!f.Variadic || i < len(f.Params)-1) {
					c.notMut(a, name, &f.Params[i])
				}
				if c.shares() {
					c.printed(a.X)
				}
				c.followsHeld(a.X)
				if a.Spread && strings.HasSuffix(strings.TrimSuffix(name, "ln"), "print") && c.ruled() {
					c.errorf(a, "misplaced", "`"+name+"` takes one value, not those of a list: give it the list without `...`")
				}
			}
			return f.Ret
		}
		// json.decode(T, text) names its result type in the first argument.
		if obj.Name == "decode" && len(x.Args) >= 2 && obj.Pkg.Name == "json" {
			t := c.typ(x.Args[0].X)
			for _, a := range x.Args[1:] {
				c.value(a.X, String)
			}
			return &Result{t}
		}
		if obj.Lang == "C" && obj.Name == "va_arg" && len(x.Args) == 2 { // so does C.va_arg(T, list)
			t := c.typ(x.Args[0].X)
			c.value(x.Args[1].X, nil)
			return t
		}
	}
	whole := x
	if args, are := c.byName(x, f, obj); args != nil {
		x = &syntax.Call{}
		*x = *whole
		x.Args = args
	} else if are {
		if len(obj.TypeParams()) > 0 {
			return nil
		}
		return f.Ret
	}
	_, alone := x.Fn.(*syntax.Ident) // V looks at what is given to `sleep` as if it was not of C, and does not for `C.sleep`
	foreign := obj != nil && obj.Lang != "" && !alone || obj == nil && c.waits(x)
	counts := !foreign || obj != nil && obj.Lang == "C" && given(x) != len(f.Params) && c.decides(obj)

	infer := map[string]Type{}
	var generic []string
	ix, _ := x.Fn.(*syntax.Index) // f[int](x) leaves nothing to infer
	if obj != nil && (obj.Kind == FnObj || obj.Kind == MethodObj) && (ix == nil || len(ix.Args) < len(obj.TypeParams())) {
		generic = obj.TypeParams()
		if ix, ok := x.Fn.(*syntax.Index); ok { // f[T](x) says them
			generic = generic[min(len(ix.Args), len(generic)):]
		}
		if isSpec(obj) && !c.promising {
			c.errorf(x.Fn, "contract", "`"+obj.Name+"` is a `spec fn`: only the conditions of other functions call it")
		}
		if d, ok := obj.Node.(*syntax.FnDecl); ok && d.Static != nil {
			if o := obj.Pkg.Lookup(d.Static.Name); o != nil {
				generic = append(generic, o.TypeParams()...)
			}
		}
	}
	hint := func(t Type, literals bool) Type {
		if len(generic) == 0 {
			return t
		}
		m := map[string]Type{}
		for _, g := range generic {
			m[g] = infer[g]
			if v := infer[g]; !literals && (v == IntLit || v == FloatLit) {
				m[g] = nil // the next argument may decide
			}
		}
		return subst(t, m)
	}
	settled := func() map[string]Type {
		m := map[string]Type{}
		for _, g := range generic {
			m[g] = settle(infer[g])
		}
		return m
	}

	// others learns from the arguments that come after a lambda, which has no types.
	others := func(args []*syntax.Arg, pos int) {
		for i, a := range args {
			_, isLambda := a.X.(*syntax.Lambda)
			if a.Name != nil || a.Spread || pos+i >= len(f.Params) {
				return
			}
			if !isLambda {
				unify(f.Params[pos+i].Type, c.typeQuietly(a.X), infer)
			}
		}
		for g, t := range infer {
			infer[g] = settle(t)
		}
	}

	pos := 0 // positional values so far
	type untyped struct {
		param Type
		value syntax.Expr
	}
	var rest []untyped // they tell what the other arguments do not
	spread := false
	filled := false // the options are complete: what follows is the next argument
	miscounted, doubt := false, false
	if counts && !c.silent() && given(x) != len(f.Params) { // half of a call has a place for what comes next
		miscounted, doubt = c.miscounted(x, f)
		c.info.miscounted = c.info.miscounted || miscounted
	}
	var options *syntax.StructLit
	optionsAt := func(pos int) *Named { return c.w.options(c.pkg, f.Shown(), pos) }
	var fills *Named // the struct of the named arguments
	from := c.recorded()
	for i, a := range x.Args {
		if miscounted {
			if joins(x, i) {
				pos--
			}
			if n := optionsAt(pos); n != nil && a.Name != nil {
				if m, found := c.written(n, a.Name.Name, false); found == present && !m.Method {
					c.useMember(a.Name, &m)
				}
			}
			if tup, ok := c.value(a.X, nil).(*Tuple); ok {
				if _, plain := a.X.(*syntax.Call); !plain && pos+len(tup.Elems) <= len(f.Params) {
					c.passesOn(x, a.X, tup, f, name, pos)
				}
				pos += len(tup.Elems) - 1
			}
			pos++
			continue
		}
		if a.Name != nil || a.Spread && optionsAt(pos) != nil && pos >= len(f.Params)-1 && !f.Variadic {
			// Trailing `name: value` arguments build the last parameter.
			if options == nil {
				options = &syntax.StructLit{}
			}
			if n := optionsAt(pos); n != nil && a.Name != nil {
				fills = n
				got, field := c.fieldValue(a, hint(n, false).(*Named), nil, true)
				if o := c.w.decl(c.pkg, n); field != nil && field.Owner == o && len(generic) > 0 {
					unify(subst(field.Type, typeArgs(o.TypeParams(), n.Args)), got, infer)
				}
			} else {
				c.value(a.X, nil)
				if t := paramAt(f, pos); a.Name != nil && (!foreign || obj != nil && obj.Lang == "C" && c.decides(obj)) && n == nil && known(t) && !joins(x, i) {
					c.errorf(a, "mismatch", "`"+name+"` expects `"+c.fmt(t)+"` here, and `"+a.Name.Name+": value` is for a struct")
				}
			}
			continue
		}
		if options != nil && !filled {
			filled = true
			pos++
		}
		var p *Param
		switch {
		case pos < len(f.Params):
			p = &f.Params[pos]
		case f.Variadic && len(f.Params) > 0:
			p = &f.Params[len(f.Params)-1]
		}
		variadic := f.Variadic && pos >= len(f.Params)-1
		var pt Type
		if p != nil && len(generic) > 0 {
			if in, _ := unwrap(p.Type); !isA[*TypeParam](in) || p.Mut { // a number before it only takes the type of another one
				for _, g := range generic {
					if t := infer[g]; (t == IntLit || t == FloatLit) && uses(p.Type, g) {
						infer[g] = settle(t)
					}
				}
			}
		}
		if p != nil {
			if _, isLambda := a.X.(*syntax.Lambda); isLambda && len(generic) > 0 {
				others(x.Args[i+1:], pos+1)
			}
			pt = hint(p.Type, false)
		}
		if a.Spread {
			spread = true
			pos++
			if list, ok := a.X.(*syntax.ArrayLit); ok && !variadic { // V does not compare what is in it
				for _, e := range list.Elems {
					c.value(e, nil)
				}
				if len(list.Elems) > 0 && isA[*syntax.EnumVal](list.Elems[0]) {
					c.mistake(list.Elems[0], "no-type", "nothing tells here which enum this is of: write its name before the dot")
				}
				if !foreign {
					c.spreadArg(x, f, name, i, pos-1, c.typeQuietly(list))
				}
				continue
			}
			told := c.told()
			at := c.value(a.X, &Array{pt})
			if isA[*syntax.ArrayLit](a.X) && !c.failed(told) {
				at = c.typeQuietly(a.X)
			}
			if !foreign && !c.failed(told) {
				c.spreadArg(x, f, name, i, pos-1, at)
			}
			continue
		}
		want := pt
		if _, ok := a.X.(*syntax.Lambda); ok && len(generic) > 0 {
			if w, ok := pt.(*Fn); ok { // what its parameters are cannot wait for the next argument
				want = &Fn{Params: hint(p.Type, true).(*Fn).Params, Variadic: w.Variadic, Ret: w.Ret}
			}
		}
		told := c.told()
		if !foreign && (isA[*syntax.Binary](a.X) || isA[*syntax.Unary](a.X)) {
			c.passing = a.X
		}
		outer := c.givenTo
		c.givenTo = bare(a.X)
		if variadic && pos >= len(f.Params)-1 {
			c.oneOf = c.givenTo
			if pos >= len(f.Params) {
				c.fellow = c.givenTo
			}
		}
		at := c.value(a.X, want)
		c.givenTo = outer
		if tup, ok := at.(*Tuple); ok { // f(g()) with several results
			if !foreign && len(generic) == 0 || variadic && !foreign {
				c.passesOn(x, a.X, tup, f, name, pos)
			}
			pos += len(tup.Elems)
			continue
		}
		if len(generic) > 0 && p != nil {
			tp, ok := p.Type.(*TypeParam)
			if at == nil {
				if ok && infer[tp.Name] == nil && len(rest) == 0 { // V does not wait for the next ones
					c.whichEnum(a.X)
				}
				if ok && c.casts > 0 {
					c.ofFirst(a.X, infer[tp.Name], name, tp)
				}
				rest = append(rest, untyped{p.Type, a.X})
			}
			if ok {
				lit := infer[tp.Name]
				if _, isNamed := at.(*Named); isNamed && (lit == IntLit || lit == FloatLit) && (c.assignable(at, lit) || isNumber(c.under(at))) {
					infer[tp.Name] = at // a number that was before it takes its type
				}
			}
			if isA[*syntax.Lit](a.X) {
				unify(p.Type, at, infer)
			} else {
				unify(p.Type, settle(at), infer) // only a number alone waits for what the next ones are
			}
			c.implement(p.Type, at, infer)
			pt = hint(p.Type, false)
		}
		pos++
		if p != nil && !p.Mut && !foreign {
			c.uncopied(a.X, pt, "passed by value")
		}
		if a.Mut && p != nil && !foreign && c.givenAsShared(a, p, name) {
			continue
		}
		if a.Mut && p != nil && !foreign {
			if p.Mut {
				c.givenAsMut(a, pt, obj)
				if c.withoutSlot(a, pt, at, obj) {
					continue
				}
			} else if (!f.Variadic || p != &f.Params[len(f.Params)-1]) && (obj == nil || !c.ofArray(obj) && obj.Name != "try_pop") { // V changes this one
				c.notMut(a, name, p)
			}
		}
		if p != nil && obj != nil && c.shares() && c.passedUnlocked(a, p, obj) {
			continue
		}
		if p == nil || foreign {
			surely := foreign && !variadic && obj != nil && obj.Lang == "C" && c.decides(obj)
			if r, ok := at.(*Result); ok && foreign {
				c.mustUnwrap(a.X, r)
			} else if surely && at == Void {
				c.noValue(a.X)
			} else if surely && c.misfits(pt, at) {
				c.misfit(a.X, pt, at, name, p, pos)
			} else if surely && at == IntLit && isNumber(c.under(pt)) {
				c.inRange(a.X, pt, toPass)
			} else if _, wrapped := unwrap(c.option(at)); surely && (wrapped || at == None) && !isOption(c.option(pt)) && !c.isIError(pt) {
				if at == None {
					c.misfit(a.X, pt, at, name, p, pos)
				}
				c.mustUnwrap(a.X, c.option(at))
			} else if surely && pt == Voidptr {
				if !strings.HasPrefix(obj.Name, "C.va_") && !strings.HasPrefix(obj.Name, "va_") {
					c.withoutPlace(a, at, true)
				}
			} else if surely && c.plainlyOrUnsafe() && !c.failed(told) && !c.passesToC(a.X, pt, at) {
				c.misfit(a.X, pt, at, name, p, pos)
			}
			continue
		}
		if variadic {
			if _, isList := c.under(at).(*Array); isList && c.assignable(&Array{pt}, at) {
				c.packed(x, a, pt, at)
				continue
			}
		}
		if _, isLit := x.Fn.(*syntax.FnLit); isLit && strings.HasPrefix(c.unit.File.Src[a.Pos():], "shared") {
			continue // V does not look at what it is, as it does for a function with a name
		}
		if pt == Voidptr && !variadic && isWritten(a.X) && obj != nil && c.wantsPointers(obj) {
			c.errorf(a.X, "mismatch", "`"+name+"` expects a pointer, which a value written in the call does not have")
			continue
		}
		if at == IntLit && pos <= len(f.Params) && !(obj != nil && obj.Pkg == c.w.Builtin && (obj.Name == "contains" || strings.HasSuffix(obj.Name, "index"))) {
			c.inRange(a.X, pt, toPass)
		}
		c.unfilled(a.X, pt, "argument")
		if pt == Voidptr && !variadic && c.spawning != whole && obj != nil && c.wantsPointers(obj) && c.withoutPlace(a, at, false) {
			continue
		}
		if c.reported(told, "address", a.X) {
			continue
		}
		if s, ok := bare(a.X).(*syntax.StringLit); ok && s.Prefix == 'r' && at == String { // V gives the letters of it
			if e := pointed(c.under(pt)); e != nil && (c.under(e) == U8 || c.under(e) == Char) {
				continue
			}
		}
		if !variadic && !a.Mut && !p.Mut && c.writtenFixed(x, a.X, p, pt, at, obj) {
			continue
		}
		if last := variadic && p == &f.Params[len(f.Params)-1]; last && !a.Mut && c.isSum(at) && c.turning(a.X) != nil && isA[*Pointer](c.under(pt)) && c.plainlyOrUnsafe() {
			c.misfit(a.X, pt, at, name, p, pos) // V gives the value itself
			continue
		}
		if obj != nil && c.ofArray(obj) && isFloat(c.under(pt)) && packed(c.under(at)) && c.plainlyOrUnsafe() { // [1.5].contains(u24(1))
			c.misfit(a.X, pt, at, name, p, pos)
			continue
		}
		c.argument(a, pt, at, name, p, pos, pos > len(f.Params) || variadic && p == &f.Params[len(f.Params)-1] && (at == IntLit || at == FloatLit) && c.isDistinct(pt) || obj != nil && at == IntLit && c.ofArray(obj))
	}
	if counts && !spread && !doubt {
		c.argCount(x, f, name, pos, options != nil && !filled)
		if !foreign && pos < len(f.Params) {
			c.leftOut(x, f, pos, fills)
		}
	}
	c.genericCall(x, obj, infer, miscounted)
	ret := f.Ret
	if len(generic) > 0 {
		for _, a := range rest {
			unify(a.param, c.macro(a.value), infer)
		}
		if obj != nil && ix == nil && len(constraintsOf(obj.Node)) > 0 {
			c.learn(obj, infer)
			c.allowed(obj, settled(), func(param string) syntax.Node { return givenFor(x, c.w.Signature(obj), param) })
		}
		m := settled()
		ret = subst(ret, m)
		if fills != nil {
			o := c.w.decl(c.pkg, fills)
			c.settleFields(o, x.Args, from, func(f *Object) Type {
				return subst(subst(f.Type, typeArgs(o.TypeParams(), fills.Args)), m)
			})
		}
		for p, t := range m {
			if as != nil && as[p] == nil {
				as[p] = t
			}
		}
	}
	if as != nil {
		c.request(whole, obj, as)
	}
	return ret
}

// paramAt returns the type of what f takes at pos, nil if it takes nothing there.
func paramAt(f *Fn, pos int) Type {
	if pos < len(f.Params) {
		return f.Params[pos].Type
	} else if f.Variadic {
		return f.Params[len(f.Params)-1].Type
	}
	return nil
}

// givenFor returns what says what the type parameter called param is in a call of f without type
// arguments: the first value that is given for one of that type, or else the whole call.
func givenFor(x *syntax.Call, f *Fn, param string) syntax.Node {
	for i, a := range x.Args {
		if i < len(f.Params) && a.Name == nil {
			if p, ok := deref(f.Params[i].Type).(*TypeParam); ok && p.Name == param {
				return a.X
			}
		}
	}
	return x
}

// misfits reports whether t is surely not what a parameter of a function of C asks for. V lets
// numbers and pointers be nearly any other, but not a string nor a struct.
func (c *checker) misfits(param, t Type) bool {
	if to, ok := c.under(param).(*Pointer); ok {
		if from, ok := c.under(t).(*Pointer); ok && c.misread(to, c.under(from.Elem)) && stored(c.under(to.Elem)) > 1 && stored(c.under(from.Elem)) > 1 {
			return true // but V does not know how many bits an int of C has
		}
	}
	if !known(param) || c.under(param) == Voidptr || c.assignable(param, t) || c.assignable(deref(param), t) {
		return false
	}
	n, ok := c.under(t).(*Named)
	if !ok || c.assignableArg(param, t) {
		return c.under(t) == String
	}
	o := c.w.decl(c.pkg, n)
	return o != nil && o.Kind == StructObj && o.Lang == ""
}

// wantsPointers reports whether a function, or a variable that holds one, does not take a value for
// a pointer. Those of builtin and sync do, for maps, lists and channels.
func (c *checker) wantsPointers(o *Object) bool {
	if o.Pkg == nil { // or it is a method that no code declares
		return o.Kind == VarObj || o.Kind == ParamObj
	}
	return o.Pkg != c.w.Builtin && o.Pkg.Name != "sync"
}

// waits reports a call to wait for a list of threads, which V lets have any arguments.
func (c *checker) waits(x *syntax.Call) bool {
	s, ok := x.Fn.(*syntax.Selector)
	if !ok || s.Sel.Name != "wait" || c.info == nil {
		return false
	}
	_, ok = deref(c.under(c.info.typeOf(s.X))).(*Array)
	return ok
}

// implement learns type arguments in m from what t has for the methods of the generic
// interface that a parameter asks for.
func (c *checker) implement(param, t Type, m map[string]Type) {
	n, ok := deref(param).(*Named)
	if !ok || len(n.Args) == 0 || t == nil {
		return
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != InterfaceObj {
		return
	}
	if a, ok := deref(t).(*Named); !ok || c.w.decl(c.pkg, a) == o {
		return
	}
	args := typeArgs(o.TypeParams(), n.Args)
	for _, want := range c.w.info(o).methods {
		if has, f := c.member(t, want.Name); f == present {
			unify(subst(c.w.Signature(want), args), has.Type, m)
		}
	}
}

// anyArgument lists the functions of builtin that take a value of any type.
var anyArgument = map[string]bool{"print": true, "println": true, "eprint": true, "eprintln": true, "panic": true, "copy": true}

// argument looks at a, of type at, given for the parameter p of the function called name. later
// tells that it is one of the last values of a variadic function, which V converts more easily.
func (c *checker) argument(a *syntax.Arg, pt, at Type, name string, p *Param, pos int, later bool) {
	if _, wrapped := unwrap(at); wrapped && (c.takesAll(pt) || pt == Voidptr && isPlace(a.X)) {
		return
	}
	if r, ok := at.(*Result); ok && !c.assignable(pt, at) {
		if c.lets(pt, r, "argument") {
			c.dropped(a.X, r)
		} else {
			c.mustUnwrap(a.X, r)
		}
		return
	}
	if at == Void {
		c.assign(a.X, pt, at, "argument")
		return
	}
	if c.noneForName(a.X, pt, at, "argument") {
		return
	}
	if n, face := c.iface(deref(pt)); face != nil && c.plain() { // V takes these where they are kept
		why := ""
		if isA[*Fn](c.under(at)) && !isPointer(pt) && !a.Mut {
			why = "a function implements no interface"
		} else if (isA[*Array](at) || isA[*Map](at)) && c.assignable(deref(pt), at) {
			if in := (&proof{env: c.env, bound: map[string]Type{}}).demands(n, face); len(in) > 0 {
				why = "what a list or a map has does not count in a call: convert it, as in `" + c.fmt(pt) + "(" + c.text(a.X) + ")`"
			}
		}
		if why != "" {
			c.errorf(a.X, "mismatch", "`"+name+"` expects `"+c.fmt(pt)+"`, not `"+c.fmt(at)+"`: "+why)
			return
		}
	}
	maybe, _ := unwrap(c.under(pt))
	if to, ok := c.under(maybe).(*Pointer); ok && at == IntLit && c.plain() && len(blocksOf(bare(a.X))) > 1 && !isNumber(c.under(to.Elem)) && c.refersToSum(to, at) == nil { // which has no address
		c.misfit(a.X, pt, Int, name, p, pos)
		return
	}
	if b, ok := bare(a.X).(*syntax.Builtin); ok && b.Kind == syntax.KwDump && isA[*Pointer](c.under(pt)) && known(at) && !isAddress(c.under(at)) && c.plainlyOrUnsafe() && c.turning(dumped(b)) == nil { // it has no address
		c.misfit(a.X, pt, at, name, p, pos)
		return
	}
	if c.asReference(a.X, pt, at) || !a.Mut && c.behind(a.X, pt, at, false) {
		return
	}
	if to, ok := c.under(pt).(*Pointer); ok && !a.Mut && !p.Mut && !later && known(at) && !isAddress(c.under(at)) && !strings.HasPrefix(name, "C.") && c.plainlyOrUnsafe() && c.assignable(to.Elem, at) {
		if fits, sure := c.refersTo(a.X, to.Elem, at, false, "argument"); sure && !fits {
			c.misfit(a.X, pt, at, name, p, pos)
			return
		}
	}
	if (name == "error" || name == "error_with_code") && pos == 1 && pt == String && c.isIError(at) && c.plain() {
		c.errorf(a.X, "mismatch", "`"+name+"` expects the text of an error, and this is one already: give `"+c.text(a.X)+".msg()`, or return it as it is")
		return
	}
	if c.keptElsewhere(a, pt, at, name, p) || !a.Mut && !p.Mut && !strings.HasPrefix(name, "C.") && (c.lambdaFor(a.X, pt, "argument") || c.noPointer(a.X, pt, at, "argument") || c.fnFromAddress(a.X, pt, at, "argument")) {
		return
	}
	if !a.Mut && !p.Mut && !later && (c.twiceReferred(a.X, pt, "argument") || c.heldGiven(a.X, pt)) {
		return
	}
	if c.overAddressed(a, pt, at, p, later) || c.unlikeElem(a.X, pt, at, name) || c.namedTwice(pt, at) {
		c.misfit(a.X, pt, at, name, p, pos)
		return
	}
	if u, ok := a.X.(*syntax.Unary); (!a.Mut && !p.Mut || ok && u.Op == syntax.Amp && c.isInterface(pt)) && !strings.HasPrefix(name, "C.") && c.furtherAway(a.X, pt, at, argued) {
		return
	}
	if pt == Voidptr && isOption(at) && c.lasts(a.X) {
		return
	}
	if !a.Mut && !p.Mut && c.givesTurned(a.X, pt, at) {
		c.misfit(a.X, pt, at, name, p, pos)
		return
	}
	if !later && c.unmixed(a.X, pt, at, "argument") {
		return
	}
	c.lending = p.Mut && a.Mut
	fits := c.assignableArg(pt, at) || c.byReference(a.X, pt, at, "argument") || c.eachFits(a.X, pt) || p.Mut && c.under(at) == Voidptr && !c.isSum(pt)
	c.lending = false
	if to, from := c.under(pt), c.under(at); !fits || c.misread(pt, at) || p.Mut && a.Mut && isNumber(to) && isNumber(from) && to != from {
		c.misfit(a.X, pt, at, name, p, pos)
		return
	}
	holds := pt
	if name == "malloc" {
		holds = Isize // whatever its declaration says
	}
	if !c.converts(a.X, pt, at, "argument") || (known(p.Type) || has(p.Type, isParam)) && !c.unit.File.Translated && !anyInt(name) && !later && c.mayLose(a.X, holds, at) {
		if !c.unlimitedBody() {
			c.misfit(a.X, pt, at, name, p, pos)
		}
		return
	}
	if c.isInterface(pt) {
		c.callsNothing(a.X, at, pt)
	}
	if p.Mut && !a.Mut {
		c.needsMut(a.X, at, name, p)
	} else if id, ok := a.X.(*syntax.Ident); a.Mut && ok { // V does not mind what a field or an element is of
		if (p.Mut || len(c.tparams) == 0) && !slices.Contains(c.locked, path(id)) { // `unsafe` does not help
			c.immutable(id, "pass it as `mut`")
		}
	} else if sel, ok := a.X.(*syntax.Selector); a.Mut && ok && c.constantOfType(sel) != nil {
		c.errorf(sel, "immutable", "cannot pass constant `"+c.text(sel)+"` as `mut`")
	}
}

// misfit reports x, of type t, that is given for p, of type param.
func (c *checker) misfit(x syntax.Expr, param, t Type, name string, p *Param, pos int) {
	what := "argument " + strconv.Itoa(pos)
	if p.Name != "" {
		what = "`" + p.Name + "`"
	}
	if !known(param) {
		param = p.Type // rather `[]T` than `[]unknown`
	}
	c.errorf(x, "mismatch", "`"+name+"` expects `"+c.fmt(param)+"` for "+what+", not `"+c.fmt(settle(t))+"`"+c.whyNot(param, t))
}

// isWritten reports whether x is a number, a text or the like, that V does not take for a pointer.
func isWritten(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Lit:
		return x.Kind != syntax.KwNone && x.Kind != syntax.KwNil && strings.Trim(x.Text, "0xob._") != ""
	case *syntax.StringLit:
		return x.Prefix != 'c' && x.Prefix != 'r'
	}
	return false
}

// needsMut reports x, that is given without `mut` to a function that changes it.
func (c *checker) needsMut(x syntax.Expr, t Type, name string, p *Param) {
	if !known(t) {
		return
	}
	how := "it needs a variable passed as `" + strings.TrimSpace(p.Prefix()) + "`"
	switch y := bare(x).(type) {
	case *syntax.Unary:
		if y.Op != syntax.Amp {
			break
		}
		how = "pass it as `" + p.Prefix() + c.unit.File.Src[x.Pos():x.End()] + "`"
	case *syntax.Ident, *syntax.Selector, *syntax.Index:
		how = "pass it as `" + p.Prefix() + c.unit.File.Src[x.Pos():x.End()] + "`"
	}
	c.errorf(x, "mut-argument", "`"+name+"` changes this argument, so "+how)
}

// optional reports whether an argument may be left out: a struct of options, or
// an option at the end.
func (c *checker) optional(t Type) bool {
	if isOption(c.under(t)) {
		return true
	}
	n, ok := c.base(t).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	return o == nil || o.HasAttr("params")
}

// joins reports whether the argument i of x is of the same struct as the one before: b in f(a: 1, b: 2).
func joins(x *syntax.Call, i int) bool {
	return i > 0 && x.Args[i].Name != nil && x.Args[i-1].Name != nil
}

// given returns how many arguments x has, where those with a name are one.
func given(x *syntax.Call) int {
	n := len(x.Args)
	for i := range x.Args {
		if joins(x, i) {
			n--
		}
	}
	return n
}

// miscounted reports a call that has too many arguments or too few whatever they are. V does
// not compare them with the parameters then. If it has too few, one that nothing is known about
// may be a call that gives several, and doubt is true.
func (c *checker) miscounted(x *syntax.Call, f *Fn) (is, doubt bool) {
	got := given(x)
	need, most := c.takes(f, got)
	if need <= got && got <= most {
		return false, false
	}
	few := got < need
	for _, a := range x.Args {
		if a.Spread {
			return false, false
		}
		if call, ok := a.X.(*syntax.Call); ok && a.Name == nil && few {
			switch t := c.typeQuietly(call).(type) {
			case *Tuple: // f(g())
				got += len(t.Elems) - 1
			case nil:
				doubt = doubt || !strings.HasPrefix(path(call.Fn), "C.")
			}
		}
	}
	need, most = c.takes(f, got)
	return doubt || got < need || got > most, doubt
}

// takes returns how many arguments f needs when it is given got of them, and how many it can have.
func (c *checker) takes(f *Fn, got int) (need, most int) {
	need = len(f.Params)
	if f.Variadic {
		return need - 1, math.MaxInt
	}
	most = need
	for got < need && c.optional(f.Params[need-1].Type) {
		if p := f.Params[need-1]; p.Mut && isOption(c.under(p.Type)) { // there is nothing to change
			break
		}
		need--
	}
	return need, most
}

func (c *checker) argCount(x *syntax.Call, f *Fn, name string, got int, options bool) {
	if options {
		got++
	}
	need, most := c.takes(f, got)
	if need <= got && got <= most {
		return
	}
	at := syntax.Span{P: x.LParen, E: int32(x.End())}
	if got > most && !options {
		first := x.Args[min(most, len(x.Args)-1)]
		at = syntax.Span{P: first.P, E: x.Args[len(x.Args)-1].E}
	}
	c.errorf(at, "count", "`"+name+"` expects "+count(need, "argument")+", got "+strconv.Itoa(got))
}

// takesElements reports whether x calls an array method whose argument may be an
// expression over `it`, or over `a` and `b`.
func takesElements(sel *syntax.Selector, x *syntax.Call, recv Type) (elem Type, ok bool) {
	switch recv.(type) {
	case *Array, *Fixed:
	default:
		return nil, false
	}
	if len(x.Args) == 0 || x.Args[0].Name != nil {
		return nil, false
	}
	switch sel.Sel.Name {
	case "sort_with_compare", "sorted_with_compare":
		_, isLambda := x.Args[0].X.(*syntax.Lambda) // whose parameters have no types
		return elemOf(recv), isLambda
	}
	return elemOf(recv), ofElements(sel.Sel.Name)
}

func ofElements(method string) bool {
	switch method {
	case "filter", "map", "any", "all", "count", "sort", "sorted":
		return true
	}
	return false
}

// overUnknown reads the argument of x.map(it.name) or x.sort(a < b) where nothing is known
// about x. It reports whether the call can be one of those.
func (c *checker) overUnknown(sel *syntax.Selector, x *syntax.Call, recv Type) bool {
	if _, param := deref(recv).(*TypeParam); recv != nil && !param {
		return false
	}
	if _, ok := takesElements(sel, x, &Array{}); !ok {
		return false
	}
	s := c.open(syntax.Span{P: x.LParen, E: int32(x.End())})
	switch x.Args[0].X.(type) {
	case *syntax.Lambda, *syntax.FnLit:
	case *syntax.Binary:
		if strings.HasPrefix(sel.Sel.Name, "sort") {
			c.magic("a", nil, sel.Sel)
			c.magic("b", nil, sel.Sel)
			break
		}
		c.magic("it", nil, sel.Sel)
	default:
		c.magic("it", nil, sel.Sel)
	}
	c.mute++
	c.expr(x.Args[0].X, nil)
	c.mute--
	c.close(s)
	return true
}

// staleOption reports whether x is an option that is known to have a value, and that is given another one somewhere in the function:
// V only takes it for that value in `list.map(x)` if nothing can have changed it by then.
func (c *checker) staleOption(x syntax.Expr) bool {
	id, ok := bare(x).(*syntax.Ident)
	return ok && c.fn != nil && c.wasOption(id) && slices.ContainsFunc(c.fn.body, func(s syntax.Stmt) bool { return sets(s, Plain(id.Name)) })
}

func (c *checker) arrayCall(x *syntax.Call, sel *syntax.Selector, ft Type, m *Member, elem, want Type) Type {
	fixed, _ := c.base(c.recv).(*Fixed)
	if f, ok := ft.(*Fn); ok && c.info != nil {
		var o *Object
		if m != nil {
			o = m.Obj
		}
		c.info.calls = append(c.info.calls, CallInfo{x, o, calleeName(x), f})
	}
	if m != nil && m.Mut {
		c.mutableReceiver(sel.X, m)
	}
	if m != nil && m.Obj != nil && c.shares() {
		c.calledUnlocked(sel.X, m)
	}
	name, arg := sel.Sel.Name, x.Args[0].X
	s := c.open(syntax.Span{P: x.LParen, E: int32(x.End())})
	_, isLambda := arg.(*syntax.Lambda) // it names its own parameters
	magic := func(name string) {
		if !isLambda {
			c.magic(name, elem, sel.Sel)
		}
	}
	fn := &Fn{Params: []Param{{Type: elem}}, Ret: Bool}
	switch name {
	case "sort_with_compare", "sorted_with_compare":
		p := Param{Type: &Pointer{elem}}
		fn = &Fn{Params: []Param{p, p}, Ret: Int}
	case "sort", "sorted":
		magic("a")
		magic("b")
		fn.Params = append(fn.Params, Param{Type: elem})
	case "map":
		magic("it")
		fn.Ret = nil
	default:
		magic("it")
	}
	var w Type = fn
	if !isLambda {
		w = Bool
		if name == "map" {
			w = nil
			if a, ok := c.base(want).(*Array); ok {
				w = a.Elem
			}
		}
	}
	told := c.told()
	if name == "sort" && isLambda {
		c.sorts = arg
	}
	if len(c.tparams) > 0 {
		c.eachOf = arg
	}
	at := c.value(arg, w)
	if len(c.tparams) == 0 && !c.failed(told) {
		gives := at
		if f, ok := at.(*Fn); ok && isLambda {
			gives = f.Ret
		}
		switch {
		case name == "sort" && !isLambda:
			c.comparison(arg)
		case (name == "sort" || name == "sorted" && !isLambda) && known(gives) && c.under(gives) != Bool && c.under(gives) != Nil:
			c.errorf(arg, "condition", "`"+name+"` needs a `bool` for each pair of elements, not `"+c.fmt(settle(gives))+"`")
		}
	}
	if !c.failed(told) {
		c.callback(name, arg, at, elem)
	}
	for _, a := range x.Args[1:] {
		c.value(a.X, nil)
	}
	c.close(s)
	if len(x.Args) > 1 {
		for _, a := range x.Args[1:] {
			c.value(a.X, nil)
		}
		c.argCount(x, &Fn{Params: make([]Param, 1)}, calleeName(x), len(x.Args), false)
	}
	if f, ok := c.base(at).(*Fn); ok && f != nil && isFunction(arg) {
		at = f.Ret
	}
	switch name {
	case "map":
		for i := range c.bare {
			if b := &c.bare[i]; b.x == arg {
				ret := c.w.Signature(b.o)
				b.lost = ret != nil && has(ret.Ret, isParam)
			}
		}
		if at == Void || c.staleOption(arg) {
			at = nil
		}
		if _, list := c.base(want).(*Array); fixed != nil && !list {
			return &Fixed{Elem: settle(at), Len: fixed.Len, By: fixed.By}
		}
		out := &Array{settle(at)}
		c.retype(sel.Sel, &Fn{Params: []Param{{Name: "callback", Type: &Fn{Params: []Param{{Type: elem}}, Ret: out.Elem}}}, Ret: out})
		return out
	case "filter", "any", "all", "count":
		if f, ok := at.(*Fn); ok && isLambda && f != nil {
			at = f.Ret
		}
		if isLambda && known(at) && at != Void && !c.failed(told) && c.under(at) != Bool && c.natureOf(nil, at) != unclear {
			c.mistake(arg, "condition", "`"+name+"` needs a `bool` for each element, not `"+c.fmt(settle(at))+"`")
			break
		}
		if name == "count" || isLambda {
			break
		}
		if b, ok := c.under(at).(*Basic); ok && b != Bool && b != Nil && b != Void || c.isStruct(at) {
			c.errorf(arg, "condition", "`"+name+"` needs a `bool` for each element, not `"+c.fmt(settle(at))+"`")
		}
	}
	if f, ok := ft.(*Fn); ok && f != nil {
		return f.Ret
	}
	return nil
}

// ordered reports whether there is an order for the values of t: a struct needs its own, as
// all that is not a number or a text.
func (c *checker) ordered(t Type) bool {
	if len(c.tparams) > 0 {
		return true
	}
	u, ok := c.under(t).(*Named)
	if !ok {
		n, isAlias := t.(*Named)
		switch c.under(t).(type) {
		case *Array, *Fixed, *Map:
			if isAlias {
				_, isAlias = c.ownMethod(n, "<")
			}
			return isAlias
		}
		return true
	}
	if o := c.w.decl(c.pkg, u); o == nil || o.Kind != StructObj && o.Kind != SumObj && o.Kind != InterfaceObj {
		return true
	}
	for _, n := range []Type{t, u} { // t may be an alias
		if n, ok := n.(*Named); ok {
			if _, ok := c.ownMethod(n, "<"); ok {
				return true
			}
		}
	}
	return false
}

// comparison checks the condition of `sort`. V takes only `<` or `>` there, between what it can
// get from `a` and `b`.
func (c *checker) comparison(x syntax.Expr) {
	b, ok := x.(*syntax.Binary)
	if !ok || b.Op != syntax.Lt && b.Op != syntax.Gt {
		c.errorf(x, "condition", "`sort` only takes a comparison with `<` or `>`, such as `a < b`")
		return
	}
	if p := path(b.X); p != "" && p == path(b.Y) {
		c.errorf(x, "condition", "this compares `"+c.text(b.X)+"` with itself")
		return
	}
	for _, side := range []syntax.Expr{b.X, b.Y} {
		if id := stranger(side); id != nil {
			c.errorf(id, "condition", "`sort` can only use `a` and `b` in its condition, not `"+Plain(id.Name)+"`")
			return
		}
		switch y := bare(side).(type) {
		case *syntax.Call:
			ok = !syntax.Casts(y.Fn)
		case *syntax.Lit, *syntax.StringLit, *syntax.StructLit, *syntax.Unary, *syntax.Binary, *syntax.OrExpr, *syntax.AsExpr:
			ok = false
		}
		if !ok {
			c.errorf(side, "condition", "`sort` can only compare `a` with `b`, or fields, elements and methods of them")
			return
		}
	}
}

// stranger returns the first name in x, as far as it is known what it is made of, that is neither
// `a` nor `b`.
func stranger(x syntax.Expr) *syntax.Ident {
	switch x := x.(type) {
	case *syntax.Ident:
		if x.Name != "a" && x.Name != "b" {
			return x
		}
	case *syntax.Paren:
		return stranger(x.X)
	case *syntax.Postfix:
		return stranger(x.X)
	case *syntax.Unary:
		return stranger(x.X)
	case *syntax.Selector:
		return stranger(x.X)
	case *syntax.Index:
		id := stranger(x.X)
		for _, a := range x.Args {
			id = cmp.Or(id, stranger(a))
		}
		return id
	case *syntax.Binary:
		return cmp.Or(stranger(x.X), stranger(x.Y))
	case *syntax.Call:
		if syntax.Casts(x.Fn) {
			return nil
		}
		fn := x.Fn
		if ix, ok := fn.(*syntax.Index); ok { // a.f[int]()
			fn = ix.X
		}
		id := stranger(fn)
		for _, a := range x.Args {
			id = cmp.Or(id, stranger(a.X))
		}
		return id
	}
	return nil
}

// isFunction tells `list.map(f)` from `list.map(it.f)`, which collects functions.
func isFunction(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Paren:
		return isFunction(x.X)
	case *syntax.FnLit, *syntax.Lambda, *syntax.Ident, *syntax.Index:
		return true
	case *syntax.Selector:
		return !strings.HasPrefix(path(x)+".", "it.")
	}
	return false
}

// typeQuietly types an expression without recording it or reporting problems.
func (c *checker) typeQuietly(x syntax.Expr) Type {
	info, outer := c.info, c.env.c
	c.info, c.env.c = nil, nil
	c.mute++
	t := c.value(x, nil)
	c.mute--
	c.info, c.env.c = info, outer
	return t
}

// typeNamed is typeQuietly for what may be a type as well, as in `typeof[T]()`.
func (c *checker) typeNamed(x syntax.Expr) Type {
	info, outer := c.info, c.env.c
	c.info, c.env.c = nil, nil
	c.mute++
	t := c.expr(x, nil)
	c.mute--
	c.info, c.env.c = info, outer
	if v, ok := t.(*typeValue); ok {
		return v.T
	}
	return t
}

// asType returns the type that x names, and false if it is no type.
func (c *checker) asType(x syntax.Expr) (Type, bool) {
	info, outer := c.info, c.env.c
	c.info, c.env.c = nil, nil
	c.mute++
	v, ok := c.expr(x, nil).(*typeValue)
	c.mute--
	c.info, c.env.c = info, outer
	if !ok {
		return nil, false
	}
	return v.T, true
}
