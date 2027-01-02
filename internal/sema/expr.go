package sema

import (
	"cmp"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

func (c *checker) record(x syntax.Expr, t Type) Type {
	if c.info != nil {
		c.info.types = append(c.info.types, typed{x, t})
	}
	return t
}

// value types an expression that must not be a type or a module.
func (c *checker) value(x syntax.Expr, want Type) Type {
	t := c.exprValued(x, want)
	switch t := t.(type) {
	case *typeValue:
		c.notType(x, t)
		if is := c.onlyEmpty(x, t); is != nil {
			return is
		}
		return nil
	case *moduleRef:
		c.notModule(x, t)
		return nil
	}
	return t
}

// valued is exprValued for what cannot be the name of a type nor of a module.
func (c *checker) valued(x syntax.Expr, want Type) Type {
	t := c.exprValued(x, want)
	c.notType(x, t)
	c.notModule(x, t)
	if v, ok := t.(*typeValue); ok {
		if is := c.onlyEmpty(x, v); is != nil {
			return is
		}
	}
	return t
}

// onlyEmpty reports x, the type t where a value goes, if it is of a list or a map: V takes it for an empty one. It returns what
// that is of, or nil.
func (c *checker) onlyEmpty(x syntax.Expr, t *typeValue) Type {
	at := bare(x)
	if p, ok := at.(*syntax.PrefixType); ok && p.Op == syntax.Amp {
		at = bare(p.X)
		if list, ok := at.(*syntax.ArrayType); ok && list.Len == nil {
			return nil // V does not take this one
		}
	}
	switch at.(type) {
	case *syntax.ArrayType, *syntax.MapType:
	default:
		return nil
	}
	if src := c.unit.File.Src[:x.Pos()]; !strings.HasSuffix(src, "typeof(") && !strings.HasSuffix(src, "sizeof(") {
		c.rule(x, Warning, "braces", "`"+c.text(x)+"` is the type, and only counts as an empty one: write `"+c.text(x)+"{}`")
	}
	if !known(t.T) {
		return nil
	}
	return t.T
}

// gives is value for what has to give something: a call that returns nothing is reported.
func (c *checker) gives(x syntax.Expr, want Type) Type {
	t := c.value(x, want)
	if t == Void {
		c.noValue(x)
		return nil
	}
	if s, ok := t.(*Tuple); ok {
		c.severalValues(x, s)
		return nil
	}
	return t
}

// notModule reports x, of type t, if it is the name of a module.
func (c *checker) notModule(x syntax.Expr, t Type) {
	m, ok := t.(*moduleRef)
	id, isName := bare(x).(*syntax.Ident)
	if !ok || !isName {
		return
	}
	if foreign(id.Name) {
		if c.ruled() {
			c.errorf(id, "undefined", "`"+id.Name+"` is no value: a name of that language goes after it, as in `"+id.Name+".name`")
		}
		return
	}
	if m.Key == c.pkg.Key { // V takes only the ones that are imported
		c.errorf(id, "undefined", "undefined name `"+id.Name+"`")
	} else {
		c.rule(id, Error, "undefined", "`"+id.Name+"` is a module, not a value")
	}
}

// takesOr reports whether an `or` after x is for x also where it is sent to a channel: it may not be there.
func takesOr(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Index:
		return true
	case *syntax.Unary:
		return x.Op == syntax.Arrow
	}
	return false
}

// foreign reports whether what is after `name.` is of another language.
func foreign(name string) bool {
	return name == "C" || name == "JS" || name == "WASM" || name == "WASI"
}

// notType reports x, of type t, if it is a type. V takes the types that it writes itself as a struct. Lists and maps are
// empty ones, and of an option it makes a number that nothing gave.
func (c *checker) notType(x syntax.Expr, t Type) {
	v, ok := t.(*typeValue)
	if !ok {
		return
	}
	at := bare(x)
	if _, isFn := at.(*syntax.FnType); isFn {
		c.withoutBody(at)
		return
	} else if p, ok := at.(*syntax.PrefixType); ok && p.Op == syntax.Question {
		c.notOption(x, p)
		return
	} else if id, ok := at.(*syntax.Ident); ok && id.Name == "chan" && c.ruled() {
		c.errorf(at, "undefined", "`chan` needs the type of what it carries, and braces: `chan int{}`")
		return
	} else if !Known(v.T, c.tparams...) {
		return
	}
	refs := 0
	for ref := true; ref; {
		if ref = false; at != nil {
			if p, ok := at.(*syntax.PrefixType); ok && p.Op == syntax.Amp {
				at, ref = bare(p.X), true
			} else if u, ok := at.(*syntax.Unary); ok && u.Op == syntax.Amp {
				at, ref = bare(u.X), true
			}
			if ref {
				refs++
			}
		}
	}
	switch y := at.(type) {
	case *syntax.ChanType:
	case *syntax.Ident:
		if b, ok := v.T.(*Basic); ok && y == x && basics[y.Name] != b { // i1 is rather a variable that is not there
			c.errorf(y, "undefined", "undefined name `"+y.Name+"`")
			return
		}
	case *syntax.Selector:
		if id, ok := y.X.(*syntax.Ident); !ok || foreign(id.Name) {
			return
		}
	case *syntax.Index, *syntax.PrefixType:
		if _, wrapped := unwrap(v.T); wrapped {
			return
		}
	case *syntax.ArrayType:
		if refs == 0 || y.Len != nil {
			return // onlyEmpty tells it
		}
	default:
		return
	}
	msg := "`" + c.text(x) + "` is a type, not a value"
	if strings.HasSuffix(c.unit.File.Src[:x.Pos()], "typeof(") {
		if !known(v.T) {
			return // V gives the name of a type parameter
		}
		msg += ": write `typeof[" + c.text(x) + "]()`"
	}
	c.errorf(x, "undefined", msg)
}

// notOption reports x, which is the type of an option where a value goes.
func (c *checker) notOption(x syntax.Expr, p *syntax.PrefixType) {
	if src := c.unit.File.Src[:x.Pos()]; !c.ruled() || strings.HasSuffix(src, "typeof(") || strings.HasSuffix(src, "sizeof(") {
		return
	}
	if p.X == nil {
		c.errorf(x, "undefined", "`?` alone is the type of what may give nothing, not a value")
		return
	}
	of := c.text(p.X)
	if id, ok := p.X.(*syntax.Ident); ok {
		if o, _ := c.local(Plain(id.Name)); o != nil {
			c.errorf(x, "undefined", "`?"+of+"` is read as a type, and `"+of+"` is a variable: leave the `?` out")
			return
		}
	}
	if isA[*syntax.FnType](p.X) {
		c.errorf(x, "undefined", "`?"+of+"` is all read as a type: give that of the function a name, as in `type Done = fn ()`, and write `?Done(none)`")
		return
	}
	c.errorf(x, "undefined", "`?"+of+"` is a type, not a value: `?"+of+"(x)` makes one of `x`, and `?"+of+"(none)` an empty one")
}

func (e *env) under(t Type) Type { return e.w.Under(e.pkg, t) }

// base is what t holds without aliases nor references, which can be of an alias too.
func (e *env) base(t Type) Type {
	for range maxLevels {
		p, ok := e.under(t).(*Pointer)
		if !ok {
			return e.under(t)
		}
		t = deref(p)
	}
	return nil // type P = &P
}

// wants keeps what is expected of the name x, for those who write it.
func (c *checker) wants(x syntax.Expr, want Type) {
	if want == nil || c.info == nil {
		return
	}
	switch x := x.(type) {
	case *syntax.Ident:
		c.info.wants = append(c.info.wants, wanted{x.Span, want})
	case *syntax.Selector:
		c.info.wants = append(c.info.wants, wanted{x.Sel.Span, want})
	}
}

// expr types an expression. want is the type its context expects, which gives a
// meaning to `.name`, `[]`, `none` and lambdas; nil when there is none.
func (c *checker) expr(x syntax.Expr, want Type) Type {
	c.wants(x, want)
	t := c.typeExpr(x, want)
	if c.instance != nil && !c.ownParams(x) {
		t = subst(t, c.instance)
	}
	if want != nil {
		c.shorthand(x, want)
	}
	return c.record(x, t)
}

// shorthand records the type of the `.name` that x begins with, if there is more in x. What
// comes after the dot is taken for the name while there is none: `a == . && !b`.
func (c *checker) shorthand(x syntax.Expr, want Type) {
	for more := false; ; more = true {
		switch y := x.(type) {
		case *syntax.Postfix:
			x = y.X
		case *syntax.Selector:
			x = y.X
		case *syntax.Index:
			x = y.X
		case *syntax.Call:
			x = y.Fn
		case *syntax.EnumVal:
			if n := c.enumOf(want); more && n != nil {
				c.record(y, n)
			}
			return
		default:
			return
		}
	}
}

func (c *checker) typeExpr(x syntax.Expr, want Type) Type {
	switch x := x.(type) {
	case *syntax.BadExpr:
		if x.X != nil {
			c.expr(x.X, want)
		}
	case *syntax.Ident:
		t := c.ident(x)
		if c.casts > 0 && c.info != nil {
			if k, ok := c.findCast(Plain(x.Name)); ok && k.split && !c.takesWhole(x, want) {
				c.untold(x)
			}
		}
		return c.wider(x, t, want)
	case *syntax.Lit:
		return c.literal(x)
	case *syntax.StringLit:
		for _, p := range x.Parts {
			c.typeless(p)
			c.followsHeld(p)
			t := c.value(p, nil)
			if r, ok := t.(*Result); ok {
				c.dropped(p, r)
			} else if t == Void {
				c.noValue(p)
			} else {
				if c.fn != nil && c.fn.self != nil {
					c.again(p)
				}
				c.shown(p, t)
			}
			if c.shares() {
				c.printed(p)
			}
		}
		for _, w := range x.Formats { // V only looks at a name, and goes without the rest
			name := w
			if u, ok := w.(*syntax.Unary); ok && u.Op == syntax.Minus {
				name = u.X
			}
			if _, ok := name.(*syntax.Ident); ok {
				c.value(w, Int)
			} else {
				c.mute++
				c.value(w, Int)
				c.mute--
			}
		}
		if x.Prefix == 'c' {
			return &Pointer{U8}
		}
		return String
	case *syntax.Paren:
		c.enclosed, c.within = x.X, x.X
		return c.exprValued(x.X, want)
	case *syntax.Selector:
		typed := c.typeArgs != nil && c.typeArgs.X == syntax.Expr(x)
		if c.writtenInC(x, want) {
			c.forC = x
		}
		t, m := c.selector(x, false)
		if c.casts > 0 && c.info != nil {
			if k, ok := c.findCast(path(x)); ok && k.split && !c.takesWhole(x, want) {
				c.untold(x)
			}
		}
		if t == nil {
			if t = c.constantOfC(x, want); t != nil {
				return t
			}
		}
		if t == nil && want == nil {
			if c.nameOfC(x) {
				return Int // as V goes on
			}
		} else if of, ok := x.X.(*syntax.Ident); ok && t == nil && of.Name == "C" {
			c.namesC = append(c.namesC, x.Sel.Name)
		}
		if m != nil && m.Method && !typed {
			c.bareMethod(x, m.Obj)
		}
		c.boundMethod(x, m, c.recv)
		c.readsUnion(x, m, c.recv)
		t = c.wider(x, t, want)
		return t
	case *syntax.Call:
		t := c.call(x, want)
		if len(c.bare) > 0 {
			c.passed(x)
		}
		return t
	case *syntax.Index:
		t := c.index(x)
		if c.casts > 0 {
			if p := path(x); p != "" {
				if s, ok := c.castOf(p); ok {
					return s
				}
			}
		}
		return t
	case *syntax.EnumVal:
		return c.enumVal(x, want)
	case *syntax.Binary:
		return c.binary(x, want)
	case *syntax.Unary:
		return c.unary(x, want)
	case *syntax.Postfix:
		return c.postfix(x)
	case *syntax.StructLit:
		return c.structLit(x, want)
	case *syntax.ArrayLit:
		return c.arrayLit(x, want)
	case *syntax.MapLit:
		return c.mapLit(x, want)
	case *syntax.OrExpr:
		return c.orExpr(x, want, true)
	case *syntax.AsExpr:
		return c.asExpr(x)
	case *syntax.If:
		return c.ifExpr(x, want, true)
	case *syntax.Match:
		return c.matchExpr(x, want, true)
	case *syntax.Select:
		for _, b := range x.Branches {
			s := c.open(b)
			if b.Old {
				c.rule(syntax.Span{P: int32(b.Pos()), E: int32(b.Pos()) + 1}, Warning, "deprecated", "the time that a `select` waits needs no `>` any more: write only the time")
			}
			s.thin = true
			if b.Comm != nil {
				c.receiving = true
				c.stmt(b.Comm)
				c.receiving = false
				c.waitsFor(b.Comm)
				c.waitsLonger(b)
			}
			c.blockIn(b.Body, place{loop: c.place.loop, value: c.place.value, unseen: c.place.unseen, direct: true})
			c.close(s)
		}
		return Bool // whether one of them was taken
	case *syntax.FnLit:
		return c.fnLit(x)
	case *syntax.Lambda:
		return c.lambda(x, want)
	case *syntax.Unsafe:
		if x.Comptime {
			c.comptimeBlock(x)
		}
		c.unsafe++
		if s, ok := last(x.Body).(*syntax.ExprStmt); ok {
			c.within = s.X
		}
		t, ends := c.blockValue(x.Body, want)
		c.unsafe--
		if ends {
			return nil
		}
		return t
	case *syntax.Lock:
		unlock := c.locking(x)
		t, ends := c.blockValue(x.Body, want)
		unlock()
		if ends {
			return nil
		}
		return t
	case *syntax.Spawn:
		calls := 0
		if c.info != nil {
			calls = len(c.info.calls)
		}
		c.spawning = x.X
		t := c.value(x.X, nil)
		c.spawned(x, calls)
		return &Thread{t}
	case *syntax.Builtin:
		return c.builtin(x, want)
	case *syntax.ComptimeCall:
		if x.Runs() {
			c.precomputes = true
			told := c.told()
			c.atCompileTime(x.Name)
			if !c.failed(told) && c.callee != syntax.Expr(x) && c.within != syntax.Expr(x) {
				if o := c.lookupQuiet(Plain(x.Name.Name)); o != nil {
					c.rule(x, Error, "comptime", "only a call goes after `$`, as in `$f()`: write `"+x.Name.Name+"`")
				}
			}
			if c.callee == syntax.Expr(x) {
				c.callee = x.Name
			}
			return c.expr(x.Name, want)
		}
		var last Type
		types := make([]Type, 0, 2)
		for i, a := range x.Args {
			if i > 0 && x.Name.Name == "__offsetof" {
				c.offsetField(last, a)
				break
			}
			if x.Name.Name == "comptime" {
				last = c.value(a, nil)
			} else {
				c.mute++
				last = c.expr(a, nil) // it can be a type
				c.mute--
			}
			types = append(types, last)
		}
		c.compiledCall(x, types)
		switch x.Name.Name {
		case "d": // $d('name', value) has the type of the value
			return settle(last)
		case "zero", "new": // $zero(Type)
			var t Type
			if v, ok := last.(*typeValue); ok {
				t = v.T
			} else if len(x.Args) == 1 && isEmpty(x.Args[0]) {
				t = last
			}
			if t != nil {
				c.unfitInside(x, t, "write it with a value for that field")
			}
			if x.Name.Name == "new" && t != nil {
				return &Pointer{t}
			}
			return t
		case "res": // what the function returns, in a defer
			if c.fn != nil {
				return result(c.fn.ret, x.Args)
			}
		case "tmpl", "html", "veb", "vweb": // the template sees everything in scope
			for s := c.scope; s != nil; s = s.Parent {
				for _, o := range s.Vars {
					o.markUsed()
				}
			}
			for _, im := range c.unit.Imports {
				c.usedImport(im)
			}
			switch x.Name.Name {
			case "tmpl":
				return String
			case "html":
				return c.library("x.templating.html", "Html")
			}
		case "env":
			return String
		case "comptime":
			return last
		case "embed_file", "embed_dir", "embed_files":
			for _, im := range c.unit.Imports {
				if im.Path == "v.embed_file" { // what it gives is of that module
					c.usedImport(im)
				}
			}
			if x.Name.Name != "embed_file" {
				return c.library("v.embed_file", "EmbeddedFS")
			}
			return c.library("v.embed_file", "EmbedFileData")
		}
		return nil
	case *syntax.ComptimeSelector:
		c.reflected(x, x == c.callee)
		if id, ok := x.X.(*syntax.Ident); ok && slices.Contains(c.tparams, id.Name) { // T.$method is a function
			c.expr(id, nil)
		} else {
			c.value(x.X, nil)
		}
		if _, bare := x.Name.(*syntax.Ident); !bare {
			c.value(x.Name, nil)
			if v, ok := x.Name.(*syntax.EnumVal); ok && v.Name.Name != "" {
				c.rule(v, Error, "comptime", "the name of a field comes from a `$for`, as in `x.$(field.name)`")
			}
			if field, ok := strings.CutSuffix(path(x.Name), ".name"); ok && c.casts > 0 { // $if field.typ is Foo
				t, _ := c.castOf(field + ".typ")
				return t
			}
		} else if id := x.Name.(*syntax.Ident); c.unrolled == 0 || x != c.callee || c.unit.File.Src[id.Pos()-1] == '(' || c.variable(id) != nil { // V takes any name in `x.$method()`
			c.value(x.Name, nil)
		}
		if f, ok := x.Name.(*syntax.Selector); ok && f.Sel.Name == "name" { // in $if field.typ is string
			t, _ := c.castOf(path(f.X) + ".typ")
			return t
		}
		return nil
	case *syntax.Sql:
		handled := c.asked == x
		t := c.query(x)
		if !handled {
			if len(c.tparams) == 0 {
				c.errorf(x, "unhandled", "the query may fail: handle the error with an `or {}` block, or propagate it with `!`")
			}
			t, _ = unwrap(t)
		}
		return t
	case *syntax.Range:
		if c.ranging != x {
			c.rule(x, Error, "range", "a range is not a value: it goes after `in`, in an index or in a branch of a `match`")
		}
		if c.holdsOthers(want) { // no range is one: what is known of its ends still holds
			want = nil
		}
		var lo, hi Type
		if x.Lo != nil {
			lo = c.bound(x.Lo, want)
		}
		if x.Hi != nil {
			hi = c.bound(x.Hi, want)
			if v, ok := bare(x.Hi).(*syntax.EnumVal); ok && want == nil && hi == nil {
				c.noEnum(v, lo)
			}
		}
		if lo == IntLit && hi != nil {
			lo = hi
		}
		return lo
	case *syntax.MutExpr:
		allowed, called := c.mayMut == x, c.callee == x
		if called { // V does not look at the `mut` of a name that is called
			c.callee = x.X
		}
		t := c.expr(x.X, want)
		if called {
			return t
		}
		if !allowed && c.misplacedMut(x) {
			return t
		}
		if !c.silent() {
			c.mutable(x.X, "cast it as `mut`")
			c.letChange(x.X)
		}
		return t
	case *syntax.Guard:
		c.guard(x)
		return Bool
	case *syntax.PrefixType, *syntax.ArrayType, *syntax.MapType, *syntax.ChanType, *syntax.FnType, *syntax.TupleType,
		*syntax.StructType, *syntax.ComptimeType:
		defer func(old bool) { c.nameOnly = old }(c.nameOnly)
		_, isMap := x.(*syntax.MapType)
		c.nameOnly = isMap || c.made != x // `[]Num(x)` and `map[string]Num{}`, but not `[]Num{}`
		return &typeValue{c.typ(x)}
	}
	return nil
}

// bound types one end of a range, which cannot be an option.
func (c *checker) bound(x syntax.Expr, want Type) Type {
	c.byItself(x)
	t := c.gives(x, want)
	inner, wrapped := unwrap(t)
	if !wrapped {
		c.uncalled(x, t)
		return t
	}
	c.unhandled(x, t)
	return inner
}

// library returns the type called name of a module of V, nil if it is not there.
func (c *checker) library(module, name string) Type {
	if p := c.w.Package(c.w.Resolve(c.unit, module)); p != nil {
		if o := p.Lookup(name); o != nil && o.Kind.IsType() {
			return named(o, nil)
		}
	}
	return nil
}

// result is the type of $res(), or of $res(i) where a function returns several values.
func result(ret Type, args []syntax.Expr) Type {
	if len(args) == 0 {
		if _, ok := ret.(*Result); ok {
			return nil // V does not give it
		}
		return ret
	}
	t, _ := ret.(*Tuple)
	l, _ := args[0].(*syntax.Lit)
	if t == nil || l == nil {
		return nil
	}
	i, err := strconv.Atoi(l.Text)
	if err != nil || i < 0 || i >= len(t.Elems) {
		return nil
	}
	return t.Elems[i]
}

func (c *checker) literal(x *syntax.Lit) Type {
	switch x.Kind {
	case syntax.Number:
		t := x.Text
		if len(t) > 1 && t[0] == '0' && (t[1]|0x20 == 'x' || t[1]|0x20 == 'b' || t[1]|0x20 == 'o') {
			if len(t) >= digits {
				c.tooLong(x)
			}
			return IntLit
		}
		if strings.ContainsAny(t, ".eE") {
			return FloatLit
		}
		if len(t) >= digits {
			c.tooLong(x)
		}
		return IntLit
	case syntax.Rune:
		return Rune
	case syntax.KwTrue, syntax.KwFalse:
		return Bool
	case syntax.KwNone:
		return None
	case syntax.KwNil:
		return Nil
	}
	return nil
}

func (c *checker) ident(x *syntax.Ident) Type {
	name := x.Name
	if name == "" {
		return nil
	}
	if name == "_" {
		c.rule(x, Error, "undefined", "`_` holds nothing: it can only be assigned to")
		return nil
	}
	if name[0] == '@' && len(name) > 1 && (name[1] >= 'A' && name[1] <= 'Z') {
		if !slices.Contains(atNames, name) {
			c.rule(x, Error, "undefined", "there is no `"+name+"`: a name with `@` is one such as `@FN` or `@FILE`")
		}
		return String
	}
	name = Plain(name)
	// A function literal does not have the `it` of the call that it is for.
	if o, captured := c.local(name); o != nil && (captured || !o.Magic || c.pkg.Lookup(name) == nil) {
		t := o.Type
		if c.casts > 0 {
			if k, ok := c.findCast(name); ok {
				t = k.t
			}
		}
		c.useAs(x, o, t)
		if !captured && (!o.Magic || name == "index") {
			sev := Error
			if _, isFn := c.under(t).(*Fn); isFn && x == c.callee { // V does not see that it is wrong
				sev = Warning
			}
			c.report(x, sev, "capture", "`"+name+"` is not visible in this function: capture it with `fn ["+name+"] (...)`")
			return nil
		}
		c.doubt = c.doubt || o.Unsure
		return t
	}
	if t := c.given[name]; t != nil {
		return &typeValue{t}
	}
	if slices.Contains(c.tparams, name) {
		if c.info != nil {
			c.useParam(x)
		}
		return &typeValue{&TypeParam{name}}
	}
	if o := c.nearby(name); o != nil {
		c.useAs(x, o, nil)
		return &typeValue{named(o, nil)}
	}
	// Other things can also have the name `byte`, the old one of `u8`, and a constant can be a `usize`.
	own := false
	if name == "byte" {
		o := c.lookupQuiet(name)
		own = o != nil && o.Kind.isValue() || x == c.callee && c.pkg.Function(name) != nil
	} else if name == "usize" && x != c.callee {
		o := c.pkg.Lookup(name)
		own = o != nil && o.Kind == ConstObj
	}
	b := basicType(name)
	if b != nil && basics[name] == nil { // such as u1
		o := c.lookupQuiet(name)
		own = o != nil && (o.Kind != ConstObj || x != c.callee || isFn(c.w.typeOf(o, c.busy))) // V still converts with u1(x)
	}
	if b != nil && !own { // builtin also declares a struct `string`
		if x == c.callee { // V says nothing of `usize.max`
			c.oldInteger(x, b)
		}
		c.ofWidth(x, b)
		return &typeValue{b}
	}
	o := c.lookup(name)
	if script := strings.HasSuffix(c.unit.Path, ".vsh"); o != nil && (c.pkg != o.Pkg && (o.Pkg == c.w.Builtin || script && x != c.callee) ||
		c.pkg == o.Pkg && o.Unit != c.unit && strings.HasPrefix(c.unit.File.Src[x.End():], ".")) {
		// an import comes before what builtin has, or os in a script, and before the names of other files if a dot follows
		if m, im := c.module(name); im != nil {
			c.useModule(x, m, im)
			return m
		}
	}
	if o != nil {
		o = c.called(x, o)
		c.useAs(x, o, nil)
		if givesType(o) {
			c.onlyForTypes(x)
		}
		t := c.w.typeOf(o, c.busy)
		if o.Kind.IsType() {
			return &typeValue{t}
		}
		if c.casts > 0 {
			if s, ok := c.castOf(name); ok {
				return s
			}
		}
		if x != c.callee {
			c.hasNoBody(x, o)
		}
		if f, ok := t.(*Fn); ok && len(o.TypeParams()) > 0 {
			if x != c.callee {
				c.bareFn(x, o)
			}
			return f // type arguments are inferred by the call
		}
		return t
	}
	if m, im := c.module(name); m != nil {
		c.useModule(x, m, im)
		return m
	}
	switch name {
	case "chan":
		return &typeValue{&Chan{}}
	case "thread":
		return &typeValue{&Thread{Void}}
	case "any":
		if x == c.callee || x == c.typed {
			c.noAny(x)
		}
		return nil
	case "implicit", "__addr":
		return nil
	case "bitsof": // with such a name the parser makes a number of it
		c.rule(x, Error, "undefined", "`bitsof` is only for the name of an integer that tells how many bits it has: `bitsof(u24)`")
		return nil
	}
	if looksGeneric(name) && (len(c.tparams) > 0 || c.typed == x) {
		c.letter(x)
		return &typeValue{&TypeParam{name}}
	}
	if o := c.global(name); o != nil {
		c.useAs(x, o, nil)
		return c.w.typeOf(o, c.busy)
	}
	if o := c.other(c.pkg, name, names); o != nil {
		c.useAs(x, o, nil)
		t := c.w.typeOf(o, c.busy)
		if o.Kind.IsType() {
			return &typeValue{t}
		}
		return t
	}
	if x == c.callee && c.fn != nil && c.fn.recv != nil { // V lets a generic method leave out the receiver
		if m, f := c.find(c.fn.recv, name, true); f == present && m.Method {
			c.useMember(x, &m)
			return m.Type
		}
	}
	if x == c.callee && c.mute == 0 && !c.doubt && renamedInC(name) && !c.imported(name) && !c.w.elsewhere(c.pkg, name) {
		if o := c.lookupC("C", name); o != nil && o.Kind == FnObj {
			c.useAs(x, o, nil)
			c.errorf(x, "undefined", "`"+name+"` is a function of C: write `C."+name+"`")
			return nil
		}
	}
	if c.mute > 0 || c.doubt || c.info == nil && c.assigned != x || (c.only == 0 || c.assigned == x) && (c.imported(name) || c.w.elsewhere(c.pkg, name) || c.w.elsewhere(c.w.Builtin, name)) {
		return nil
	}
	if c.assigned == x {
		c.errorf(x, "undefined", "undefined name `"+name+"`: use `:=` to declare it")
		o := c.bind(x, VarObj, nil, true)
		o.used, o.loose = true, true // one report is enough
		return nil
	}
	if o := c.lookupC("C", name); o != nil && o.Kind == FnObj { // V does not need the `C.`
		c.useAs(x, o, nil)
		return c.w.typeOf(o, c.busy)
	}
	if slices.ContainsFunc(c.defining, func(v *syntax.Binding) bool { return Plain(v.Name.Name) == name }) || x == c.refusal {
		return nil // V takes `a, b := 0, a`
	}
	// V finds the type `Duration` of an imported `time`, but not to make one with `{`.
	if c.importsType(name) && c.made != x {
		return nil
	}
	if name == "err" {
		c.errorf(x, "undefined", "undefined name `err`: an option says nothing about why it is empty, only a result `!T` does")
		return nil
	}
	c.errorf(x, "undefined", "undefined name `"+name+"`")
	return nil
}

// global finds a `__global` of an imported module, which needs no qualifier.
func (c *checker) global(name string) *Object {
	for _, im := range c.unit.Imports {
		if p := c.at(c.w.Resolve(c.unit, im.Path)); p != nil {
			if o := p.Lookup(name); o != nil && o.Kind == GlobalObj {
				c.usedImport(im)
				return o
			}
		}
	}
	return nil
}

// enumOf returns the enum that t is, or an option or a result of it. It may be nil.
func (c *checker) enumOf(t Type) *Named {
	if inner, wrapped := unwrap(t); wrapped {
		t = inner
	}
	if n, ok := c.base(t).(*Named); ok {
		if o := c.w.decl(c.pkg, n); o != nil && o.Kind == EnumObj {
			return n
		}
	}
	return nil
}

// valueOfEnum says whether an enum, that is the type of a value, has another
// value with a name: `f.b` with an `f` that is `En.a` asks for nothing.
func (c *checker) valueOfEnum(t Type, name string) bool {
	n := c.enumOf(deref(t))
	return n != nil && slices.ContainsFunc(c.w.info(c.w.decl(c.pkg, n)).fields, func(f *Object) bool { return f.Name == name })
}

func (c *checker) enumVal(x *syntax.EnumVal, want Type) Type {
	n := c.enumOf(want)
	if n == nil {
		c.noEnum(x, want)
		return nil
	}
	if x.Name.Name == "" {
		return n
	}
	m, f := c.static(n, x.Name.Name, false)
	if f == present && m.Obj != nil {
		c.useAs(x.Name, m.Obj, n)
		if m.Obj.Kind == ConstObj {
			c.errorf(x, "enum-value", "`"+x.Name.Name+"` is a constant of `"+c.fmt(n)+"`, and not one of its values: write `"+c.fmt(n)+"."+x.Name.Name+"`")
		}
	} else if f == absent && !c.memberElsewhere(n, Plain(x.Name.Name)) {
		c.noMember(x, x.Name, "enum-value", "enum `"+c.fmt(n)+"` has no value `"+x.Name.Name+"`")
	}
	return n
}

// selector types x.name. The member is returned as well, for calls.
func (c *checker) selector(x *syntax.Selector, call bool) (Type, *Member) {
	var xt Type
	asked := c.within == syntax.Expr(x) && x.Sel.Name != "variant_types" || c.typing == syntax.Expr(x) || c.typed == syntax.Expr(x) || call // for the type that it is
	c.within = x.X
	indexed := c.typeArgs != nil && c.typeArgs.X == x
	c.typeArgs = nil
	c.recv = nil
	c.followsHeld(x.X)
	if b, ok := x.X.(*syntax.Builtin); ok && b.Kind == syntax.KwTypeOf {
		c.expr(b, nil)
		c.useMember(x.Sel, &Member{Method: call})
		var of Type
		if len(b.Args) == 1 {
			of = c.typeNamed(b.Args[0])
		}
		if x.Sel.Name == "unaliased_typ" && !asked {
			if id := c.typeParamOf(b); id != "" {
				c.errorf(x.Sel, "no-member", "`"+c.text(x)+"` gives no value here: ask for it, as in `$if "+id+".unaliased_typ is $int`")
			} else if len(c.tparams) > 0 && has(of, isParam) {
				c.errorf(x.Sel, "no-member", "`"+c.text(x)+"` gives no value here: ask for it, as in `$if "+c.tparams[0]+".unaliased_typ is $int`")
			}
		}
		switch x.Sel.Name {
		case "name":
			return String, nil
		case "idx", "typ", "unaliased_typ", "indirections":
			return Int, nil
		}
		if of != nil {
			if t, ok := c.accessed(of, x.Sel.Name); ok {
				return &typeValue{t}, nil
			}
			c.lacksPart(x, of)
		}
		switch x.Sel.Name {
		case "", "payload_type", "pointee_type", "element_type", "key_type", "value_type", "variant_types":
		default: // it is a text for the rest
			if m, f := c.find(String, Plain(x.Sel.Name), call); f == present && m.Method && !call && c.ruled() {
				c.errorf(x.Sel, "no-member", "`"+x.Sel.Name+"` is a method of the text that `typeof` gives: call it, or ask the type itself")
			} else if f == absent {
				c.rule(x.Sel, Error, "no-member", "what `typeof` gives has no `"+x.Sel.Name+"`: it has `name`, `idx`, `typ`, `unaliased_typ` and `indirections`")
			}
		}
		return nil, nil
	}
	c.typeless(x.X)
	name := Plain(x.Sel.Name)
	if name == "name" && (c.partOf(x.X) || len(c.tparams) > 0 && !asked && partOfAsked(x.X)) {
		c.errorf(x.Sel, "no-member", "`"+c.text(x.X)+"` has no `name` that V gives")
		return String, nil
	}
	if id, ok := x.X.(*syntax.Ident); ok && id.Name == c.pkg.Name && c.hidesModule(id.Name, name) {
		m := &moduleRef{Key: c.pkg.Key}
		c.useModule(id, m, nil)
		return c.moduleMember(x, m, name, indexed), nil
	}
	judged := c.judged
	if !call {
		c.judged = bare(x.X)
	}
	xt = c.expr(x.X, nil)
	c.judged = judged
	c.recv = xt
	if name == "" {
		return nil, nil
	}
	if of, ok := x.X.(*syntax.Selector); ok && name == "unaliased_typ" && (of.Sel.Name == "typ" || of.Sel.Name == "return_type") {
		if id, ok := of.X.(*syntax.Ident); ok && c.dataOf(id) != "" { // of what a `$for` goes through
			c.useMember(x.Sel, &Member{})
			if !asked {
				c.errorf(x.Sel, "no-member", "`"+c.text(x)+"` gives no value here: ask for it, as in `$if "+c.text(x)+" is $int`")
			}
			return Int, nil
		}
	}
	if id, ok := x.X.(*syntax.Ident); ok {
		if _, isModule := xt.(*moduleRef); !isModule {
			for _, im := range c.unit.Imports {
				if im.Name == id.Name { // a variable named like the module: V does not tell them apart here
					c.usedImport(im)
				}
			}
		}
	}
	if xt == Void {
		c.noValue(x.X)
		return nil, nil
	}
	if s, ok := xt.(*Tuple); ok && !call {
		c.severalValues(x.X, s)
		return nil, nil
	}
	switch t := xt.(type) {
	case nil:
		return c.uncast(x, name, call)
	case *moduleRef:
		return c.moduleMember(x, t, name, indexed), nil
	case *typeValue:
		if id, ok := x.X.(*syntax.Ident); ok && c.given[id.Name] != nil && !call { // T.name, which is no value of an enum
			switch name {
			case "name":
				return String, nil
			case "idx", "typ", "unaliased_typ", "indirections":
				return Int, nil
			case "key_type", "value_type", "element_type", "pointee_type", "payload_type", "variant_types":
				if !asked {
					c.lacksPart(x, t.T)
				}
				return nil, nil
			}
		}
		if ofTypeOf(x) {
			c.useMember(x.Sel, &Member{})
			if inner, ok := c.accessed(t.T, name); ok {
				return &typeValue{inner}, nil
			}
			return nil, nil
		}
		m, f := c.static(t.T, x.Sel.Name, call)
		if c.ofParam(x, t.T, &m, f, call) {
			return nil, nil
		}
		if f == present {
			c.useMember(x.Sel, &m)
			if m.Obj != nil && m.Obj.Kind == VariantObj {
				if c.typed != x && c.plain() {
					c.withoutArgs(x.X, t.T)
				}
				c.payload(x, &m, call)
			}
			if _, near := x.X.(*syntax.Ident); near && call && m.ofValue() && (c.plain() || c.given != nil) { // V takes it with a module
				c.errorf(x.Sel, "no-member", "`"+m.Name+"` is a method of the values of `"+c.fmt(t.T)+"`: call it on one of them")
			}
			if of, ok := x.X.(*syntax.Index); ok && m.Obj != nil && m.Obj.Kind != VariantObj && m.Obj.Kind != ConstObj && (c.plain() || c.given != nil) {
				if m.ofValue() {
					c.errorf(x.Sel, "no-member", "`"+m.Name+"` is a method of the values of `"+c.fmt(t.T)+"`: call it on one of them")
				} else {
					c.errorf(of, "no-member", "V takes no type arguments before the name of a function of a type: write `"+c.text(of.X)+"."+m.Name+"`")
				}
			}
			if !call && m.Method && m.Obj == nil && c.enumOf(t.T) != nil && c.plain() { // V looks for a value with that name
				c.errorf(x.Sel, "enum-value", "`"+m.Name+"` can only be called, as in `"+c.text(x)+"(...)`")
			}
			if b, ok := t.T.(*Basic); ok && !call && b != String && m.Method && c.plain() {
				c.errorf(x.Sel, "no-member", "a method of `"+c.fmt(b)+"` can only be called: write a function that does it")
			}
			if m.Obj != nil && m.Obj.Kind == ConstObj {
				if id, ok := x.X.(*syntax.Ident); !ok || c.given[id.Name] == nil { // the one of a type parameter can be private
					c.checkPub(x.Sel, m.Obj)
				}
				c.outdated(x.Sel, m.Obj)
			} else if mod, ok := x.X.(*syntax.Selector); ok {
				if n, ok := t.T.(*Named); ok {
					if o := c.w.decl(c.pkg, n); m.Obj != nil && m.Obj.Kind == FnObj {
						c.checkPub(x.Sel, m.Obj) // whatever the type
					} else if o != nil {
						c.checkPub(mod.Sel, o)
					}
				}
			}
			return m.Type, &m
		}
		if f != present && c.ofValues(x, t.T, name) {
			return nil, nil
		}
		if id, ok := x.X.(*syntax.Ident); ok && !call && f != present && c.given[id.Name] != nil && comptimeKinds[name] == "" && !slices.Contains(typeParts, name) {
			c.noMember(x, x.Sel, "no-member", "`"+c.fmt(t.T)+"` has no constant `"+name+"`")
			return nil, nil
		}
		if n, ok := t.T.(*Named); ok && f == absent && !c.memberElsewhere(n, name) && !c.constantElsewhere(n, name) {
			o := c.w.decl(c.pkg, n)
			switch {
			case o.Kind == EnumObj:
				c.noMember(x, x.Sel, "enum-value", "enum `"+c.fmt(t.T)+"` has no value `"+name+"`")
			case len(c.w.info(o).names) > 0:
				c.noMember(x, x.Sel, "no-member", "`"+c.fmt(t.T)+"` has no variant `"+name+"`")
			case o.Kind == AliasObj && c.namesVariants(c.under(t.T)):
				of := c.fmt(c.under(t.T))
				c.noMember(x, x.Sel, "no-member", "`"+c.fmt(t.T)+"` is another name for `"+of+"`, and the variants go with the first one: write `"+of+"."+name+"`")
			case call:
				c.noMember(x, x.Sel, "no-member", "`"+c.fmt(t.T)+"` has no static function `"+name+"`")
			case capitalized(name) && c.ruled() && !o.Unsure:
				c.unnamed(x, t.T, o, name)
			case o.Lang == "" && !o.Unsure && c.plain():
				c.noMember(x, x.Sel, "no-member", "the type `"+c.fmt(t.T)+"` has no `"+name+"`")
			}
		} else if b, basic := t.T.(*Basic); basic && f != present && (c.plain() || c.given != nil && call) {
			c.noMember(x, x.Sel, "no-member", "the type `"+c.fmt(b)+"` has no `"+name+"`")
		}
		if _, generic := t.T.(*TypeParam); generic && !call {
			if comptimeKinds[name] == "" && !slices.Contains(typeParts, name) { // it is a constant of the type that it stands for
				return nil, nil
			}
			c.useMember(x.Sel, &Member{})
			if name == "name" {
				return String, nil
			}
			if name == "unaliased_typ" && !asked {
				c.errorf(x, "no-member", "`"+c.text(x)+"` gives no value: ask for it, as in `$if "+c.text(x)+" is $int`")
			} else if (name == "return_type" || name == "attrs") && !asked {
				c.noMember(x, x.Sel, "no-member", "a type has no `"+name+"`: it has `name`, `idx`, `typ` and `indirections`")
			} else if comptimeKinds[name] != "" {
				c.errorf(x, "comptime", "only a `$for` goes through `"+c.text(x)+"`, as in `$for a in "+c.text(x)+" { ... }`")
			}
		}
		return nil, nil
	}
	if inner, wrapped := unwrap(c.option(xt)); wrapped {
		c.mustUnwrap(x.X, xt)
		// Keep resolving, so completion and definition work before the `or`.
		c.mute++
		defer func() { c.mute-- }()
		xt = inner
	} else if inner := c.optionBehind(xt); inner != nil && !call {
		at := "*" + c.text(x.X)
		c.rule(x.X, Error, "unhandled", "`"+at+"` is an option: unwrap it first, as in `("+at+")?."+name+"`")
		c.mute++
		defer func() { c.mute-- }()
		xt = inner
	}
	if c.casts > 0 && !behindStar(x) {
		if p := path(x); p != "" {
			if k, ok := c.findCast(p); ok {
				t := k.t
				if m, f := c.written(xt, x.Sel.Name, call); f == present && m.Obj != nil {
					c.useAs(x.Sel, m.Obj, t)
				}
				return t, nil
			}
		}
	}
	m, f := c.written(xt, x.Sel.Name, call)
	if list, ok := x.X.(*syntax.ArrayLit); ok && name == "to_fixed_size" {
		m.Type = &Fn{Ret: &Fixed{Elem: settle(elemOf(xt)), Len: int64(len(list.Elems))}}
	}
	if p, ok := deref(xt).(*TypeParam); ok {
		if l := c.limits[p.Name]; l != nil && len(l.types) > 1 {
			if is, _ := c.castOf(p.Name); is == nil {
				t, _ := c.ofAll(x, l.types, name, call, Member{}, unsure)
				return t, nil
			}
		}
		m, f = c.memberOfParam(p, name, call)
	}
	if indexed && (f != present || !m.Method) { // x.name[T]() is a method, whatever the field
		if g, found := c.find(xt, name, true); found == present && g.Method && g.Obj != nil && len(g.Obj.TypeParams()) > 0 {
			m, f = g, present
		}
	}
	if call && f == present && m.Obj != nil && m.Obj.Kind == FieldObj {
		if _, fn := c.base(m.Type).(*Fn); !fn && known(m.Type) {
			if whole, f := c.beforeCasts(x.X, name, true); f == present { // not the field of the variant
				m = whole
			}
		}
	}
	if !call && (f == unsure || m.part) {
		c.notInAll(x, xt, name)
	}
	if !call && f == present && m.Method && !indexed {
		c.methodOfSum(x, xt, name)
		c.methodOfList(x, xt, &m)
		c.hasNoBody(x.Sel, m.Obj)
	}
	switch f {
	case present:
		c.useMember(x.Sel, &m)
		if indexed {
			c.recvArgs = m.args
		}
		if m.Obj != nil {
			if c.info != nil {
				c.info.uses[len(c.info.uses)-1].Part = m.part
			}
			if m.Obj.Kind == FieldObj {
				if c.pointersOf(xt) > 2 && c.plainlyOrUnsafe() {
					c.mistake(x.Sel, "no-member", "V looks for a field through two references, and `"+c.text(x.X)+"` is a `"+c.fmt(xt)+"`: write `(*"+c.text(x.X)+")."+name+"`")
				}
				if !call { // V lets anybody call a function that is private in a field
					c.checkField(x.Sel, xt, m.Obj)
					c.oldField(x.Sel, xt, m.Obj)
				}
			} else if m.Obj.Owner == nil && m.Obj.Kind == MethodObj && !c.w.promotes(c.pkg, xt) {
				c.checkPub(x.Sel, m.Obj)
			}
		}
		if fn, ok := m.Type.(*Fn); ok && fn == nil {
			return nil, &m
		}
		return m.Type, &m
	case absent:
		if m, f := c.beforeCasts(x.X, name, call); f == present {
			c.useMember(x.Sel, &m)
			if call {
				c.ofInterface(x, xt, &m)
			} else {
				c.ofOther(x, xt, &m, name)
			}
			return m.Type, &m
		} else if f == unsure {
			return nil, nil
		}
		if id, ok := x.X.(*syntax.Ident); ok { // a variable named like the module
			if ref, _ := c.module(Plain(id.Name)); ref != nil {
				if p := c.at(ref.Key); p == nil && ref.Lang == "" {
					return nil, nil
				} else if p != nil && p.Lookup(name) != nil {
					return c.moduleMember(x, ref, name, indexed), nil
				}
			}
		}
		if m, ok := c.otherMember(xt, name); ok {
			c.useMember(x.Sel, &m)
			return m.Type, &m
		}
		if t, ok := c.eachHas(x.X, name, call); ok {
			return t, nil
		}
		if !c.silent() && c.valueOfEnum(xt, name) {
			c.errorf(x.Sel, "no-member", "`"+name+"` is another value of `"+c.fmt(deref(xt))+"`, and not something that one has")
		} else if m, f := c.static(deref(xt), x.Sel.Name, false); f == present && !c.silent() && m.Obj != nil && m.Obj.Kind == ConstObj {
			n, _ := deref(xt).(*Named)
			c.noMember(x, x.Sel, "no-member", "`"+name+"` is a constant of the type, which a value does not have: write `"+n.Name+"."+name+"`")
		} else if (known(deref(xt)) || c.alwaysHas(deref(xt))) && !c.memberElsewhere(xt, name) && (call || !c.lowered(xt, name)) {
			c.noMember(x, x.Sel, "no-member", "`"+c.fmt(deref(settle(xt)))+"` has no field or method `"+name+"`")
		}
	case unsure:
		if a, b := c.ambiguous(xt, name, call); a != nil {
			c.errorf(x.Sel, "ambiguous", "`"+name+"` is ambiguous: `"+c.fmt(deref(xt))+"` embeds `"+c.fmt(deref(a))+"` and `"+c.fmt(deref(b))+"`, which both have it")
		}
	}
	return nil, nil
}

// noMember reports that the name after the dot of x is not there. One that begins the next line,
// and is not to the right of the one where x begins, is rather that of another statement, and
// what goes after the dot is not written yet.
func (c *checker) noMember(x syntax.Expr, name *syntax.Ident, code, msg string) {
	from := x.Pos()
	if x, ok := x.(*syntax.Selector); ok {
		from = x.X.End()
	}
	src := c.unit.File.Src
	line := func(off int) (start, indent int) {
		start = strings.LastIndexByte(src[:off], '\n') + 1
		return start, len(src[start:]) - len(strings.TrimLeft(src[start:], " \t"))
	}
	_, outer := line(x.Pos())
	start, indent := line(name.Pos())
	if dot := from + strings.IndexByte(src[from:], '.'); dot < start && start+indent == name.Pos() && indent <= outer {
		c.errorf(syntax.Span{P: int32(dot), E: int32(dot) + 1}, "syntax", "expected a name after `.`")
		return
	}
	c.errorf(name, code, msg)
}

// uncast finds the member of x.X where a smart cast leaves it without a type: a branch for
// several types has it in each of them, and otherwise it is that of the type before.
func (c *checker) uncast(x *syntax.Selector, name string, call bool) (Type, *Member) {
	list := c.choices(x.X)
	whole, has := Member{}, unsure
	if p := path(x.X); c.casts > 0 && p != "" {
		if _, ok := c.findCast(p); ok || list != nil {
			whole, has = c.beforeCasts(x.X, name, call)
		}
	}
	if has == present && whole.part && !whole.Method { // only one of them has it
		c.lacking(x, list, name, call)
	} else if call && (name == "type_name" || name == "type_idx") && len(list) > 0 && !c.isSum(list[0]) && !c.isInterface(list[0]) && c.isSum(c.whole(x.X)) {
		c.rule(x.Sel, Error, "no-member", "V only gives `"+name+"` of `"+c.text(x.X)+"` where nothing is known of its type: keep it in a variable before")
	}
	if t, f := c.ofAll(x, list, name, call, whole, has); f == present {
		return t, nil
	}
	if has != present {
		whole, has = c.pointed(x.X, name, call)
	}
	if has != present {
		c.lacking(x, list, name, call)
		return nil, nil
	}
	c.useMember(x.Sel, &whole)
	return whole.Type, &whole
}

// lacking reports the member name of x if one of the types of list, which x.X can be, has none.
func (c *checker) lacking(x *syntax.Selector, list []Type, name string, call bool) {
	for _, of := range list {
		if _, f := c.find(of, name, call); f == absent && !c.memberElsewhere(of, name) {
			c.noMember(x, x.Sel, "no-member", "`"+c.fmt(deref(of))+"`, which this can be too, has no field or method `"+name+"`")
			return
		}
	}
}

// ofAll finds the member that x.X has whichever of the types of list it is, and records it for
// the name after the dot. Those that lack it have whole, if has is present. It returns the type
// of the member if it is the same in all of them.
func (c *checker) ofAll(x *syntax.Selector, list []Type, name string, call bool, whole Member, has found) (t Type, f found) {
	var all []*Object
	var m Member
	lists := false // the arguments mean one thing for a list and another for the rest
	for i, of := range list {
		if m, f = c.find(of, name, call); f != present || call && !m.Method && !callable(m.Type) {
			m, f = whole, has
		}
		if f != present {
			return nil, f
		}
		lists = lists || call && ofElements(name) && elemOf(c.base(of)) != nil
		if i == 0 {
			t = m.Type
		} else if t != nil && (m.Type == nil || !identical(t, m.Type)) {
			t = nil
		}
		c.tieVariants(&m)
		if m.Obj != nil && !slices.Contains(all, m.Obj) { // or else of the compiler
			all = append(all, m.Obj)
		}
	}
	switch {
	case f != present:
		return nil, f
	case len(all) < 2:
		if m.Type = t; len(all) == 1 {
			m.Obj = all[0]
		}
		c.useMember(x.Sel, &m)
	default:
		if c.info != nil {
			c.info.shared = append(c.info.shared, shared{x.Sel.Span, all})
		}
		if all[0].Kind == MethodObj {
			c.role(x.Sel, Method, t)
		} else {
			c.role(x.Sel, Field, t)
		}
		if t, ok := c.castOf(path(x)); ok {
			return t, f
		}
	}
	if lists {
		t = nil
	}
	return t, f
}

// choices are the types that x can have in a branch for several of them, nil if x does not
// depend on that.
func (c *checker) choices(x syntax.Expr) (list []Type) {
	if c.casts == 0 {
		return nil
	}
	if p := path(x); p != "" {
		if k, ok := c.findCast(p); ok {
			if k.each {
				return []Type{k.t}
			}
			return k.any
		}
	}
	switch x := x.(type) {
	case *syntax.Index:
		if !cuts(x) {
			return c.elemChoices(x.X)
		}
	case *syntax.Selector:
		for _, of := range c.choices(x.X) {
			m, _ := c.find(of, Plain(x.Sel.Name), false)
			if m.Type == nil {
				return nil
			}
			list = append(list, m.Type)
		}
	}
	return list
}

// cuts reports whether x gives a part of a list, a[1..3]. While it is written there may be nothing
// between the brackets.
func cuts(x *syntax.Index) bool {
	if len(x.Args) != 1 {
		return false
	}
	_, ok := x.Args[0].(*syntax.Range)
	return ok
}

// elemChoices are the types that the elements of x can have, as in choices.
func (c *checker) elemChoices(x syntax.Expr) (list []Type) {
	for _, of := range c.choices(x) {
		if of = elemOf(deref(c.under(of))); of == nil {
			return nil
		}
		list = append(list, of)
	}
	return list
}

// pointed finds the member of p[i] where p points to a named fixed array. V indexes the
// pointer or the array, depending on how p was made, and the name tells which.
func (c *checker) pointed(x syntax.Expr, name string, call bool) (Member, found) {
	i, ok := x.(*syntax.Index)
	if !ok || c.info == nil {
		return Member{}, unsure
	}
	p, ok := c.info.typeOf(i.X).(*Pointer)
	if !ok {
		return Member{}, unsure
	}
	array, ok := c.under(p.Elem).(*Fixed)
	if !ok {
		return Member{}, unsure
	}
	if _, f := c.find(array, name, call); f != absent {
		return Member{}, unsure
	}
	return c.find(array.Elem, name, call)
}

// memberOfParam finds the member that a value of the type p has inside of `$if T is Foo`, or
// because of `[T Foo]`. What T can have besides is not known.
func (c *checker) memberOfParam(p *TypeParam, name string, call bool) (Member, found) {
	var is Type
	if c.casts > 0 {
		is, _ = c.castOf(p.Name)
	}
	if l := c.limits[p.Name]; is == nil && l != nil {
		if is = l.by; len(l.types) == 1 {
			is = l.types[0]
		}
	}
	if is == nil {
		return Member{}, unsure
	}
	m, f := c.find(is, name, call)
	if f != present {
		return Member{}, unsure
	}
	m.Mut = false // T can be a reference
	return m, f
}

// beforeCasts looks for a member that x has without the smart casts in force, which
// keep the methods of the sum type.
func (c *checker) beforeCasts(x syntax.Expr, name string, call bool) (Member, found) {
	if c.casts == 0 || path(x) == "" {
		return Member{}, absent
	}
	t := c.whole(x)
	if isOption(c.option(t)) { // nothing of it is at hand before it is unwrapped
		return Member{}, absent
	}
	m, f := c.find(t, name, call)
	if f == present && m.Method {
		c.retype(x, t)
	}
	return m, f
}

// whole returns the type that x has without the smart casts in force.
func (c *checker) whole(x syntax.Expr) Type {
	casts := c.casts
	c.casts = 0
	t := c.typeQuietly(x)
	c.casts = casts
	return t
}

// wasOption reports whether x is an option that is known to have a value here.
func (c *checker) wasOption(x syntax.Expr) bool {
	return c.isCast(x) && isOption(c.whole(x))
}

// wider returns the type of x, which has type t, where one of type want is expected: a
// smart cast does not count if x is declared as one of those.
func (c *checker) wider(x syntax.Expr, t, want Type) Type {
	if isOption(want) {
		c.unopened(x)
		return t
	}
	if c.casts == 0 || t == nil || identical(t, want) || !c.holdsOthers(want) || !c.isCast(x) {
		return t
	}
	if whole := c.whole(x); identical(deref(whole), deref(want)) {
		c.retype(x, whole)
		return whole
	}
	return t
}

// unopened tells that x, which may have been tested against none, is the option that it was
// declared as: that is what `x?` and `x or {}` are for. It returns whether it was tested.
func (c *checker) unopened(x syntax.Expr) bool {
	p := path(x)
	if c.info == nil || c.casts == 0 || p == "" {
		return false
	}
	k, ok := c.findCast(p)
	if ok = ok && k.opened; ok {
		c.retype(x, c.whole(x))
	}
	return ok
}

// asExpr is `x as T`, which takes a T out of a sum type or an interface.
func (c *checker) asExpr(x *syntax.AsExpr) Type {
	if sel, ok := x.Type.(*syntax.Selector); ok && isA[*syntax.Ident](sel.X) && isCapital(sel.X.(*syntax.Ident).Name[0]) && !foreign(sel.X.(*syntax.Ident).Name) {
		c.gives(x.X, nil)
		c.typ(sel.X)
		c.errorf(x, "syntax", "`."+sel.Sel.Name+"` is taken for a part of the type: write `("+c.text(x.X)+" as "+c.text(sel.X)+")."+sel.Sel.Name+"`")
		return nil
	}
	t := c.gives(x.X, nil)
	c.unlessSum(x.X, t)
	to := c.typ(x.Type)
	_, missing := x.Type.(*syntax.BadExpr)
	if onlyShort(x.X) && c.plain() {
		c.rule(x, Error, "variant", "`as` takes a value out of a sum type or an interface, and `"+c.text(x.X)+"` is neither")
		return to
	}
	if to == nil && !missing || len(c.tparams) > 0 || c.unlimited { // V does not look at this in the instances of a function
		if n, ok := c.base(t).(*Named); ok && to != nil {
			c.checkVariant(x.Type, n, to)
		}
		return to
	}
	if o, ok := t.(*Option); ok {
		if !missing && identical(t, to) {
			return to
		}
		if _, isName := x.X.(*syntax.Ident); isName {
			c.errorf(x.X, "variant", "`"+c.text(x.X)+"` is an option: it has to be opened before `as`")
			return to
		}
		t = o.Elem
	}
	held := t
	if !c.holdsOthers(t) && c.isCast(x.X) {
		held = c.whole(x.X)
	}
	n, _ := c.base(held).(*Named)
	switch {
	case !c.holdsOthers(held):
		if t = settle(t); known(t) && (missing || !identical(c.under(t), c.under(to))) {
			c.errorf(x, "variant", "`as` takes a value out of a sum type or an interface, and `"+c.fmt(t)+"` is neither")
		}
	case c.w.decl(c.pkg, n).Kind != SumObj:
		c.cannotBe(x.Type, n, to, true)
		if c.isCopy(x.X) {
			c.untold(x.X)
		}
	case missing: // V says nothing of this for an interface
		c.errorf(x, "variant", "expected a variant of `"+c.fmt(n)+"` after `as`")
	case known(to) && !identical(c.under(to), n) && !c.isVariant(n, to, map[*Object]bool{}):
		c.errorf(x.Type, "variant", "`"+c.fmt(to)+"` is not a variant of `"+c.fmt(n)+"`")
	default:
		c.cannotBe(x.Type, n, to, true)
		c.farVariant(x.Type, held, to)
		c.takesOne(x.X)
	}
	return to
}

// unlessSum forgets the smart cast of x, which has type t, if nothing else can be asked
// about its type.
func (c *checker) unlessSum(x syntax.Expr, t Type) {
	if c.info != nil && c.casts > 0 && t != nil && !c.holdsOthers(t) && c.isCast(x) {
		c.retype(x, c.whole(x))
	}
}

// holdsOthers reports whether t is a sum type or an interface.
func (c *checker) holdsOthers(t Type) bool {
	n, ok := c.base(t).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	return o != nil && (o.Kind == SumObj || o.Kind == InterfaceObj)
}

// followsAlone reports whether id, whose type is known to be one of those that it can have, is a reference that V follows by itself.
func (c *checker) followsAlone(id *syntax.Ident) bool {
	t := c.whole(id)
	if p, ok := c.under(t).(*Pointer); ok {
		return c.isSum(p.Elem)
	}
	return c.isReference(id) && c.isSum(t)
}

// isCast reports whether a smart cast is in force for x.
func (c *checker) isCast(x syntax.Expr) bool {
	p := path(x)
	if p == "" {
		return false
	}
	_, ok := c.castOf(p)
	return ok
}

// alwaysHas reports whether t is a struct whose members are the same whatever its type parameters are, in what V checks without
// knowing them: a method of `Box[[]T]`.
func (c *checker) alwaysHas(t Type) bool {
	n, ok := t.(*Named)
	if !ok || len(c.tparams) == 0 || c.given != nil || c.raw != nil || !slices.ContainsFunc(n.Args, func(a Type) bool { return a != nil && !known(a) && !isA[*TypeParam](a) }) {
		return false
	}
	o := c.w.decl(c.pkg, n)
	return o != nil && o.Kind == StructObj && !o.Unsure && len(c.w.info(o).embeds) == 0
}

// memberElsewhere reports whether a file that is not compiled here gives t the
// method name.
func (c *checker) memberElsewhere(t Type, name string) bool {
	if c.notOfFixed(t, name) {
		return c.silent()
	}
	return c.silent() || c.anywhere(t, func(h *Package, recv string) bool { return h.declares(recv, name) })
}

// constantElsewhere is memberElsewhere for the constants of t.
func (c *checker) constantElsewhere(t Type, name string) bool {
	return c.anywhere(t, func(h *Package, recv string) bool {
		o := h.statics[methodKey{recv, name}]
		return o != nil && o.Kind == ConstObj
	})
}

// hasConstant reports whether x spells a type that has the constant name, as `Limits.max`.
func (c *checker) hasConstant(x syntax.Expr, name string) bool {
	t := c.typeNamed(x)
	return t != nil && c.constantElsewhere(t, name)
}

// otherMember is other for a method of t, or a member that t has with some flag.
func (c *checker) otherMember(t Type, name string) (m Member, ok bool) {
	if !c.dormant {
		return Member{}, false
	}
	c.anywhere(t, func(h *Package, recv string) bool {
		if o := h.method(recv, name); o != nil {
			m, ok = c.methodMember(o, nil), true
			return true
		}
		for _, o := range append([]*Object{h.Lookup(recv)}, h.again...) {
			if o == nil || o.Name != recv || o.Kind != StructObj && o.Kind != AliasObj {
				continue
			}
			if of := c.w.info(o).variants; len(of) == 1 {
				if got, f := c.find(of[0], name, false); f == present {
					m, ok = got, true
					return true
				}
			}
			for _, f := range c.w.info(o).fields {
				if f.Name == name {
					m, ok = Member{Obj: f, Name: name, Type: f.Type}, true
					return true
				}
			}
		}
		return false
	})
	return m, ok
}

// anywhere reports whether f is true for any package that can declare methods of t, with
// what it has for every platform, and the name that t has as their receiver.
func (e *env) anywhere(t Type, f func(h *Package, recv string) bool) bool {
	for _, u := range []Type{deref(t), e.base(t)} {
		pkg, recv := e.w.Builtin, ""
		switch u := u.(type) {
		case *Named:
			pkg, recv = e.at(u.Pkg), u.receiver()
		case *Basic:
			recv = settle(u).(*Basic).Name
		case *Array, *Fixed:
			recv = "array"
		case *Map:
			recv = "map"
		}
		if recv == "" || pkg == nil {
			continue
		}
		for _, h := range append(e.w.hidden(pkg), e.w.hidden(e.pkg)...) {
			if f(h, recv) {
				return true
			}
		}
	}
	return false
}

// called returns the function with the name of the constant or global o if x is being
// called.
func (c *checker) called(x syntax.Expr, o *Object) *Object {
	if o.Kind.isValue() && x == c.callee {
		if f := o.Pkg.Function(o.Name); f != nil {
			return f
		}
	}
	if o.Kind == FnObj && x != c.callee && o.Pkg != c.w.Builtin { // `max_u32` alone is the constant
		if b := c.w.Builtin.Lookup(o.Name); b != nil && b.Kind == ConstObj {
			return b
		}
	}
	return o
}

// hidesModule reports whether the module has a constant called like itself, which is not
// what `a.name` means in the module a when it also has a constant called name.
func (c *checker) hidesModule(module, name string) bool {
	if o, _ := c.local(module); o != nil {
		return false
	}
	isConst := func(o *Object) bool { return o != nil && o.Kind == ConstObj && o.Pkg == c.pkg }
	return isConst(c.lookupQuiet(module)) && isConst(c.lookupQuiet(name))
}

func (c *checker) moduleMember(x *syntax.Selector, m *moduleRef, name string, indexed bool) Type {
	if m.Lang != "" {
		called := x == c.callee && x != c.typed
		o := c.lookupC(m.Lang, name) // most constants of C are declared nowhere
		if !called || o == nil {
			if t := c.typeC(m.Lang, name); t != nil {
				o = t
			}
		}
		if o == nil || !o.speaks(m.Lang) {
			if called && o == nil && m.Lang == "C" && c.unknownC(name) {
				c.errorf(x, "undefined", "unknown function of C `C."+name+"`: declare it, as in `fn C."+name+"(a int) int`")
			}
			return nil
		}
		c.useAs(x.Sel, o, nil)
		if !o.Kind.IsType() {
			return c.w.typeOf(o, c.busy)
		}
		return &typeValue{named(o, nil)}
	}
	p := c.at(m.Key)
	if p == nil {
		return nil
	}
	o := p.Lookup(name)
	if o == nil {
		o = c.other(p, name, names)
	}
	if o == nil {
		if len(p.Units) > 0 && !c.elsewhere(p, name) {
			c.noMember(x, x.Sel, "undefined", "module `"+cmp.Or(path(x.X), called(x.X))+"` has no `"+name+"`")
		}
		return nil
	}
	o = c.called(x, o)
	c.useAs(x.Sel, o, nil)
	if !o.Kind.IsType() && (o.Kind != FnObj || x == c.callee) {
		// naming a private type or function is fine, making or calling one is not
		c.checkPub(x.Sel, o)
	}
	if o.Kind == ConstObj || o.Kind == FnObj && x != c.callee {
		c.outdated(x.Sel, o)
	}
	if o.Kind == FnObj && x != c.callee {
		c.hasNoBody(x.Sel, o)
		if !indexed && !o.Unsure && len(o.TypeParams()) > 0 && !c.doubt && c.eachOf != syntax.Expr(x) && (c.forC != syntax.Expr(x) || o.Pkg.Name != "math") && c.ruled() {
			c.rule(x, Error, "type-parameter", "`"+o.Name+"` has type parameters: say which types it takes, as in `"+c.text(x)+"[int]`")
		}
	}
	t := c.w.typeOf(o, c.busy)
	if o.Kind.IsType() {
		return &typeValue{t}
	}
	if c.casts > 0 {
		if s, ok := c.castOf(path(x)); ok {
			return s
		}
	}
	return t
}

func (c *checker) index(x *syntax.Index) Type {
	asked := c.asked == x
	c.typeArgs, c.recvArgs = x, nil
	sure, called := c.sure == x || asked, c.callee == x.X
	c.typeless(x.X)
	xt := c.expr(x.X, nil)
	fixed := c.recvArgs
	c.typeArgs, c.recvArgs = nil, nil
	switch t := xt.(type) {
	case *typeValue: // Foo[int]
		args := make([]Type, len(x.Args))
		for i, a := range x.Args {
			args[i] = c.typeArg(a)
		}
		if n, ok := t.T.(*Named); ok {
			if o := c.w.decl(c.pkg, n); o != nil && o.Lang == "" && !o.Unsure && len(o.TypeParams()) == 0 && !called && !asked && c.plain() && len(args) > 0 {
				c.rule(x, Error, "type-parameter", "`"+o.Name+"` has no type parameters")
				return nil
			}
			n = n.with(args)
			c.allowedType(x, n)
			return &typeValue{n}
		}
		return t
	case *Fn: // f[int]
		var o *Object
		if u := c.lastUse(x.X); u != nil {
			o = u.Obj
		}
		if o == nil || o.Kind != FnObj && o.Kind != MethodObj || len(o.TypeParams()) == 0 { // it adds nothing
			for _, a := range x.Args {
				c.mute++
				c.expr(a, nil)
				c.mute--
			}
			c.noTypeArgs(x, o)
			c.indexesFn(x, o)
			if o == nil || o.Kind == FnObj {
				return nil
			}
			return t // of a variable, or the parameters are those of the receiver
		}
		c.paramsOf(x, o)
		if sel, ok := x.X.(*syntax.Selector); ok && !called && ofType(o) && len(c.tparams) == 0 { // in a generic function it does
			c.noInstance(x, sel)
		} else if !called && o.Kind == FnObj {
			c.readsAsValue(x)
		}
		m, params := map[string]Type{}, o.TypeParams()
		at := 0
		if o.Kind == MethodObj { // those of the receiver may come before
			at = min(len(params)-len(x.Args), 0)
		}
		where := map[string]syntax.Node{}
		for _, a := range x.Args {
			if t := c.typeArg(a); at >= 0 && at < len(params) {
				m[params[at]], where[params[at]] = t, a
			}
			at++
		}
		if len(x.Args) == len(params) && fixed != nil && c.fixedArgs(o, fixed, m, where) {
			return nil // which of them it gives is not known
		}
		c.allowed(o, m, func(param string) syntax.Node { return where[param] })
		c.recvArgs, c.explicit = fixed, m
		return subst(t, m)
	case nil:
		for _, a := range x.Args {
			c.mute++
			c.expr(a, nil)
			c.mute--
		}
		return nil
	}
	if xt == Void {
		c.noValue(x.X)
		xt = nil
	}
	if s, ok := xt.(*Tuple); ok {
		c.severalValues(x.X, s)
		xt = nil
	}
	isRange := cuts(x)
	if inner, wrapped := unwrap(xt); wrapped {
		c.mustUnwrap(x.X, xt)
		xt = inner
	}
	u := c.under(xt)
	c.indexed(x, u)
	if _, ok := u.(*Fn); ok { // cb[T], where the type of cb has a name
		for _, a := range x.Args {
			c.mute++
			c.expr(a, nil)
			c.mute--
		}
		return xt
	}
	if p, ok := u.(*Pointer); ok {
		switch e := c.under(p.Elem).(type) {
		case *Fixed:
			if _, alias := p.Elem.(*Named); alias {
				u = nil // V indexes the pointer or the array, depending on how it was made
			} else {
				u = e
			}
		case *Array, *Map:
			u = e
		}
	}
	var key, elem Type = Int, nil
	var by *Named
	switch t := u.(type) {
	case *Array:
		elem = t.Elem
		if isRange {
			elem = xt
			if _, ok := c.under(xt).(*Pointer); ok { // part of what it refers to
				elem = u
			}
		}
	case *Fixed:
		elem = t.Elem
		by = t.By
		if isRange {
			elem = &Array{t.Elem}
			if t.Packed {
				c.errorf(x, "index", "a packed array cannot be cut with `..`: its elements share their bytes")
			}
		} else if by != nil {
			key = by
		}
	case *Map:
		key, elem = t.Key, t.Val
		if isRange {
			c.unindexed(x, xt, true)
		} else if !sure {
			c.looksUp(x, t)
		}
	case *Pointer:
		elem = c.w.unaliased(c.pkg, t.Elem)
		if isRange {
			elem = nil
			c.unindexed(x, xt, true)
		}
	case *Basic:
		switch {
		case t == String && isRange:
			elem = String
		case t == String:
			elem = U8
		case t == Voidptr || t == Byteptr || t == Charptr:
			elem = nil
			if t != Voidptr && isRange {
				c.mistake(x, "index", "`"+c.fmt(xt)+"` cannot be cut with `..`: a pointer does not know how much there is")
			} else if t != Voidptr {
				elem = U8
			}
		case isNumber(t) || t == Bool:
			c.errorf(x, "index", "`"+c.fmt(settle(xt))+"` cannot be indexed")
		}
	case *Chan, *Thread:
		c.errorf(x, "index", "`"+c.fmt(settle(xt))+"` cannot be indexed")
	case *Fn: // of a variable: f[int]
		for _, a := range x.Args {
			c.mute++
			c.expr(a, nil)
			c.mute--
		}
		return t
	case *Named:
		key = nil
		if set, ok := c.ownMethod(t, "[]="); ok && c.writes == x {
			if f, ok := set.Type.(*Fn); ok && f != nil && len(f.Params) == 2 {
				key, elem = f.Params[0].Type, f.Params[1].Type
				c.indexesOwn(x, key, isRange)
			}
		} else if get, ok := c.ownMethod(t, "[]"); ok {
			if f, ok := get.Type.(*Fn); ok && f != nil {
				elem = f.Ret
				if len(f.Params) == 1 {
					key = f.Params[0].Type
					c.indexesOwn(x, key, isRange)
				}
			}
		} else if !sure || !c.defines(t, "[]=") { // writesOwn says what it lacks
			c.unindexed(x, xt, isRange)
		}
	default:
		key = nil
		c.unindexed(x, xt, isRange)
	}
	_, own := u.(*Named)
	if !own && elem != nil && len(x.Args) > 1 {
		c.errorf(x.Args[1], "count", "expected 1 index, got "+strconv.Itoa(len(x.Args)))
	}
	for _, a := range x.Args {
		if r, ok := a.(*syntax.Range); ok && isRange && by != nil && r.Hi == nil && r.Lo != nil { // x[.b..]
			c.record(r, Int)
			c.indexedBy(r.Lo, by, c.gives(r.Lo, by))
			continue
		} else if ok && isRange && key == Int && !own {
			c.cut(x, r, u)
			continue
		}
		told := c.told()
		c.takesRange(a)
		c.byItself(a)
		if key == Int && isA[*syntax.Lambda](bare(a)) {
			c.rule(a, Error, "index", "an index must be an integer, not a lambda")
			continue
		}
		at := c.gives(a, key)
		if by != nil && !isRange {
			c.indexedBy(a, by, at)
			continue
		}
		if _, isMap := u.(*Map); isMap && c.byAddress(a, key, at) {
			continue
		}
		if r, ok := a.(*syntax.Range); ok && isRange && c.info != nil && !c.failed(told) {
			c.integers(r, c.info.typeOf(r.Lo), c.info.typeOf(r.Hi))
		}
		if own {
			c.byOwn(a, key, at)
		} else if _, isMap := u.(*Map); isMap && !isRange {
			if c.under(at) == Rune && isNumber(c.under(key)) && c.under(key) != Rune {
				c.mistake(a, "mismatch", "key: expected `"+c.fmt(key)+"`, not `rune`")
			} else {
				c.assign(a, key, at, "key")
			}
		} else if _, isBasic := key.(*Basic); isBasic && !isRange {
			if _, wrapped := unwrap(at); wrapped {
				c.unhandled(a, at)
			} else if c.uncalled(a, at) {
				continue
			} else {
				c.position(a, at, u, x.Gated, false, false)
			}
		}
	}
	return elem
}

func (c *checker) lastUse(x syntax.Expr) *Use {
	if c.info == nil {
		if c.last != nil && c.lastEnd == int32(x.End()) {
			return &Use{Obj: c.last}
		}
		return nil
	}
	if n := len(c.info.uses); n > 0 && c.info.uses[n-1].Span.End() == x.End() {
		return &c.info.uses[n-1]
	}
	return nil
}

// ownParams reports whether x, which was just read, names a function: the T of its signature is
// not that of the code around.
func (c *checker) ownParams(x syntax.Expr) bool {
	_, name := x.(*syntax.Ident)
	u := c.lastUse(x)
	return name && u != nil && u.Obj != nil && u.Obj.Kind == FnObj
}

// typeArg reads a type written between the brackets of an index, where V also takes T{} for T.
func (c *checker) typeArg(x syntax.Expr) Type {
	if isEmpty(x) {
		x = x.(*syntax.StructLit).Type
	}
	if ofValue(x) && len(c.tparams) == 0 {
		c.rule(x, Error, "comptime", "V does not take the type of a value here: write the type")
	}
	t := c.typ(x)
	c.env.notInside(x)
	c.noSchema(x, t)
	return t
}

// ofValue reports whether x is typeof(v), and nothing else.
func ofValue(x syntax.Expr) bool {
	of, ok := x.(*syntax.Builtin)
	return ok && of.Kind == syntax.KwTypeOf
}

// isEmpty reports whether x is T{}.
func isEmpty(x syntax.Expr) bool {
	l, ok := x.(*syntax.StructLit)
	return ok && l.Type != nil && len(l.Fields) == 0
}

// ofTypeOf reports whether x is typeof(v).name, or a name after that.
func ofTypeOf(x *syntax.Selector) bool {
	for {
		switch of := x.X.(type) {
		case *syntax.Builtin:
			return of.Kind == syntax.KwTypeOf
		case *syntax.Selector:
			x = of
		default:
			return false
		}
	}
}

// typeParamOf is the name of the type parameter that x, as in `typeof[T]()`, is for, or "".
func (c *checker) typeParamOf(x *syntax.Builtin) string {
	if len(x.Args) != 1 || !strings.HasPrefix(strings.TrimPrefix(c.unit.File.Src[x.P:], "$"), "typeof[") {
		return ""
	}
	if id, ok := x.Args[0].(*syntax.Ident); ok && slices.Contains(c.tparams, id.Name) {
		return id.Name
	}
	return ""
}

// lacksPart reports x, as in `T.key_type`, if the type t has no such part.
func (c *checker) lacksPart(x *syntax.Selector, t Type) {
	if !known(t) {
		return
	}
	if _, ok := c.accessed(t, x.Sel.Name); ok {
		return
	}
	inner, _ := unwrap(t)
	what := ""
	switch x.Sel.Name {
	case "key_type", "value_type":
		what = "a map"
	case "element_type":
		what = "an array"
	case "pointee_type":
		what = "a reference"
	case "payload_type":
		what = "an option nor a result"
	case "variant_types":
		if !c.isSum(inner) {
			what = "a sum type"
		}
	}
	if what != "" {
		c.errorf(x.Sel, "no-member", "`"+c.fmt(t)+"` has no `"+x.Sel.Name+"`: it is not "+what)
	}
}

// accessed is the type that .payload_type, or another of its like, of the type t stands for.
func (c *checker) accessed(t Type, name string) (Type, bool) {
	inner, wrapped := unwrap(t)
	switch name {
	case "payload_type":
		if wrapped {
			return inner, true
		}
	case "pointee_type":
		if p, ok := c.under(inner).(*Pointer); ok {
			return p.Elem, true
		}
	case "element_type":
		switch l := c.under(t).(type) {
		case *Array:
			return l.Elem, true
		case *Fixed:
			return l.Elem, true
		}
	case "key_type":
		if m, ok := c.under(t).(*Map); ok {
			return m.Key, true
		}
	case "value_type":
		if m, ok := c.under(t).(*Map); ok {
			return m.Val, true
		}
	}
	return nil, false
}

func (c *checker) postfix(x *syntax.Postfix) Type {
	told := c.told()
	if x.Op != syntax.Inc && x.Op != syntax.Dec {
		c.asked = bare(x.X)
	}
	var t Type
	if m, ok := x.X.(*syntax.Match); ok && !m.Comptime {
		var subject Type
		if t, subject = c.saved(m, nil, true); subject != nil {
			return t
		}
	} else {
		t = c.value(x.X, nil)
	}
	switch x.Op {
	case syntax.Inc, syntax.Dec:
		c.target(x.X, x.Op)
		if c.keepsRange(x, x.X, t) {
			return Void
		}
		if u, ok := bare(x.X).(*syntax.Unary); ok && u.Op == syntax.Star && c.stepsReference(x, u.X, x.Op) {
			return Void
		}
		c.noVariable(x.X, x.Op)
		c.staysPut(x.X)
		if i, ok := bare(x.X).(*syntax.Index); ok {
			c.overwritten(i, x.Op)
		}
		c.mutable(x.X, "change it")
		c.fixedFields(x.X)
		if c.shares() {
			c.changesUnlocked(x.X, stepped)
		}
		if !c.unfollowed(x.X, t, true) {
			c.movesBy(x, x.X, x.Op, t, nil)
		}
		if u := c.under(t); u == String || u == Bool || waited(u) {
			c.errorf(x, "operand", "`"+x.Op.String()+"` needs a number, not `"+c.fmt(t)+"`")
		} else if of := c.option(t); isOption(of) {
			c.mustUnwrap(x.X, of)
		} else {
			c.steps(x, t)
		}
		return Void
	}
	c.unopened(x.X)
	if _, isList := x.X.(*syntax.ArrayLit); isList {
		return nil
	}
	if call, ok := x.X.(*syntax.Call); ok {
		fn := call.Fn
		if sel, ok := fn.(*syntax.Selector); ok {
			fn = sel.X
		}
		if at, ok := fn.(*syntax.ComptimeCall); ok && at.Runs() {
			c.failsEarly(x)
		}
	}
	t = c.option(t)
	inner, wrapped := unwrap(t)
	if !wrapped {
		inner = c.despite(told, x.X, t)
		if call, isCall := x.X.(*syntax.Call); isCall && known(t) && !c.isTypeExpr(call.Fn) && len(c.tparams) == 0 {
			c.errorf(x, "propagate", "`"+x.Op.String()+"` needs an option or a result, and this is `"+c.fmt(settle(t))+"`")
		} else if _, isMap := bare(x.X).(*syntax.MapLit); !c.failed(told) && (!isCall || c.isTypeExpr(call.Fn)) {
			at := syntax.Span{P: int32(x.End() - 1), E: int32(x.End())}
			if x.Op == syntax.Question && c.sent != syntax.Expr(x) || x.Op == syntax.Not && (isA[*syntax.Paren](x.X) || isA[*syntax.Unsafe](x.X)) && isA[*syntax.Index](bare(unwrapUnsafe(x.X))) {
				c.neverFails(x.X, t, at, x.Op.String())
			} else if isMap {
				c.rule(at, Error, "propagate", "`!` needs a result, and this is a map")
			}
		}
		return inner
	}
	if call, isCall := bare(unwrapUnsafe(x.X)).(*syntax.Call); isCall && len(c.tparams) == 0 && isOption(t) != (x.Op == syntax.Question) {
		what, op := "a result", "!"
		if isOption(t) {
			what, op = "an option", "?"
		}
		c.errorf(syntax.Span{P: int32(x.End() - 1), E: int32(x.End())}, "propagate", "`"+calleeName(call)+"()` returns "+what+": propagate it with `"+op+"`")
		return inner
	}
	if _, isQuery := x.X.(*syntax.Sql); isQuery && x.Op == syntax.Question && !isOption(t) {
		c.rule(syntax.Span{P: int32(x.End() - 1), E: int32(x.End())}, Error, "propagate", "a query gives a result: propagate it with `!`")
		return inner
	}
	if _, isCall := x.X.(*syntax.Call); !isCall && x.Op == syntax.Not && isOption(t) && len(c.tparams) == 0 {
		if _, isIndex := x.X.(*syntax.Index); !isIndex {
			c.rule(syntax.Span{P: int32(x.End() - 1), E: int32(x.End())}, Error, "propagate", "this is an option: propagate it with `?`")
			return inner
		}
	}
	if c.fn != nil && (known(c.fn.ret) || c.fn.lambda) {
		ret := c.option(c.fn.ret)
		_, fallible := unwrap(ret)
		other := isOption(ret) != isOption(t)
		switch from := x.X.(type) {
		case *syntax.Call:
			if (!fallible || other) && !isCast(from) {
				c.cannotPropagate(x, t)
			}
		case *syntax.Selector:
			if x.Op == syntax.Question && isOption(t) && other {
				c.cannotPropagate(x, t)
			}
		}
	}
	return inner
}

// cannotPropagate reports that the function around returns no option, or no error, that x
// could be. Tests and main can propagate all, and V does not look at generic code.
func (c *checker) cannotPropagate(x *syntax.Postfix, t Type) {
	if !c.fn.main && len(c.tparams) == 0 {
		c.mustReturn(x, t)
	}
}

func (c *checker) mustReturn(x *syntax.Postfix, t Type) {
	what := "`!` to propagate an error"
	if isOption(t) {
		what = "`?` to propagate an option"
	}
	if c.fn.lambda {
		c.errorf(syntax.Span{P: int32(x.End() - 1), E: int32(x.End())}, "propagate", "this lambda is for something that takes no "+what[len("`!` to propagate an "):]+": say here what to do then, with `or { ... }`")
		return
	}
	c.errorf(syntax.Span{P: int32(x.End() - 1), E: int32(x.End())}, "propagate", "`"+c.fn.name+"` must return "+what)
}

// despite returns what is known of x, which has type t, after what was reported since told: nothing
// of a call, as another one may be meant. An element of a list is still that for V, unless a
// name is not known.
func (c *checker) despite(told int, x syntax.Expr, t Type) Type {
	if !c.failed(told) {
		return t
	}
	_, isIndex := bare(x).(*syntax.Index)
	if !isIndex || slices.ContainsFunc(c.info.diags[told:], func(d Diag) bool { return d.Code == "undefined" }) {
		return nil
	}
	return t
}

// orExpr types `x or { ... }`. used is false when the value is dropped, and then
// the block need not have one.
func (c *checker) orExpr(x *syntax.OrExpr, want Type, used bool) Type {
	if m, ok := x.X.(*syntax.Match); ok && !m.Comptime {
		return c.orMatch(x, m, want, used)
	}
	outer := want
	want = nil
	callee := c.callee
	if p, ok := callee.(*syntax.Paren); ok {
		callee = p.X
	}
	told := c.told()
	c.asked = bare(x.X)
	var t Type
	c.inFull(x.X, func() { t = c.option(c.value(x.X, want)) })
	opened := c.unopened(x.X)
	inner, wrapped := unwrap(t)
	if m, ok := bare(x.X).(*syntax.Match); ok && !m.Comptime && wrapped && !c.failed(told) {
		c.rule(syntax.Span{P: int32(x.X.End()), E: x.Body.P}, Error, "or", "V takes no `or` after a `match`: keep what it gives in a variable, and write it after that")
	}
	if !wrapped {
		inner = c.despite(told, x.X, t)
		if call, isCall := x.X.(*syntax.Call); isCall && known(t) && !c.isTypeExpr(call.Fn) && !isInsert(call) && len(c.tparams) == 0 {
			what := "nothing"
			if t != Void {
				what = "`" + c.fmt(settle(t)) + "`"
			}
			c.errorf(syntax.Span{P: int32(x.X.End()), E: x.Body.P}, "or", "this `or` is never used: the call returns "+what+", not an option or a result")
		} else if (!isCall || c.isTypeExpr(call.Fn)) && !c.failed(told) {
			c.neverFails(x.X, t, syntax.Span{P: int32(x.X.End()), E: x.Body.P}, "or")
		}
		if c.failed(told) && c.fn != nil { // V does not look at the block
			defer func(lost bool) { c.fn.lost = lost }(c.fn.lost)
			c.fn.lost = true
		}
	} else if _, isSQL := bare(x.X).(*syntax.Sql); isSQL && isOption(inner) { // V does not unpack a sum here
		inner = c.library("orm", "AggregateValue")
	}
	if unlock := c.keepsLocked(x.X); unlock != nil {
		defer unlock()
	}
	s := c.open(x.Body)
	defer c.close(s)
	if callee == x || !opened && hasError(x.X, t) { // V does not look into what is called
		c.magic("err", c.ierror(), x.Body)
	}
	if !used {
		if inner == nil || !wrapped || !isVoid(inner) {
			c.blockIn(x.Body, place{value: true})
			c.orUnused(x, inner)
			return inner
		}
		p := c.place.inner()
		p.value = false
		c.blockIn(x.Body, p)
		return inner
	}
	told = c.told()
	var bt Type
	ends := false
	wanted := inner
	if n := len(x.Body.Stmts); n > 0 {
		if last, ok := x.Body.Stmts[n-1].(*syntax.ExprStmt); ok {
			wanted = alone(last.X, inner)
			c.orGives = bare(last.X)
		}
	}
	c.inFull(x.Body, func() { bt, ends = c.blockValue(x.Body, wanted) })
	if c.failed(told) {
		return nil // V does not know what it gives either
	}
	switch y := x.X.(type) {
	case *syntax.Ident, *syntax.Selector:
		if !wrapped { // it is known not to be `none`
			return inner
		}
	case *syntax.Call:
		if isInsert(y) {
			return inner
		}
	}
	if !ends && known(inner) && !isVoid(inner) && bt == Void && lacksValue(x.Body) {
		c.lacksOr(x.Body, inner)
	}
	y, ok := x.X.(*syntax.Unary)
	if ok = ok && y.Op == syntax.Arrow; ok && isOption(t) {
		return inner // the channel has options
	}
	if ok && !wrapped && (bt == None || isOption(bt) && !isOption(inner)) && known(inner) && len(c.tparams) == 0 {
		c.rule(x.Body.Stmts[len(x.Body.Stmts)-1], Error, "or-value", "this `or` block must give a `"+c.fmt(settle(inner))+"`, not an option")
		return inner
	}
	if ix, ok := x.X.(*syntax.Index); ok && bt == None && isOption(t) {
		if _, isMap := c.base(c.typeQuietly(ix.X)).(*Map); isMap {
			return t // what the map holds is an option already
		}
	}
	defer func(old bool) { c.orOfMap = old }(c.orOfMap)
	ix, ok := bare(x.X).(*syntax.Index)
	c.orOfMap = ok && isA[*Map](c.base(c.typeQuietly(ix.X)))
	if !ends && (c.orValue(x, endOf(x.Body, bt), inner, outer) || c.orShared(x)) {
		return inner
	}
	if !ends && inner != nil && inner != Void && bt != nil && len(x.Body.Stmts) > 0 {
		last := x.Body.Stmts[len(x.Body.Stmts)-1]
		// The block may also give another option, or an error to return.
		value, _ := unwrap(bt)
		if es, ok := last.(*syntax.ExprStmt); ok && value != Void && bt != None && bt != Nil && !c.isError(bt) {
			if (bt == IntLit || isNumber(c.under(bt))) && c.notReference(es.X, inner, bt, "`or` value") {
				return inner
			}
			if !c.assignable(inner, value) || c.unmixable(inner, value) || !c.converts(es.X, inner, value, "`or` value") {
				c.assign(es.X, inner, bt, "`or` value")
			}
		}
	}
	return inner
}

// lacksValue reports whether V notices that the block of an `or`, which has no value, needs one.
// It does not after `x++`, a loop, a `defer` or a block, unless that is empty and there is
// nothing else.
func lacksValue(b *syntax.Block) bool {
	n := len(b.Stmts)
	if n == 0 {
		return true
	}
	switch last := b.Stmts[n-1].(type) {
	case *syntax.ExprStmt:
		x, ok := last.X.(*syntax.Postfix)
		return !ok || x.Op != syntax.Inc && x.Op != syntax.Dec
	case *syntax.AssignStmt, *syntax.Assert:
		return true
	case *syntax.Block:
		return n == 1 && len(last.Stmts) == 0
	}
	return false
}

// isInsert reports whether x calls an array method that can fail when memory runs
// out, and takes an `or` for it.
func isInsert(x *syntax.Call) bool {
	s, ok := x.Fn.(*syntax.Selector)
	return ok && (s.Sel.Name == "insert" || s.Sel.Name == "prepend" || s.Sel.Name == "ensure_cap")
}

// isTypeExpr reports whether x, which was typed already, names a type.
func (c *checker) isTypeExpr(x syntax.Expr) bool {
	if c.info == nil {
		return false
	}
	_, ok := c.info.typeOf(x).(*typeValue)
	return ok
}

func (c *checker) structLit(x *syntax.StructLit, want Type) Type {
	var t Type
	if c.partOf(x.Type) {
		c.errorf(x, "unknown-type", "V does not make a `"+c.text(x.Type)+"` with braces: what this gives is the number of the type")
		return nil
	}
	c.sharedLit(x)
	if st, ok := x.Type.(*syntax.StructType); ok && st.Decl == nil { // struct { a: 1 }
		for _, f := range x.Fields { // V asks it of those of C too
			if f.Name != nil {
				c.lower(f.Name, "field")
			}
		}
		inner, _ := unwrap(want)
		if n, ok := c.under(inner).(*Named); ok && n.Name == inlineStruct {
			t = n
		} else {
			return c.inlineOf(x)
		}
	} else if ofValue(x.Type) { // typeof(v){}
		t = c.typ(x.Type)
		c.record(x.Type, &typeValue{t})
		return t
	} else if x.Type != nil {
		if typ := path(x.Type); strings.HasPrefix(typ, "C.") || strings.HasPrefix(typ, "JS.") {
			t = c.typ(x.Type)
			c.record(x.Type, &typeValue{t})
		} else {
			c.made = x.Type
			if generic, ok := x.Type.(*syntax.Index); ok {
				c.made = generic.X
			}
			t = c.madeType(x.Type)
			if id, ok := x.Type.(*syntax.Ident); ok && id.Name == "map" {
				c.oldMap(x)
			}
		}
		if sel, ok := x.Type.(*syntax.Selector); ok {
			if n, ok := t.(*Named); ok {
				if o := c.w.decl(c.pkg, n); o != nil {
					c.checkPub(sel.Sel, o)
				}
			}
		}
		if n, ok := c.under(t).(*Named); ok && len(n.Args) > 0 && len(c.tparams) == 0 && c.given == nil {
			if o := c.w.decl(c.pkg, t.(*Named)); isA[*syntax.Index](x.Type) || o != nil && len(o.TypeParams()) == 0 { // V does not look at `Box{}`
				c.hashable(x.Type, t)
			}
		}
	} else {
		t = want
	}
	c.litRules(x, t)
	if o, ok := t.(*Option); ok {
		c.fieldValues(x, o.Elem, nil)
		return t
	}
	return c.fieldValues(x, t, want)
}

// sharedLit reports x if it says `shared` itself, and not the variable that it is for, and the value of a thread.
func (c *checker) sharedLit(x *syntax.StructLit) {
	if !c.ruled() {
		return
	}
	switch t := x.Type.(type) {
	case *syntax.PrefixType:
		if t.Op == syntax.KwShared && !isPath(t.X) && !isA[*syntax.MapType](t.X) {
			c.errorf(t, "shared", "`shared` goes before the name of a variable, as in `shared x := "+c.text(t.X)+"{}`")
		}
	case *syntax.Ident:
		if t.Name == "thread" {
			c.errorf(t, "undefined", "nothing but `spawn` gives a thread")
		}
	}
}

// madeType is the type x of a struct literal. V only looks at what x itself is given, not at what
// its arguments are, and not even at that if x is another name for a type.
func (c *checker) madeType(x syntax.Expr) Type {
	g, ok := x.(*syntax.Index)
	lax := c.lax
	c.lax = lax || ok
	t := c.expr(x, nil)
	c.lax = lax
	v, isType := t.(*typeValue)
	if !isType {
		if _, isModule := t.(*moduleRef); !isModule && known(t) {
			c.rule(x, Error, "unknown-type", "`"+c.text(x)+"` is not a type")
		}
		return nil
	}
	if ok {
		c.fewArgs(g, v.T)
		if _, o := c.declOf(v.T); o != nil && o.Kind == StructObj {
			c.allowedType(g, v.T)
		}
	}
	return v.T
}

// integer reports x, of type t, if it cannot be a number of things.
func (c *checker) integer(x syntax.Expr, t Type, what string) {
	if t == nil || !known(t) {
		return
	}
	if _, wrapped := unwrap(t); wrapped {
		told := c.told()
		if c.mustUnwrap(x, t); c.failed(told) {
			return
		}
	}
	if b, ok := c.under(t).(*Basic); ok && isNumber(b) && !isFloat(b) {
		return
	}
	c.errorf(x, "mismatch", what+" must be an integer, not `"+c.fmt(settle(t))+"`")
}

// inlineOf returns the type that `struct { a: 1 }` has by itself.
func (c *checker) inlineOf(x *syntax.StructLit) Type {
	types, all := make([]Type, len(x.Fields)), true
	for i, f := range x.Fields {
		types[i] = settle(c.value(f.X, nil))
		all = all && f.Name != nil
	}
	if !all { // some come from another value
		return nil
	}
	o, ok := c.w.inlines.Load(x)
	if !ok {
		n := &Object{Kind: StructObj, Name: inlineStruct, Pkg: c.pkg, Unit: c.unit, Span: x.Type.(*syntax.StructType).Span, Node: x}
		n.near = append(slices.Clip(c.near), n)
		in := &typeInfo{}
		for i, f := range x.Fields {
			in.fields = append(in.fields, &Object{Kind: FieldObj, Name: Plain(f.Name.Name), Pkg: c.pkg, Unit: c.unit,
				Span: f.Name.Span, Node: f, Owner: n, Pub: true, Mut: true, Type: types[i]})
		}
		c.w.infos.Store(n, in)
		o, _ = c.w.inlines.LoadOrStore(x, n)
	}
	for i, f := range c.w.info(o.(*Object)).fields {
		c.def(x.Fields[i].Name, f, f.Type)
	}
	return named(o.(*Object), nil)
}

// fieldValues checks what a literal of type t gives. It returns that type, with the
// arguments that a generic struct written without them gets: those of want, if it is one of the
// same struct that can have such fields, or else those of its fields.
func (c *checker) fieldValues(x *syntax.StructLit, t, want Type) Type {
	u := c.base(t)
	switch u := u.(type) {
	case *Thread:
		if isA[*syntax.ChanType](x.Type) {
			c.errorf(x, "misplaced", "nothing makes a thread but `spawn`, as in `spawn work()`")
		}
	case *Basic:
		c.noEmpty(x, t)
		for _, f := range x.Fields {
			var ft Type
			if f.Name != nil && u == String { // string{str: p, len: n}
				if m, ok := c.builtinField("string", f.Name.Name); ok {
					c.useAs(f.Name, m.Obj, m.Type)
					ft = m.Type
				}
			}
			c.value(f.X, ft)
		}
		return t
	case *Array, *Fixed:
		if l, ok := x.Type.(*syntax.ArrayType); ok {
			c.madeList(x, l, t)
			c.typedElements(x, l, u)
		}
		for _, f := range x.Fields {
			var ft Type
			if f.Name != nil {
				m, _ := c.builtinField("array", f.Name.Name)
				c.useMember(f.Name, &m)
				c.byItself(f.X)
				_, fixed := u.(*Fixed)
				_, direct := x.Type.(*syntax.ArrayType)
				switch f.Name.Name {
				case "len", "cap":
					if ft = Int; fixed && !direct {
						c.rule(f.Name, Error, "no-member", "the length of this array is in its type, so it has no `"+f.Name.Name+"`")
					}
				case "init":
					s := c.open(f)
					if direct { // V only has them where the type is written like this
						c.magic("index", Int, f.Name)
						if !fixed {
							c.magic("it", Int, f.Name)
						}
					}
					c.castFrom, c.castTo = f.X, nil
					got := c.value(f.X, elemOf(u))
					c.outlasts(f.X)
					c.close(s)
					if c.misreads(elemOf(u), got, true) && c.plainlyOrUnsafe() {
						c.mistake(f.X, "mismatch", "initial value: expected `"+c.fmt(elemOf(u))+"`, not `"+c.fmt(got)+"`")
					} else if !c.startsFar(f.X, elemOf(u), got) {
						c.assign(f.X, elemOf(u), got, "initial value")
					}
					continue
				case "packed": // the parser tells where it goes
				default:
					if x.Type != nil {
						c.errorf(f.Name, "no-member", "an array has no `"+f.Name.Name+"` to give, only `len`, `cap` and `init`")
					}
				}
				if got := c.gives(f.X, ft); ft == Int {
					c.integer(f.X, got, "the `"+f.Name.Name+"` of an array")
				}
				continue
			}
			if l, ok := f.X.(*syntax.ArrayLit); ok && len(l.Elems) == 0 && x.Type != nil { // `[2]int[]`
				continue
			}
			c.value(f.X, u)
			t = counted(t, f.X)
		}
		c.lacksElements(x, u)
		c.startsAtZero(x, u)
		return t
	case *Map:
		if x.Type != nil {
			c.hashable(x.Type, t)
		}
		for _, f := range x.Fields {
			c.value(f.X, u)
		}
		return t
	case *Chan:
		for _, f := range x.Fields { // cap
			got := c.gives(f.X, Int)
			switch {
			case f.Name == nil:
				c.errorf(f.X, "mismatch", "a channel only takes its `cap`, as in `"+c.fmt(t)+"{cap: 1}`")
			case f.Name.Name == "cap":
				c.useMember(f.Name, &Member{})
				c.integer(f.X, got, "the `cap` of a channel")
				c.negative(f.X)
			default:
				c.useMember(f.Name, &Member{})
				c.errorf(f.Name, "no-member", "a channel has no `"+f.Name.Name+"` to give, only `cap`")
			}
		}
		return t
	case *Fn:
		if c.under(t) == Type(u) { // and not a reference to it
			c.noFnLit(x, t)
		}
	case *Named:
		o := c.w.decl(c.pkg, u)
		if o != nil && (o.Kind == StructObj) {
			if o.HasAttr("attribute") {
				c.cannotMake(x, t, o)
			}
			params := o.TypeParams()
			if len(params) == 0 && x.Type != nil {
				c.outdated(x.Type, o)
				c.emptyInterfaces(x, o, want)
				c.keepsPromise(x, o)
			}
			if len(params) == 0 || len(u.Args) > 0 || t != Type(u) {
				c.structFields(x, u, o, nil)
				return t
			}
			infer, from := &inferred{from: map[string]Type{}, fit: true}, c.recorded()
			wanted := c.argsWanted(u, want)
			if wanted != nil {
				infer.want = typeArgs(params, wanted)
			}
			c.structFields(x, u, o, infer)
			args := make([]Type, len(params))
			for i, name := range params {
				if args[i] = settle(infer.from[name]); args[i] == nil {
					if wanted == nil {
						c.untoldArgument(x, u, o, name)
					}
					return t
				}
			}
			if wanted != nil && infer.fit {
				args = wanted
			}
			c.settleFields(o, x.Fields, from, func(f *Object) Type { return subst(f.Type, typeArgs(params, args)) })
			n := u.with(args)
			if x.Type != nil {
				c.allowedType(x.Type, n)
				if slices.ContainsFunc(x.Fields, func(f *syntax.Arg) bool { return f.Name == nil }) {
					return n
				}
				for _, f := range c.w.info(o).fields {
					if !slices.ContainsFunc(x.Fields, func(v *syntax.Arg) bool { return Plain(v.Name.Name) == f.Name }) {
						c.unfitDefault(x, n, f, typeArgs(params, args))
					}
				}
			}
			return n
		}
		if o != nil && o.Kind == SumObj {
			c.firstVariant(x, o)
		} else if o != nil {
			c.cannotMake(x, t, o)
		} else if u.Mod == "C" && x.Type != nil && c.unknownC(u.Name) {
			c.errorf(x.Type, "unknown-type", "unknown type `C."+u.Name+"`: declare it, as in `struct C."+u.Name+" {}`")
		}
	}
	for _, f := range x.Fields {
		c.value(f.X, nil)
	}
	return t
}

// untoldArgument reports x, a value of the generic struct o that is written without its types, if no field that it gives depends on
// the type parameter name.
func (c *checker) untoldArgument(x *syntax.StructLit, n *Named, o *Object, name string) {
	if x.Type == nil || !c.plainlyOrUnsafe() || len(c.tparams) > 0 || o.Unsure || o.Lang != "" {
		return
	}
	d, ok := o.Node.(*syntax.StructDecl)
	if !ok || !slices.ContainsFunc(d.Fields, func(f *syntax.Field) bool { return f.Name == nil }) { // inferred looks at the others
		return
	}
	for _, f := range x.Fields {
		if f.Name == nil {
			return
		}
		m, found := c.written(n, f.Name.Name, false)
		if found != present || m.Method || mentionsParam(m.Type, name) {
			return
		}
	}
	c.errorf(x.Type, "type-parameter", "nothing here tells what `"+name+"` is: write it, as in `"+c.text(x.Type)+"[int]{}`")
}

// mentionsParam reports whether the type parameter name is in t.
func mentionsParam(t Type, name string) bool {
	return has(t, func(t Type) bool {
		p, ok := t.(*TypeParam)
		return ok && p.Name == name
	})
}

// inferred is what the fields of a literal tell of the type arguments of its struct.
type inferred struct {
	from map[string]Type // the arguments by the values of the fields
	want map[string]Type // those that are wanted, nil if none are
	fit  bool            // the values can be those of a struct with want
}

// argsWanted returns the type arguments of want if it is one of the generic struct n, or a
// reference to one, whose arguments are known.
func (c *checker) argsWanted(n *Named, want Type) []Type {
	if o, _ := unwrap(want); o != nil {
		want = o
	}
	w, ok := deref(c.under(want)).(*Named)
	if !ok || w.Name != n.Name || w.Pkg != n.Pkg || len(w.Args) == 0 || slices.ContainsFunc(w.Args, func(t Type) bool { return !known(t) }) {
		return nil
	}
	return w.Args
}

// alone returns want for x, nil if x says by itself what it is of: V does not look at what is
// wanted of a generic struct in some places.
func alone(x syntax.Expr, want Type) Type {
	if lit, ok := x.(*syntax.StructLit); ok && lit.Type != nil {
		if _, inline := lit.Type.(*syntax.StructType); !inline {
			return nil
		}
	}
	return want
}

// suits reports whether V takes a value of type got for a field that is of type t in the struct
// that is wanted. Among numbers it does not look at how big they are.
func (c *checker) suits(t, got Type) bool {
	to, from := c.under(t), c.under(got)
	_, isPtr := from.(*Pointer)
	switch basic, _ := to.(*Basic); {
	case to == Voidptr:
		return isPtr || isRawPointer(from) || from == Nil || !known(from)
	case isNumber(to) && isNumber(from):
		switch {
		case to == Char || from == Char:
			return to == from || to == Char && from == U8
		case isFloat(from) || from == Rune:
			return isFloat(from) == isFloat(to)
		}
		return true
	case basic != nil && isPtr:
		return c.suits(t, from.(*Pointer).Elem) // V takes what it refers to
	case isNumber(to):
		if _, o := c.declOf(from); o != nil && o.Kind == EnumObj {
			return false
		}
	}
	if c.assignable(t, got) {
		return true
	}
	p, ok := to.(*Pointer)
	return ok && !isPtr && c.assignable(p.Elem, got)
}

// recorded returns how many uses there are so far.
func (c *checker) recorded() int {
	if c.info == nil {
		return 0
	}
	return len(c.info.uses)
}

// settleFields puts the type that is known after all the values in the uses of the fields of a
// generic struct, which are among those recorded from i on.
func (c *checker) settleFields(o *Object, fields []*syntax.Arg, i int, typ func(*Object) Type) {
	if c.info == nil {
		return
	}
	for _, f := range fields {
		for f.Name != nil && i < len(c.info.uses) {
			u := &c.info.uses[i]
			i++
			if u.Span == f.Name.Span {
				if u.Obj != nil && u.Obj.Owner == o {
					u.Type = typ(u.Obj)
				}
				break
			}
		}
	}
}

// counted gives [..]T the length of the list that x is.
func counted(t Type, x syntax.Expr) Type {
	f, isFixed := t.(*Fixed)
	l, isList := x.(*syntax.ArrayLit)
	if !isFixed || !isList || len(l.Elems) == 0 {
		return t
	}
	n := f.Len
	if n < 0 {
		n = int64(len(l.Elems))
	}
	return &Fixed{Elem: counted(f.Elem, l.Elems[0]), Len: n, By: f.By}
}

// structFields learns the arguments of a generic struct in infer, unless it is nil.
func (c *checker) structFields(x *syntax.StructLit, n *Named, o *Object, infer *inferred) {
	args := typeArgs(o.TypeParams(), n.Args)
	in := c.w.info(o)
	named, spread, placed := false, false, 0
	var other Type // the one that gives the rest
	var rest syntax.Expr
	given := map[string]bool{}
	for i, f := range x.Fields {
		if f.Mut {
			c.givesMut(f)
		}
		switch {
		case f.Spread:
			other = c.gives(f.X, n)
			spread, rest = true, f.X
		case f.Name != nil:
			if name := Plain(f.Name.Name); given[name] {
				c.errorf(f.Name, "duplicate", "field `"+name+"` is given twice")
			} else {
				given[name] = true
			}
			named = true
			got, field := c.fieldValue(f, n, infer, false)
			if got == IntLit && field != nil { // V does not look at the options of a call
				c.inRange(f.X, subst(field.Type, args), toPass)
			}
			if infer != nil && field != nil && field.Owner == o {
				unify(field.Type, got, infer.from)
			}
		case i < len(in.fields) && len(in.embeds) == 0:
			field := in.fields[i]
			ft := subst(field.Type, args)
			c.inPlace = f.X
			got := c.wantedValue(f.X, ft, field, infer)
			c.keepsMethod(f.X, ft, got)
			if !named && o.Lang == "" {
				if infer != nil {
					unify(field.Type, got, infer.from)
				}
				if !c.behind(f.X, ft, got, true) && !c.fixedBehind(f.X, ft, got, field.Name) {
					c.assign(f.X, ft, got, "field `"+field.Name+"`")
				}
				if got == IntLit {
					c.inRange(f.X, ft, toPass)
				}
				c.uncopiedField(f.X, ft)
				c.clonesSlice(f.X, ft, field.Mut)
				c.numberForPointer(f.X, ft, got)
				c.staysInside(f.X, ft, o)
			}
			placed++
		default:
			var ft Type
			if d, ok := o.Node.(*syntax.StructDecl); ok && i < len(d.Fields) {
				ft = subst(c.inOrder(in, d, i), args)
			}
			c.value(f.X, ft)
			placed++
		}
	}
	if spread {
		c.tie(n, other, given)
		c.spreads(rest, other, n, o, given)
	}
	if spread || placed > 0 && len(in.embeds) > 0 {
		return
	}
	if named && placed > 0 {
		c.placedAmongNamed(x, n, in.fields, given)
	}
	if placed > 0 && !named && placed != len(in.fields) && o.Lang == "" {
		c.errorf(x.Fields[min(placed-1, len(in.fields))], "count", "`"+c.fmt(n)+"` has "+count(len(in.fields), "field")+", got "+count(placed, "value"))
	}
	for i, f := range in.fields {
		// The value in the place of a field also gives it, whatever the names of others.
		if given[f.Name] || i < len(x.Fields) && x.Fields[i].Name == nil {
			continue
		}
		if f.HasAttr("required") {
			c.errorf(x.Type, "required", "field `"+f.Name+"` of `"+c.fmt(n)+"` must be given")
		} else if d, ok := f.Node.(*syntax.Field); ok && d.Default == nil {
			c.unfitDefault(x, n, f, args)
			if t := c.zeroless(f.Type); t != nil {
				c.reject(x.Type, "required", "field `"+f.Name+"` of `"+c.fmt(n)+"` must be given: 0 is not a `"+c.fmt(t)+"`")
			}
		} else if ok {
			c.hidesDefault(x, o, f, d.Default)
			c.unfitDefault(x, n, f, args)
		}
	}
	for _, e := range in.embeds {
		if f, _ := c.unfitIn(subst(e, args), 1); f != nil && !given[f.Name] && !given[NameOf(e)] {
			c.unfitInside(x.Type, subst(e, args), "give a value to `"+f.Name+"` here")
		}
	}
	if placed == 0 {
		c.unsetReferences(x, n, o, given)
		if (len(n.Args) > 0 || c.requires(o, nil)) && len(c.tparams) == 0 && !o.Unsure && c.ruled() {
			for _, why := range c.unset(n, o, given, true, nil) {
				c.errorf(x, "required", why)
			}
		}
	}
	c.severalOf(x, o, len(given)+placed)
}

// placedAmongNamed reports the value without a name in x, an n with these fields, that is for one which another value gives by its
// name, or for none: V counts all of them to find out which it is for, and says nothing.
func (c *checker) placedAmongNamed(x *syntax.StructLit, n *Named, fields []*Object, given map[string]bool) {
	if !c.plainlyOrUnsafe() {
		return
	}
	for i, f := range x.Fields {
		switch {
		case f.Name != nil || f.Spread:
			continue
		case i >= len(fields):
			c.errorf(f, "count", "this value has no name, and `"+c.fmt(n)+"` has no field in this place")
		case given[fields[i].Name]:
			c.errorf(f, "duplicate", "this value has no name, so it is for the field `"+fields[i].Name+"`, which is given by its name too")
		default:
			continue
		}
		return
	}
}

// hidesDefault reports the struct x, of o, without the field f if what that has by itself names a function or a module, and a variable has the same
// name here: V takes the variable.
func (c *checker) hidesDefault(x *syntax.StructLit, o, f *Object, by syntax.Expr) {
	if !c.plainlyOrUnsafe() || o.Unit == nil || o.Pkg != c.pkg { // V finds what other modules have
		return
	}
	told := false
	syntax.Walk(by, func(n syntax.Node) bool {
		if told {
			return false
		}
		id, what := (*syntax.Ident)(nil), "function"
		switch n := n.(type) {
		case *syntax.FnLit, *syntax.Lambda:
			return false
		case *syntax.Ident:
			if d := o.Pkg.Lookup(Plain(n.Name)); d != nil && d.Kind == FnObj {
				id = n
			}
		case *syntax.Selector:
			if of, ok := n.X.(*syntax.Ident); ok && slices.ContainsFunc(o.Unit.Imports, func(im Import) bool { return im.Name == of.Name }) {
				id, what = of, "module"
			}
		}
		if id == nil {
			return true
		}
		if v, _ := c.local(Plain(id.Name)); v != nil {
			told = true
			c.rule(x, Error, "redefined", "`"+f.Name+"` has `"+o.Unit.File.Src[by.Pos():by.End()]+"` by itself, and V takes the variable `"+id.Name+"` for the "+what+" here: give the variable another name, or the field its value")
		}
		return true
	})
}

// inOrder returns the type of what comes i-th in a struct, with those that it embeds.
func (c *checker) inOrder(in *typeInfo, d *syntax.StructDecl, i int) Type {
	embeds := 0
	for _, f := range d.Fields[:i] {
		if f.Name == nil {
			embeds++
		}
	}
	switch named := d.Fields[i].Name != nil; {
	case named && i-embeds < len(in.fields):
		return in.fields[i-embeds].Type
	case !named && embeds < len(in.embeds):
		return in.embeds[embeds]
	}
	return nil
}

// wantedValue types what is given for a field, which is of type t, with what is wanted of its
// struct.
func (c *checker) wantedValue(x syntax.Expr, t Type, field *Object, infer *inferred) Type {
	if infer == nil || infer.want == nil || field == nil {
		return c.value(x, t)
	}
	want := subst(field.Type, infer.want)
	got := c.value(x, want)
	infer.fit = infer.fit && c.suits(want, got)
	return got
}

// fieldValue checks `name: value` against a struct, whose arguments may be still to be known. It
// returns the type of the value, and the field. V lets a reference be 0 where the struct is an
// argument, and a number be an alias of another one.
func (c *checker) fieldValue(f *syntax.Arg, n *Named, infer *inferred, arg bool) (Type, *Object) {
	m, found := c.written(n, f.Name.Name, false)
	if found == present && !m.Method {
		c.useMember(f.Name, &m)
		if m.Obj != nil {
			c.checkField(f.Name, n, m.Obj)
			c.oldField(f.Name, n, m.Obj)
		}
		c.filled, c.putIn = f.X, inUnsafe(f.X)
		got := c.wantedValue(f.X, m.Type, m.Obj, infer)
		if !arg {
			c.keepsMethod(f.X, m.Type, got)
		}
		if !arg && (c.behind(f.X, m.Type, got, true) || c.fixedBehind(f.X, m.Type, got, m.Name)) {
			return got, m.Obj
		}
		if !arg && c.lendsOther(f.X, m.Type, got) {
			c.errorf(f.X, "mismatch", "field `"+m.Name+"`: expected `"+c.fmt(m.Type)+"`, not `"+c.fmt(got)+"`: `mut` is part of what it is")
			return got, m.Obj
		}
		if !arg && c.noFunction(nil, f.X, m.Type, got, "field `"+m.Name+"`") {
			return got, m.Obj
		}
		if !arg && c.unsafelyTurns(f.X, m.Type, got, "field `"+m.Name+"`") {
			return got, m.Obj
		}
		_, alias := got.(*Named)
		alias = alias && isNumber(c.under(got)) && isNumber(c.under(m.Type)) && c.assignable(m.Type, got)
		if !arg || !alias && (null(f.X) == "" || !isAddress(c.under(m.Type))) {
			c.assign(f.X, m.Type, got, "field `"+m.Name+"`")
		}
		c.holdsConstant(f.X, m.Obj)
		c.uncopiedField(f.X, m.Type)
		if o := c.w.decl(c.pkg, n); o != nil && !arg { // V does not look at those of a call
			c.staysInside(f.X, m.Type, o)
			c.clonesSlice(f.X, m.Type, m.Obj != nil && m.Obj.Mut)
			if null(f.X) == "" {
				c.numberForPointer(f.X, m.Type, got)
			}
		}
		return got, m.Obj
	}
	c.value(f.X, nil)
	if (found == absent || found == present && m.Method) && !c.memberElsewhere(n, Plain(f.Name.Name)) {
		c.errorf(f.Name, "no-member", "`"+c.fmt(n)+"` has no field `"+f.Name.Name+"`")
	}
	return nil, nil
}

func (c *checker) arrayLit(x *syntax.ArrayLit, want Type) Type {
	if o, ok := want.(*Option); ok {
		want = o.Elem
	} else if r, ok := want.(*Result); ok {
		want = r.Elem
	}
	u := c.base(want)
	elem := elemOf(u)
	if len(x.Elems) == 0 && !x.Fixed && c.holdsNone(u) {
		c.typeless(x)
		return nil
	}
	if n, ok := u.(*Named); ok { // a sum type may hold an array
		if o := c.w.decl(c.pkg, n); o != nil && o.Kind == SumObj {
			for _, v := range c.w.info(o).variants {
				if e := elemOf(c.under(v)); e != nil {
					for _, el := range x.Elems {
						c.value(el, e)
					}
					return nil
				}
			}
		}
	}
	if len(x.Elems) > 0 && isNone(x.Elems[0]) {
		c.mistake(x.Elems[0], "no-type", "an array cannot begin with `none`: write its type, as in `?int(none)`")
	}
	wanted, slice := elem, false
	var first Type
	if wanted == nil && c.casts > 0 {
		c.holdsAny(x)
	}
	for i, e := range x.Elems {
		if wanted == nil {
			c.holdsWhat(e)
			if i == 0 {
				c.whichEnum(e)
			}
		}
		told := c.told()
		want := elem
		if s, ok := e.(*syntax.Unary); ok && s.Op == syntax.Ellipsis {
			if want = nil; elem == IntLit || elem == FloatLit { // the next ones may be of another type
			} else if elem != nil {
				want = &Array{Elem: elem}
			}
			if lit, ok := bare(s.X).(*syntax.ArrayLit); ok && wanted == nil { // the ones before do not tell V
				if c.holdsWhat(lit); len(lit.Elems) > 0 {
					c.whichEnum(lit.Elems[0])
				}
			}
		}
		if wanted == nil {
			c.element = bare(e)
		}
		t := c.value(e, want)
		if want == nil && !c.failed(told) {
			c.refersHeldIn(e)
		}
		failed := c.failed(told)
		c.outlasts(e)
		if _, ok := e.(*syntax.Range); ok { // V says nothing of `[a..b]`, nor what it is
			slice = true
			continue
		}
		if s, ok := e.(*syntax.Unary); ok && s.Op == syntax.Ellipsis { // ...other
			if r, ok := t.(*Result); ok {
				c.mustUnwrap(s.X, r)
				t = r.Elem
			}
			if t == Void {
				c.noValue(s.X)
			}
			if e := elemOf(c.base(t)); wanted == nil && i == 0 {
				elem = e
			} else if known(e) && known(elem) && !(isNumber(c.under(e)) && isNumber(c.under(elem))) &&
				(!c.assignable(elem, e) || isAddress(c.under(e)) != isAddress(c.under(elem)) && identical(deref(e), deref(elem))) {
				c.reject(s, "mismatch", "this array holds `"+c.fmt(settle(elem))+"`, and a `"+c.fmt(t)+"` cannot be spread in it")
			}
			continue
		}
		if r, ok := t.(*Result); ok && wanted != nil && c.assignable(wanted, r.Elem) {
			if c.assignable(wanted, r) || c.lets(wanted, r, "element") {
				c.dropped(e, r)
			} else {
				c.mustUnwrap(e, r)
			}
			t = r.Elem
		} else if ok && wanted == nil {
			if _, held := elem.(*Result); held || i == 0 { // V only warns of a list of results
				c.dropped(bare(e), r)
			} else {
				c.mustUnwrap(e, r)
				t = r.Elem
			}
		}
		if call, ok := e.(*syntax.Call); ok && t == Void && wanted == nil {
			c.errorf(e, "no-value", "`"+calleeName(call)+"()` does not return a value")
			t = nil
		} else if _, ok := bare(e).(*syntax.Unsafe); ok && t == Void {
			c.noValue(e)
			t = nil
		}
		if i == 0 {
			first = t
		} else if t == IntLit && wanted == nil {
			c.inRange(e, elem, toList)
		}
		switch {
		case i > 0 && wanted == nil && want != nil && c.furtherAway(e, want, t, anywhere):
		case c.shorter(e, elem, t), i > 0 && !failed && (c.mixedBranches(e, first) || wanted == nil && c.oddElement(e, elem)):
		case i > 0 && c.lambdaFor(e, elem, "element"), i > 0 && wanted == nil && c.noElement(e, elem, t, false):
		case isA[*syntax.Lambda](bare(e)) && isA[*Fn](c.under(elem)): // it says itself what it lacks
		case i > 0 && (wanted == nil || isFar(first) && identical(wanted, first)) && c.mixesReferences(x.Elems[0], e, first, t):
		case wanted == Voidptr && c.notAddress(e, t), wanted != nil && c.turnsInto(e, wanted, t, "element"):
		case i > 0 && c.besideOption(e, elem, t):
		case wanted != nil:
			c.assign(e, wanted, t, "element")
		case i == 0:
			elem = t
		case elem != nil && t != nil && isAddress(c.under(elem)) != isAddress(c.under(t)) && identical(deref(elem), deref(t)) && (c.referring(e) || c.referring(x.Elems[0])):
		case elem != nil && t != nil && isA[*Pointer](c.under(elem)) && c.interfaceOf(t) != nil && identical(deref(c.under(elem)), t): // V makes the reference
		case c.alien(e, elem, t), c.lone(elem, t):
			c.mistake(e, "mismatch", "this array holds `"+c.fmt(settle(elem))+"`, not `"+c.fmt(settle(t))+"`")
		case isNumber(elem) && isFloat(t) && elem != F64 && (t != FloatLit || !isFloat(elem)):
			elem = t
		case isPointer(elem) && c.isInterface(deref(elem)) && c.assignable(deref(elem), t):
		case (elem == IntLit || elem == FloatLit) && isNumber(t): // the first one tells
		case elem != nil && t != nil && !c.assignable(elem, t):
			p, _ := c.under(elem).(*Pointer)
			number := p != nil && isNumber(c.under(p.Elem)) // `unsafe` would let the other one be given for it
			if !number && c.assignable(t, elem) && c.under(t) != Voidptr && t != Nil && (elem == None || !isOption(t) && t != None) {
				elem = t
			} else {
				c.errorf(e, "mismatch", "this array holds `"+c.fmt(settle(elem))+"`, not `"+c.fmt(settle(t))+"`")
			}
		}
	}
	if wanted != nil && !known(wanted) && known(first) { // what is wanted may depend on it
		wanted, elem = nil, first
	}
	if x.Fixed {
		made := &Fixed{Elem: settle(elem), Len: int64(len(x.Elems))}
		if f, ok := u.(*Fixed); ok && f.Packed {
			made.Packed = identical(f.Elem, made.Elem)
		}
		return made
	}
	if f, ok := u.(*Fixed); wanted != nil || ok && f.Elem == nil {
		return u
	}
	if slice {
		return nil
	}
	return &Array{settle(elem)}
}

// besideOption reports x, an element of type t of a list of options, if it is a value and no
// literal: V only makes an option of the first one.
func (c *checker) besideOption(x syntax.Expr, elem, t Type) bool {
	o, ok := elem.(*Option)
	if (t == IntLit || t == FloatLit) && (len(blocksOf(bare(x))) > 0 || isA[*syntax.Unsafe](x)) { // it is an `int` then
		t = settle(t)
	}
	if !ok || !known(o.Elem) || t == IntLit || t == FloatLit || !identical(o.Elem, t) {
		return false
	}
	switch l := bare(x).(type) {
	case *syntax.Lit:
		return false
	case *syntax.StringLit:
		if len(l.Parts) == 0 {
			return false
		}
	}
	c.mistake(x, "mismatch", "this array holds `"+c.fmt(elem)+"`, not `"+c.fmt(t)+"`: convert it, as in `"+c.fmt(elem)+"("+c.text(x)+")`")
	return true
}

// shorter reports whether x is a `[...]!` of type t that does not fill the type of the list that
// it is in. V accepts it.
func (c *checker) shorter(x syntax.Expr, elem, t Type) bool {
	if lit, ok := x.(*syntax.ArrayLit); !ok || !lit.Fixed {
		return false
	}
	to, ok := c.under(elem).(*Fixed)
	from, ok2 := c.under(t).(*Fixed)
	return ok && ok2 && from.Len < to.Len && c.assignable(to.Elem, from.Elem)
}

func (c *checker) mapLit(x *syntax.MapLit, want Type) Type {
	if x.Orm { // it names the columns of a table, which the query tells
		c.textUses(x.Span)
		c.mute++
		for _, k := range x.Keys {
			c.dynamic(k, func(b *syntax.Binary) { c.value(b.Y, nil) })
		}
		doubt := c.doubt
		c.doubt = false // the parser leaves what is wrong in it for here
		c.filtered(x, filter{apart: true})
		c.doubt = doubt
		c.mute--
		c.noFilter(x)
		return c.library("orm", "QueryData")
	}
	var key, val Type
	inner, _ := unwrap(want) // what an option or a result of a map has
	m, _ := c.base(inner).(*Map)
	if m != nil {
		key, val = m.Key, m.Val
		if val == nil || key == nil { // what a generic function takes: the literal tells
			m = nil
		}
	}
	c.entries(x)
	c.noMap(x, inner)
	for i, other := range x.Spread {
		spread := c.gives(other, want)
		if s, ok := c.base(spread).(*Map); !ok {
			if n := c.nature(spread); n != unclear || spread == IntLit || isOption(spread) && known(spread) {
				c.mistake(other, "mismatch", "only a map can be spread in a map, not `"+c.fmt(settle(spread))+"`")
			}
		} else if i == 0 && m == nil {
			key, val = s.Key, s.Val
			m = s
		} else if m != nil && known(m) && known(s) && (c.cannotMix(other, m.Key, s.Key) || c.cannotMix(other, m.Val, s.Val)) {
			c.reject(other, "mismatch", "a `"+c.fmt(s)+"` cannot be spread in a `"+c.fmt(m)+"`")
		}
	}
	for i := range x.Keys {
		if val == nil && i == 0 {
			c.typeless(x.Vals[i])
		}
		if key == nil && i == 0 {
			c.whichEnum(x.Keys[i])
		}
		kt := c.value(x.Keys[i], key)
		want := val
		if _, isList := x.Vals[i].(*syntax.ArrayLit); isList && m == nil {
			if _, isList := x.Vals[0].(*syntax.ArrayLit); isList {
				want = nil // it need not be as the first one
			}
		}
		if want == nil {
			c.entered = bare(x.Vals[i])
		}
		c.valueOfMap = x.Vals[i]
		vt := c.value(x.Vals[i], want)
		if want == nil {
			c.refersHeldIn(x.Vals[i])
		}
		c.outlasts(x.Vals[i])
		if m != nil && known(m) { // or else what is wanted depends on it
			c.slot(x.Keys[i], key, kt, "key")
			if val != Voidptr || !c.placeless(x.Vals[i], vt) {
				c.slot(x.Vals[i], val, vt, "value")
			}
			continue
		}
		for _, e := range []syntax.Expr{x.Keys[i], x.Vals[i]} {
			if c.isAny(e) && c.plain() && c.left != syntax.Expr(x) {
				c.errorf(e, "mismatch", "V cannot give the map a type: `"+c.text(e)+"` can have several in this branch")
			}
		}
		kt, vt = c.entry(x.Keys[i], kt), c.entry(x.Vals[i], vt)
		if i == 0 { // the first entry tells the types of all
			key, val = settle(kt), settle(vt)
		} else if m == nil {
			if c.isPlain(key) {
				c.slot(x.Keys[i], key, kt, "key")
			}
			if len(c.allEnds([]tail{{x: x.Vals[i]}})) > 2 && c.oddElement(x.Vals[i], val) { // V only looks at the last two branches
			} else if c.isPlain(val) && !c.follows(x.Vals[0], x.Vals[i], val, vt) {
				c.slot(x.Vals[i], val, vt, "value")
			} else if val == Voidptr || val == Nil {
				c.placeless(x.Vals[i], vt)
			}
		}
	}
	if m != nil && (known(m) || len(x.Keys) == 0) {
		return m
	}
	if len(x.Keys) == 0 {
		return nil
	}
	made := &Map{key, val}
	if c.badKey(key) != nil {
		c.hashable(x.Keys[0], made)
	}
	return made
}

// isPlain reports whether the first value of a map, of type t, tells what the others are.
func (c *checker) isPlain(t Type) bool {
	switch u := c.under(t).(type) {
	case *Basic:
		return u != Nil && u != None && u != Void && u != Voidptr
	case *Named:
		return c.w.decl(c.pkg, u) != nil
	}
	return true
}

// entry returns the type that x, of type t, has in a map whose types are not written: V takes no
// result there.
func (c *checker) entry(x syntax.Expr, t Type) Type {
	r, ok := t.(*Result)
	if !ok {
		return t
	}
	if _, isCall := x.(*syntax.Call); isCall {
		c.mustUnwrap(x, r)
	}
	return r.Elem
}

func (c *checker) fnLit(x *syntax.FnLit) Type {
	captures := make([]*Object, len(x.Captures))
	var casts []cast // what is known of the fields of those
	for i, v := range x.Captures {
		o, near := c.local(Plain(v.Name.Name))
		if o == nil {
			if c.needless(v.Name) {
				continue
			}
			if g := c.lookup(Plain(v.Name.Name)); g == nil {
				c.errorf(v.Name, "undefined", "undefined name `"+v.Name.Name+"`")
			}
			continue
		}
		t := o.Type
		if s, ok := c.castOf(o.Name); ok && c.casts > 0 {
			t = s
		}
		c.useAs(v.Name, o, t)
		if !near && !o.Magic {
			c.errorf(v.Name, "capture", "`"+o.Name+"` is not visible in this function: capture it with `fn ["+o.Name+"] (...)`")
		} else if v.Mut && !o.Mut && !o.Magic && c.given == nil && c.raw == nil && !c.followsMut(o) {
			c.errorf(v.Name, "immutable", "`"+o.Name+"` is immutable: declare it with `mut` to capture it as `mut`")
		}
		for _, other := range x.Captures[:i] {
			if other.Name.Name == v.Name.Name && other.Mut == v.Mut {
				c.rule(v.Name, Error, "capture", "`"+o.Name+"` is captured twice")
				break
			} else if other.Name.Name == v.Name.Name {
				c.rule(v.Name, Error, "capture", "`"+o.Name+"` is captured twice, with `mut` and without it")
				break
			}
		}
		c.uncopied(v.Name, t, "captured by value")
		inner := *o
		inner.Type, inner.used, inner.captured = t, false, true
		if isOption(o.Type) && !isOption(t) { // it can still be given none
			inner.Type = o.Type
			k, _ := c.findCast(o.Name)
			casts = append(casts, cast{path: o.Name, t: t, opened: true, plain: k.plain})
		}
		if k, ok := c.findCast(o.Name); ok && k.each { // it can still be asked which of them it is
			inner.Type = o.Type
			casts = append(casts, cast{path: o.Name, t: t, each: true})
		}
		inner.Mut = v.Mut || v.Kind == syntax.KwShared || v.Kind == syntax.KwAtomic ||
			slices.ContainsFunc(captures[:i], func(o *Object) bool { return o != nil && o.Name == inner.Name && o.Mut })
		inner.ref = c.isReference(v.Name)
		inner.lent = o.lent || v.Mut && o.Kind == ParamObj && o.Node == c.self && c.onHeap(t)
		captures[i] = &inner
		casts = append(casts, c.fieldCasts(o.Name)...)
	}
	var own []*syntax.Ident
	for _, id := range x.TypeParams { // it can name what there is around it
		if o := c.lookupQuiet(id.Name); slices.Contains(c.tparams, id.Name) {
			if c.info != nil {
				c.useParam(id)
			}
		} else if o != nil && o.Kind.IsType() {
			c.use(id, o)
		} else {
			own = append(own, id)
		}
	}
	var f *Fn
	c.withParams(x.Span, identNames(own), own, func() {
		s := c.open(x)
		for _, o := range captures {
			if o != nil {
				c.declare(o)
			}
		}
		c.narrow(casts, x.Pos())
		for _, p := range x.Params {
			if p.Name != nil && slices.ContainsFunc(captures, func(o *Object) bool { return o != nil && o.Name == Plain(p.Name.Name) }) {
				c.errorf(p.Name, "redefined", "the closure already captures `"+p.Name.Name+"`")
			}
		}
		e := *c.env
		e.c = nil
		f = e.fnType(x.Params, x.Ret)
		c.nameOnly = true
		c.paramRules(nil, x.Params, true)
		ret := c.params(x.Params, x.Ret)
		c.nameOnly = false
		f.Ret = ret // it can name a parameter: fn (x int) typeof(x)
		s.fn = true // while the types of its parameters can name what is around it
		old, loops, labels := c.fn, c.loops, c.labels
		c.fn, c.loops, c.labels = &fnInfo{name: "fn", ret: ret, main: old == nil || old.main, unsafe: old != nil && old.unsafe, lost: old != nil && old.lost, optional: old != nil && old.optional, within: c.unsafe, never: old != nil && (old.noreturn || old.never)}, 0, nil
		if x.Body != nil && !c.apart(x.Body) {
			c.fn.body = x.Body.Stmts
			c.in(place{direct: true}, func() { c.stmts(x.Body.Stmts) })
			c.missingReturn(syntax.Span{P: int32(x.Pos()), E: int32(x.Pos()) + 2}, x.Body, ret, false)
			c.uncaptured(x, captures)
			c.genericCapture(x, captures)
		}
		c.fn, c.loops, c.labels = old, loops, labels
		c.close(s)
	})
	return f
}

// onHeap reports whether t is a struct that V always makes on the heap.
func (c *checker) onHeap(t Type) bool {
	n, ok := c.under(t).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	return o != nil && o.Kind == StructObj && o.HasAttr("heap")
}

// variable returns the local that x stands for, in a block or not.
func (c *checker) variable(x syntax.Expr) *Object {
	switch x := x.(type) {
	case *syntax.Ident:
		o, _ := c.local(Plain(x.Name))
		return o
	case *syntax.Paren:
		return c.variable(x.X)
	case *syntax.Unsafe:
		if n := len(x.Body.Stmts); n > 0 {
			if s, ok := x.Body.Stmts[n-1].(*syntax.ExprStmt); ok {
				return c.variable(s.X)
			}
		}
	}
	return nil
}

func (c *checker) lambda(x *syntax.Lambda, want Type) Type {
	w, _ := c.base(want).(*Fn)
	other := false // than what the option is for
	if opt, ok := c.base(want).(*Option); ok {
		w, _ = c.base(opt.Elem).(*Fn)
		if other = w != nil && len(x.Params) != len(w.Params); other && len(x.Params) < len(w.Params) && c.plain() { // V lets it have less if it is no option
			c.rule(x, Error, "count", "this lambda takes "+count(len(x.Params), "value")+", and is given "+strconv.Itoa(len(w.Params)))
		}
	}
	if w == nil {
		c.strayLambda(x, want)
	}
	s := c.open(x)
	defer c.close(s)
	f := &Fn{}
	for i, p := range x.Params {
		var is Param
		if w != nil && i < len(w.Params) {
			is.Type, is.Mut = w.Params[i].Type, w.Params[i].Mut
			if p, ok := is.Type.(*TypeParam); ok && !slices.Contains(c.tparams, p.Name) {
				is.Type = nil
			}
		}
		o := c.bind(p.Name, ParamObj, settle(is.Type), p.Mut || is.Mut)
		o.Node = p
		f.Params = append(f.Params, is) // whether it says `mut` or not
	}
	if w != nil && 0 < len(x.Params) && len(x.Params) < len(w.Params) { // V says that, and nothing of what is in it
		c.mute++
		defer func() { c.mute-- }()
	}
	loops, labels := c.loops, c.labels
	defer func() { c.loops, c.labels = loops, labels }()
	c.loops, c.labels = 0, nil
	old, inside := c.fn, c.sorts == syntax.Expr(x) && c.fn != nil
	c.fn = &fnInfo{name: "lambda", main: w == nil || old == nil || old.main, lambda: true, lost: old != nil && old.lost, optional: old != nil && old.optional}
	if w != nil && known(w.Ret) {
		c.fn.ret = w.Ret
	}
	c.fn.gives = w != nil && w.Ret != Void
	if inside {
		c.fn = old
	}
	var ret Type
	if w != nil && known(w.Ret) && w.Ret != Void {
		ret = w.Ret
	}
	if c.arrow = nil; ret == nil {
		c.arrow = unwrapUnsafe(x.Body)
	}
	f.Ret = c.valued(x.Body, ret)
	if w != nil {
		c.fitsLambda(x, w, f.Ret)
	} else {
		c.comparesUnknown(x)
	}
	c.fn = old
	if w != nil && w.Ret == Void {
		f.Ret = Void
	}
	f.Ret = settle(f.Ret)
	if w == nil { // `| a b` begins like one, and V does not say that it is not
		return nil
	}
	if other {
		return w
	}
	return f
}

func (c *checker) builtin(x *syntax.Builtin, want Type) Type {
	var t Type
	if len(x.Args) == 0 {
		name := strings.TrimRight(c.unit.File.Src[x.P:x.E], "() \t")
		c.rule(x, Error, "argument", "`"+name+"` needs something between the parentheses")
	}
	if src := c.unit.File.Src; x.Kind == syntax.KwTypeOf && c.unsafe == 0 && c.typed != syntax.Expr(x) && strings.HasPrefix(src[x.P:], "typeof(") &&
		!strings.HasPrefix(strings.TrimLeft(src[x.E:], " \t"), ".") {
		c.note(syntax.Span{P: x.P, E: x.P + int32(len("typeof"))}, Warning, "typeof", "write `typeof(...).name` for the name of a type, and `x.type_name()` for that of what `x` holds")
	}
	for i, a := range x.Args {
		if x.Kind == syntax.KwOffsetOf && i > 0 {
			c.offsetField(t, a)
			break
		}
		if x.Kind != syntax.KwDump {
			want = nil
		}
		if x.Kind == syntax.KwSizeOf || x.Kind == syntax.KwTypeOf && strings.HasPrefix(strings.TrimPrefix(c.unit.File.Src[x.P:], "$"), "typeof[") {
			c.typed = a
			if ofNothing(a) {
				c.typ(a)
				return U32
			}
		}
		switch x.Kind {
		case syntax.KwSizeOf, syntax.KwIsRefType: // V only wants the type of it
			c.takesMut(a)
		case syntax.KwTypeOf:
			c.typing = a
		}
		judged := c.judged
		if x.Kind == syntax.KwDump {
			c.judged = bare(a)
		}
		v := c.expr(a, want)
		c.judged = judged
		if i == 0 {
			t = v
		}
		switch x.Kind {
		case syntax.KwSizeOf, syntax.KwIsRefType:
			c.measured(x, a)
		case syntax.KwTypeOf, syntax.KwDump:
			if c.typed != a {
				c.notType(a, v)
			}
		}
		if x.Kind == syntax.KwDump {
			c.callsNothing(a, v, nil)
			c.followsHeld(a)
			c.refersHeldIn(a)
		}
		if x.Kind == syntax.KwDump && v == Void && len(c.tparams) == 0 && c.ruled() {
			c.noValue(a)
			return nil
		}
		if x.Kind == syntax.KwDump && v != nil && c.under(v) == Char {
			c.mistake(a, "argument", noChar("dump", c.text(a)))
		}
		if x.Kind == syntax.KwDump && v != nil {
			c.dumpsPrivate(a, v)
		}
	}
	switch x.Kind {
	case syntax.KwSizeOf, syntax.KwOffsetOf:
		return U32
	case syntax.KwIsRefType:
		return Bool
	case syntax.KwTypeOf:
		return String // the name of the type
	case syntax.KwDump, syntax.KwLikely, syntax.KwUnlikely:
		if _, isType := t.(*typeValue); !isType {
			return t
		}
	}
	return nil
}

// offsetField checks the second argument of __offsetof, a field of the type before it.
func (c *checker) offsetField(of Type, x syntax.Expr) {
	id, ok := x.(*syntax.Ident)
	if t, isType := of.(*typeValue); ok && isType {
		m, f := c.find(t.T, Plain(id.Name), false)
		if f == present && m.Obj != nil {
			c.use(id, m.Obj)
		}
		if n, ok := c.under(t.T).(*Named); ok && (f == absent || f == present && m.Method) && known(n) && c.ruled() {
			if o := c.w.decl(c.pkg, n); o != nil && o.Kind == StructObj && o.Lang == "" && !c.memberElsewhere(n, Plain(id.Name)) {
				c.errorf(id, "no-member", "`"+c.fmt(t.T)+"` has no field `"+id.Name+"`")
			}
		}
	}
}

// nullList is the type of `&x`, where x makes a list of a number, as in `&[]int(0)`: a reference to nothing, or to what is there. is
// tells whether x is one of those.
func (c *checker) nullList(x *syntax.Call) (t Type, is bool) {
	list, ok := x.Fn.(*syntax.ArrayType)
	if !ok || list.Len != nil || c.unsafe == 0 || len(x.Args) != 1 {
		return nil, false
	}
	n := x.Args[0].X
	if !isNumeral(n) && !isNumber(c.under(c.typeQuietly(n))) {
		return nil, false
	}
	c.value(n, nil)
	return &Pointer{c.env.typ(x.Fn)}, true
}

func (c *checker) unary(x *syntax.Unary, want Type) Type {
	c.byItself(x.X)
	if c.lambdaAfter(x) {
		return nil
	}
	switch x.Op {
	case syntax.Amp:
		if onlyShort(x.X) {
			c.rule(x, Error, "operand", "`"+c.text(x.X)+"` has no address: it is a value of an enum")
		}
		toOption, told := false, c.told()
		if p, ok := c.under(want).(*Pointer); ok {
			want = p.Elem
			toOption = isOption(c.under(want)) && !c.plainlyOrUnsafe()
		}
		var t Type
		if or, ok := x.X.(*syntax.OrExpr); ok { // &m[key] or { nil }
			c.behindRef = or
			t = c.record(or, c.orExpr(or, want, true))
		} else if q, ok := x.X.(*syntax.PrefixType); ok && q.Op == syntax.Question { // `&? y`
			t = c.exprValued(q, want)
		} else {
			if call, ok := x.X.(*syntax.Call); ok { // &C.stat(p) is a cast
				if id, ok := call.Fn.(*syntax.Ident); ok && id.Name == "map" && len(call.Args) == 1 && !c.silent() { // the map of the runtime
					c.value(call.Args[0].X, nil)
					return nil
				}
				c.typed = call.Fn
				if t, is := c.nullList(call); is {
					return t
				}
				if c.castInPlace(x, call, call.Fn) {
					return nil
				}
			}
			if lit, ok := x.X.(*syntax.StructLit); ok && c.partOf(lit.Type) {
				c.errorf(x, "address", "V makes no reference to a `"+c.text(lit.Type)+"`: keep it in a variable, and take the address of that")
				return nil
			}
			t = c.expr(x.X, want)
		}
		if t == Void {
			c.noValue(x.X)
			return nil
		}
		if v, ok := t.(*typeValue); ok {
			return &typeValue{&Pointer{v.T}}
		}
		if _, ok := t.(*moduleRef); ok || t == nil {
			return nil
		}
		if c.ofLiteral(x, bare(x.X)) {
			return settle(t)
		}
		if n := c.told(); n == told || c.info.diags[n-1].Code != "or" {
			c.addressed(x, t)
		}
		if field := c.optionIn(x.X); field != nil {
			return &Pointer{field}
		}
		if _, ok := bare(x.X).(*syntax.Index); ok && isOption(t) && !c.isReference(x.X) { // of an element, and not of a variable
			return &Pointer{t}
		}
		if in, wrapped := unwrap(t); wrapped && !toOption && !c.isReference(x.X) {
			if isOption(t) { // of a reference to what it has
				return &Option{&Pointer{in}}
			}
			return &Result{&Pointer{in}}
		}
		return &Pointer{settle(t)}
	case syntax.Star:
		told := c.told()
		c.within = x.X
		c.followsHeld(x.X)
		t := c.gives(x.X, nil)
		if p, ok := bare(x.X).(*syntax.Postfix); ok && (p.Op == syntax.Inc || p.Op == syntax.Dec) && c.stepsReference(x, p.X, p.Op) {
			return nil
		}
		if id, ok := bare(x.X).(*syntax.Ident); ok && c.casts > 0 && known(t) && c.plainlyOrUnsafe() {
			to, cast := c.castOf(Plain(id.Name))
			if cast && known(to) && !isAddress(c.under(to)) && !isOption(c.under(to)) && c.followsAlone(id) { // V only takes the `*` where its type is not known
				c.rule(x, Error, "operand", "`"+id.Name+"` is a `"+c.fmt(settle(to))+"` here and not a reference to one: write it without `*`")
				return to
			}
		}
		if p, ok := c.under(t).(*Pointer); ok {
			if to, ok := bare(x.X).(*syntax.Call); ok && len(to.Args) == 1 && isCast(to) && null(to.Args[0].X) != "" && c.plainlyOrUnsafe() {
				c.rule(x, Error, "operand", "there is nothing to follow: this is nil")
			}
			return p.Elem
		}
		if c.under(t) == Voidptr && c.plainlyOrUnsafe() {
			c.rule(x, Error, "operand", "`*` cannot follow a `voidptr`: cast it to a reference first, for example to `&int`")
		} else if t == Nil && c.plainlyOrUnsafe() {
			c.rule(x, Error, "operand", "there is nothing to follow: this is nil")
		}
		if inner, wrapped := unwrap(t); wrapped {
			c.mustUnwrap(x.X, t)
			if p, ok := c.under(inner).(*Pointer); ok {
				return p.Elem
			}
			return nil
		}
		if b, ok := c.under(t).(*Basic); ok && (isNumber(b) || b == String || b == Bool) && !c.isReference(x.X) {
			c.mistake(x, "operand", "`*` needs a pointer, not `"+c.fmt(settle(t))+"`")
		} else if waited(c.under(t)) && !c.isReference(x.X) {
			c.errorf(x, "operand", "`*` needs a pointer, not `"+c.fmt(settle(t))+"`")
		}
		if c.isReference(x.X) {
			return t
		}
		if n, ok := t.(*Named); ok { // an interface holds a reference to what it is cast to
			if _, cast := c.castOf(path(x.X)); cast && !c.isSum(c.whole(x.X)) {
				return n
			}
		}
		if !c.failed(told) {
			c.unpointed(x, t)
		}
		return nil
	case syntax.Power: // **p
		t := c.value(x.X, nil)
		for range 2 {
			p, ok := c.under(t).(*Pointer)
			if !ok {
				return nil
			}
			t = p.Elem
		}
		return t
	case syntax.Not:
		told := c.told()
		t := c.gives(x.X, Bool)
		if c.failed(told) || c.uncalled(x.X, t) {
			return Bool
		}
		if b, ok := c.under(t).(*Basic); ok && b != Bool && b != Nil {
			c.mistake(x, "operand", "`!` needs a `bool`, not `"+c.fmt(settle(t))+"`")
		} else if c.under(deref(t)) != Bool && c.notBool(x.X, t) {
			c.errorf(x, "operand", "`!` needs a `bool`, not `"+c.fmt(settle(t))+"`")
		} else if _, wrapped := unwrap(t); wrapped {
			c.mustUnwrap(x.X, t)
		} else if c.natureOf(x.X, t) > aString {
			c.reject(x, "operand", "`!` needs a `bool`, not `"+c.fmt(t)+"`")
		}
		return Bool
	case syntax.Arrow:
		t := c.gives(x.X, nil)
		if ch, ok := c.base(t).(*Chan); ok {
			return ch.Elem
		}
		if onlyShort(x.X) {
			c.rule(x, Error, "operand", "`<-` receives from a channel, and `"+c.text(x.X)+"` is not one")
		}
		c.received(x, t)
		return nil
	case syntax.Ellipsis:
		return c.value(x.X, want)
	}
	t := c.gives(x.X, want)
	if c.uncalled(x.X, t) {
		return nil
	}
	if u := c.under(t); u == String || u == Bool {
		c.mistake(x, "operand", "`"+x.Op.String()+"` needs a number, not `"+c.fmt(t)+"`")
	}
	if inner, wrapped := unwrap(t); wrapped {
		c.mustUnwrap(x.X, t)
		return inner
	}
	if t == IntLit {
		if x.Op == syntax.Minus {
			c.tooLow(x)
		}
		return t
	}
	if !onlyShort(x.X) && c.negates(x, t) {
		return nil
	}
	return t
}

// binary types an operation.
func (c *checker) binary(x *syntax.Binary, want Type) Type {
	asked := c.asked == x // (a == 1)? is for its operands: it gives none if a is none
	switch x.Op {
	case syntax.AndAnd, syntax.OrOr:
		// In a && b && c each operand sees what the ones before it establish.
		chain := []*syntax.Binary{x}
		for {
			left, ok := chain[len(chain)-1].X.(*syntax.Binary)
			if !ok || left.Op != x.Op {
				break
			}
			chain = append(chain, left)
		}
		slices.Reverse(chain)
		c.mixesAnd(chain)
		last := chain[0].X
		c.operandBool(last, x.Op, asked && last == x.X)
		s := c.open(syntax.Span{P: int32(chain[0].Y.Pos()), E: int32(x.End())})
		for _, b := range chain {
			c.saysMut(last, x.Op == syntax.AndAnd)
			c.narrow(c.casting(last, x.Op == syntax.AndAnd), last.End())
			last = b.Y
			c.operandBool(last, x.Op, asked && b == x)
		}
		c.close(s)
		return Bool
	case syntax.KwIs, syntax.NotIs:
		c.takesMut(x.X)
		t := c.expr(x.X, nil)
		if _, onType := t.(*typeValue); onType {
			if c.plain() {
				c.notType(x.X, t)
			}
			t = nil
		} else if t == Void {
			c.noValue(x.X)
			t = nil
		}
		if isOption(t) {
			c.mustUnwrap(x.X, t)
		}
		c.unlessSum(x.X, t)
		c.asksCopy(x.X, false)
		told := c.told()
		if id, ok := x.Y.(*syntax.Ident); ok && (c.mute > 0 || c.unrolled > 0) { // $for variant in T.variants
			if o, _ := c.local(Plain(id.Name)); o != nil {
				c.expr(id, nil)
				return Bool
			}
		}
		if c.partOf(x.Y) {
			c.errorf(x.Y, "unknown-type", "V does not know `"+c.text(x.Y)+"` here: ask for it while it compiles, as in `$if "+c.text(x.Y)+" is int`")
			return Bool
		}
		c.which = x.Y
		v := c.typ(x.Y)
		c.which = nil
		if p, ok := x.Y.(*syntax.PrefixType); ok && p.Op == syntax.Not { // V takes `is !mod.T` for `is mod.T`
			if _, ok := p.X.(*syntax.Selector); ok {
				v, _ = unwrap(v)
			}
		}
		if v == nil && known(t) {
			if of := c.variantOf(x.Y, c.base(t)); of != nil {
				c.ofAnotherSum(x.Y, of, t)
			}
		}
		if n, ok := c.base(t).(*Named); ok && v != nil {
			c.checkVariant(x.Y, n, v)
			c.farVariant(x.Y, t, v)
			c.cannotBe(x.Y, n, v, false)
		}
		if !c.failed(told) {
			c.holdsOne(x, t, v)
		}
		return Bool
	case syntax.KwIn, syntax.NotIn:
		// An enum value on the left takes its type from the right.
		if isShort(x.X) {
			c.takesRange(x.Y)
			t := c.gives(x.Y, nil)
			switch u := c.base(t).(type) {
			case *Map:
				c.value(x.X, u.Key)
			default:
				if c.value(x.X, elemOf(u)); isOption(t) && known(t) {
					c.mustUnwrap(x.Y, t)
				} else if elemOf(u) == nil && !isA[*syntax.Range](bare(x.Y)) {
					c.lookFor(x, Int, t)
				}
			}
			return Bool
		}
		if c.lambdaBeside(x) {
			return Bool
		}
		lt := c.gives(x.X, nil)
		if _, wrapped := unwrap(c.option(lt)); wrapped { // V does not look for an option, not even among others
			c.mustUnwrap(x.X, lt)
			lt = nil
		}
		if a, isList := x.Y.(*syntax.ArrayLit); isList {
			// Elements may also be types, when the left side is a sum type.
			among := false // among addresses
			for i, e := range a.Elems {
				et := c.expr(e, lt)
				if et == Void {
					c.noValue(e)
					continue
				}
				if among = among || i == 0 && isPointer(c.under(et)) && et != Nil; isPointer(c.under(lt)) && (et == IntLit || among && known(et) && et != Nil && !isAddress(c.under(et))) && c.plainlyOrUnsafe() {
					c.errorf(e, "mismatch", "this is a list of addresses, and `"+c.text(e)+"` is a `"+c.fmt(settle(et))+"`")
					break
				}
				if n, _ := et.(*Named); n != nil && !isA[*Named](lt) && isAddress(c.under(lt)) && identical(lt, c.under(n)) && c.plainlyOrUnsafe() { // type Aa = voidptr
					c.errorf(e, "mismatch", "cannot compare `"+c.fmt(lt)+"` with `"+c.fmt(n)+"` in a list: convert it first")
					break
				}
				if c.fnsIn(e, lt, et) {
					if et == Nil {
						continue
					}
					break
				}
				if _, isType := et.(*typeValue); !isType && (!c.comparable(lt, et) || c.unmixable(lt, et) || isFloat(c.under(lt)) && packed(c.under(et))) {
					c.mistake(e, "mismatch", "cannot compare `"+c.fmt(settle(lt))+"` with `"+c.fmt(settle(et))+"`")
					break // the others are of the same type
				} else if !isType && c.neverIs(x.X, e, lt, et) {
					c.reject(e, "mismatch", "cannot compare `"+c.fmt(settle(lt))+"` with `"+c.fmt(settle(et))+"`")
					break
				} else if et == IntLit {
					c.inRange(e, lt, toList)
				}
			}
			c.record(a, &Array{settle(lt)})
			return Bool
		}
		if isShort(x.Y) {
			c.reject(x.Y, "operand", "`"+x.Op.String()+"` needs a list, a map or a range, not a value of an enum")
			return Bool
		}
		c.takesRange(x.Y)
		rt := c.gives(x.Y, nil)
		if _, wrapped := unwrap(c.option(rt)); wrapped {
			c.mustUnwrap(x.Y, rt)
			return Bool
		}
		var elem Type
		switch u := c.base(rt).(type) {
		case *Array, *Fixed:
			elem = elemOf(u)
		case *Map:
			elem = u.Key
		}
		if _, isMap := c.base(rt).(*Map); isMap && c.byAddress(x.X, elem, lt) {
			return Bool
		}
		if elem != nil && (!c.comparable(lt, elem) || c.isDistinct(elem) && c.unmixable(lt, elem)) {
			c.mistake(x.X, "mismatch", "cannot look for `"+c.fmt(settle(lt))+"` in `"+c.fmt(rt)+"`")
		} else if v := c.variable(x.X); v != nil && v.Refers() && known(elem) && c.isInterface(lt) && !c.isInterface(elem) {
			c.reject(x.X, "mismatch", "V does not look in a list of `"+c.fmt(elem)+"` for a `mut` value of an interface: look for a copy of it")
		} else {
			c.lookFor(x, lt, rt)
		}
		return Bool
	case syntax.Arrow:
		t := c.value(x.X, nil)
		var elem Type
		if ch, ok := c.base(t).(*Chan); ok {
			elem = ch.Elem
		} else {
			c.sends(x.X, t)
		}
		y := x.Y
		or, ok := y.(*syntax.OrExpr)
		u, isRef := y.(*syntax.Unary)
		if isRef = isRef && u.Op == syntax.Amp; isRef { // ch <- &v or { ... }
			or, ok = u.X.(*syntax.OrExpr)
		}
		if ok && !isRef && takesOr(or.X) {
			ok = false
		}
		if ok { // ch <- v or { ... } handles a closed channel
			if _, wrapped := unwrap(c.typeQuietly(or.X)); !wrapped {
				if y = or.X; isRef {
					ref := *u
					ref.X, ref.E = or.X, int32(or.X.End())
					y = &ref
				}
				defer func() {
					s := c.open(or.Body)
					c.magic("err", c.ierror(), or.Body)
					c.blockIn(or.Body, place{value: true})
					c.close(s)
				}()
			}
		}
		if y != x.Y {
			c.sure = y
		}
		c.sent = y
		c.byItself(y)
		got := c.value(y, alone(y, elem))
		if ch, ok := c.base(t).(*Chan); ok && ch.Mut && y == x.Y && isAddress(c.under(got)) && c.safely() {
			if id, ok := partOf(y).(*syntax.Ident); ok {
				c.immutable(id, "send it to who can change it")
			}
		}
		if (got != Nil || !c.besideNil(x, t, got)) && len(c.tparams) == 0 { // V does not look at it in generic code
			if c.notSent(y, elem, got) {
			} else if isAddress(c.under(got)) && c.otherLevel(y, elem, got) {
				c.errorf(y, "mismatch", "value sent: expected `"+c.fmt(elem)+"`, not `"+c.fmt(got)+"`")
			} else {
				if wide := c.under(got); (c.tooWide(elem, got) || isFloat(c.under(elem)) && (wide == I128 || wide == U128)) && c.plainlyOrUnsafe() {
					c.errorf(y, "mismatch", "value sent: expected `"+c.fmt(elem)+"`, not `"+c.fmt(got)+"`")
				} else {
					c.assign(y, elem, got, "value sent")
				}
			}
		}
		return Void
	}
	compare := x.Op >= syntax.Eq && x.Op <= syntax.Ge
	if compare || c.casts > 0 && want != nil && c.holdsOthers(want) { // what is known of `a` counts in `Any(a + 1)`
		want = nil
	}
	c.beside = x
	if want == nil && isShort(x.X) {
		rt := c.gives(x.Y, nil)
		told := c.told()
		lt := c.value(x.X, rt)
		if lt == nil && !c.failed(told) && c.addsEnum(x) {
			return nil
		}
		return c.binaryResult(x, lt, rt, asked)
	}
	c.byItself(x.X)
	lt := c.gives(x.X, want)
	if x.Op == syntax.Shl {
		if arr, ok := c.base(lt).(*Array); ok {
			c.push(x, lt, arr)
			return Void
		}
	}
	return c.binaryWith(x, lt, want, asked)
}

// isShort reports whether x is written as `.value`, for which what is around it has to
// tell the enum.
func isShort(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.EnumVal:
		return true
	case *syntax.Paren:
		return isShort(x.X)
	case *syntax.Binary:
		return x.Op == syntax.Pipe && isShort(x.X)
	case *syntax.If:
		return slices.ContainsFunc(x.Branches, func(b *syntax.IfBranch) bool { return isShortBlock(b.Body) })
	case *syntax.Match:
		return slices.ContainsFunc(x.Branches, func(b *syntax.MatchBranch) bool { return isShortBlock(b.Body) })
	}
	return false
}

func isShortBlock(b *syntax.Block) bool {
	if len(b.Stmts) == 0 {
		return false
	}
	s, ok := b.Stmts[len(b.Stmts)-1].(*syntax.ExprStmt)
	return ok && isShort(s.X)
}

func (c *checker) operandBool(x syntax.Expr, op syntax.Kind, asked bool) {
	c.byItself(x)
	t := c.gives(x, Bool)
	if asked {
		t, _ = unwrap(t)
	}
	if c.uncalled(x, t) {
		return
	}
	if b, ok := c.under(t).(*Basic); ok && b != Bool && b != Nil && b != Void || c.notBool(x, t) {
		c.mistake(x, "operand", "`"+op.String()+"` needs a `bool`, not `"+c.fmt(settle(t))+"`")
	} else if _, wrapped := unwrap(t); wrapped {
		c.mustUnwrap(x, t)
	} else if n := c.natureOf(x, t); n > aString {
		c.reject(x, "operand", "`"+op.String()+"` needs a `bool`, not `"+c.fmt(t)+"`")
	}
}

func (c *checker) binaryWith(x *syntax.Binary, lt, want Type, asked bool) Type {
	w := lt
	if list, ok := lt.(*Array); ok && c.comparesAlone(x, lt) {
		w = nil
		if lit, ok := bare(x.Y).(*syntax.ArrayLit); ok {
			for _, e := range lit.Elems {
				c.wants(e, list.Elem)
			}
		}
	}
	if lt == nil || lt == IntLit || lt == FloatLit {
		w = want
	} else if isNumber(lt) && isNumber(want) && c.under(lt) != c.under(want) { // two of these do not give what is expected
		w = nil
	}
	if isA[*syntax.ArrayLit](bare(x.Y)) && (x.Op == syntax.Eq || x.Op == syntax.Ne) && lt != nil && c.isSum(deref(c.option(lt))) {
		w = nil // it is not one of them without a cast
	}
	if _, ok := bare(x.Y).(*syntax.Match); ok && isNumber(c.under(w)) {
		w = nil // its branches have to agree by themselves
	}
	c.byItself(x.Y)
	rt := c.gives(x.Y, w)
	if want != nil && c.asFlags(x, lt, rt, want) {
		return want
	}
	if v, ok := bare(x.Y).(*syntax.EnumVal); ok && w == nil && rt == nil {
		c.noEnum(v, lt)
	}
	t := c.binaryResult(x, lt, rt, asked)
	c.overflows(x, t)
	return t
}

// binaryResult returns the type of an operation. asked tells that a `?`, a `!` or an `or` is
// for its operands.
func (c *checker) binaryResult(x *syntax.Binary, lt, rt Type, asked bool) Type {
	if c.casts > 0 && (x.Op == syntax.Eq || x.Op == syntax.Ne) {
		if c.comparesCopy(x); c.single && (c.isApart(x.X) && c.isEach(x.Y) || c.isApart(x.Y) && c.isEach(x.X)) {
			return Bool
		}
	}
	if c.casts > 0 && x.Op != syntax.Eq && x.Op != syntax.Ne { // what several types give is looked at for each: see asEach
		if c.isAny(x.X) {
			lt = nil
		}
		if c.isAny(x.Y) {
			rt = nil
		}
	}
	if c.lambdaBeside(x) {
		return nil
	}
	if asked {
		lt, _ = unwrap(lt)
		rt, _ = unwrap(rt)
	}
	if lt == None || rt == None {
		c.withNone(x, lt, rt)
		return Bool
	}
	if (lt == Nil || rt == Nil) && c.besideNil(x, lt, rt) {
		return Bool
	}
	l, left := lt.(*Result)
	r, right := rt.(*Result)
	if left && right { // V compares two variables with one
		c.mustHandle(x.X, l)
		c.mustHandle(x.Y, r)
		lt, rt = l.Elem, r.Elem
	} else if left {
		c.mustUnwrap(x.X, l)
		lt = l.Elem
	} else if right {
		c.mustUnwrap(x.Y, r)
		rt = r.Elem
	}
	if c.farther && !c.unfollowed(x.X, lt, false) {
		c.unfollowed(x.Y, rt, false)
	}
	if x.Op != syntax.Shl && x.Op != syntax.Shr {
		if b, ok := c.under(lt).(*Basic); ok && rt == IntLit && x.Op != syntax.Power && b.ofWidth() {
			c.inRange(x.Y, lt, toConvert)
		} else if b, ok := c.under(rt).(*Basic); ok && lt == IntLit && b.ofWidth() {
			c.inRange(x.X, rt, toConvert)
		}
	}
	if c.packedWithDecimal(x, lt, rt) || c.mixedNumbers(x, lt, rt) {
		if x.Op >= syntax.Eq && x.Op <= syntax.Ge {
			return Bool
		}
		return lt
	}
	if (x.Op == syntax.Eq || x.Op == syntax.Ne) && (lt == IntLit || rt == IntLit) && c.refersToSum(lt, rt) != nil {
		return Bool
	}
	if x.Op >= syntax.Eq && x.Op <= syntax.Ge {
		l, r := isOption(lt), isOption(rt)
		l, r = l || r && c.wasOption(x.X), r || l && c.wasOption(x.Y) // it only matters next to an option
		same := (l && r || lt == nil || rt == nil) && (x.Op == syntax.Eq || x.Op == syntax.Ne)
		if !same && lt != Nil && rt != Nil && len(c.tparams) == 0 {
			for _, o := range []struct {
				x syntax.Expr
				t Type
			}{{x.X, lt}, {x.Y, rt}} {
				if opt, ok := o.t.(*Option); ok && known(opt) {
					c.mistake(o.x, "mismatch", "`"+c.fmt(opt)+"` cannot be compared: unwrap it first, for example with `or {}`")
					return Bool
				}
			}
		}
		if c.unsafe > 0 && x.Op <= syntax.Ne && isZeroValue(x.Y) && c.isReference(x.X) && c.isStruct(lt) {
			return Bool // whether a `mut` parameter refers to something
		}
		if !c.comparable(lt, rt) || c.neverEqual(x, lt, rt) {
			c.mistake(x, "mismatch", "cannot compare `"+c.fmt(settle(lt))+"` with `"+c.fmt(settle(rt))+"`")
		} else if x.Op > syntax.Ne && c.isStruct(deref(c.under(rt))) && c.isStruct(deref(c.under(lt))) && !c.ordered(deref(lt)) {
			c.mistake(x, "mismatch", "`"+c.fmt(deref(lt))+"` does not define `<`")
		} else {
			told := c.told()
			c.numbered(x, lt, rt)
			if c.comparesFn(x, lt, rt) {
				return Bool
			}
			c.compare(x, lt, rt)
			if !c.failed(told) {
				c.addresses(x, lt, rt)
			}
		}
		return Bool
	}
	if c.uncalled(x.X, lt) || c.uncalled(x.Y, rt) {
		return nil
	}
	if x.Op >= syntax.Shl && x.Op <= syntax.UShr {
		if c.optionShifted(x, lt, rt) {
			return nil
		}
		c.operate(x, lt, rt)
	}
	if x.Op == syntax.UShr {
		c.moves(x, lt, rt)
		switch t := c.translated(lt, lt); t {
		case nil:
			return unsignedOf(c.under(lt))
		case Int: // that of C
			return U32
		default:
			return unsignedOf(t)
		}
	}
	if x.Op == syntax.Shl || x.Op == syntax.Shr {
		c.moves(x, lt, rt)
		if lt == IntLit && rt != IntLit {
			return Int
		}
		return lt
	}
	c.moves(x, lt, rt)
	// Operator overloading.
	if c.otherStruct(x, lt, rt) {
		return nil
	}
	_, pl := c.under(lt).(*Pointer)
	_, pr := c.under(rt).(*Pointer)
	for _, t := range []Type{lt, rt} {
		if n, ok := deref(t).(*Named); ok && !((pl || pr) && c.unsafe > 0) {
			if m, ok := c.ownMethod(n, x.Op.String()); ok {
				if f, ok := m.Type.(*Fn); ok && f != nil {
					return f.Ret
				}
				return nil
			}
		}
	}
	for _, o := range []struct {
		x syntax.Expr
		t Type
	}{{x.X, lt}, {x.Y, rt}} {
		if opt, ok := o.t.(*Option); ok && known(opt) {
			c.mistake(o.x, "mismatch", "`"+x.Op.String()+"` cannot be applied to `"+c.fmt(opt)+"`: unwrap it first, for example with `or {}`")
			return nil
		}
		if n, ok := c.under(o.t).(*Named); ok && n.Mod != "C" && n.Mod != "JS" {
			if d := c.w.decl(c.pkg, n); d != nil && (d.Kind == StructObj || d.Kind == SumObj) && d.Lang == "" && d.Pkg != c.w.Builtin {
				m, ok := c.ownMethod(n, x.Op.String())
				if !ok {
					c.mistake(o.x, "mismatch", "`"+c.fmt(o.t)+"` does not define `"+x.Op.String()+"`")
					return nil
				}
				if f, ok := m.Type.(*Fn); ok && f != nil { // of what the alias o.t stands for
					return f.Ret
				}
			}
		}
	}
	if t := c.translated(lt, rt); t != nil {
		return t
	}
	told := c.told()
	c.operands(x, x.Op, lt, rt)
	if !c.failed(told) && c.operate(x, lt, rt) {
		return nil
	}
	if lt == String && rt == nil {
		return String // it must be another one
	}
	return c.promote(x, lt, rt)
}

// promote is the type of an arithmetic operation, by the rules of V.
func (c *checker) promote(x *syntax.Binary, a, b Type) Type {
	if a == nil || b == nil {
		return nil
	}
	if a == Usize { // V computes with a uint then
		a = Uint
	}
	if b == Usize {
		b = Uint
	}
	ua, ub := c.under(a), c.under(b)
	switch pa, pb := isAddress(ua), isAddress(ub); {
	case pa && pb && x.Op == syntax.Minus:
		return Int
	case pb && !pa && x.Op == syntax.Plus && isNumber(ua):
		return b
	case a == IntLit && isParam(b): // 1 / x
		return b
	case pa || identical(a, b) || a == String:
		return a
	case b == String:
		return b
	case !isNumber(ua) || !isNumber(ub):
		return nil
	}
	if t := c.adopt(x.X, a, b, ub); t != nil {
		return t
	}
	if t := c.adopt(x.Y, b, a, ua); t != nil {
		return t
	}
	if t := byWidth(a, ua, ub); t != nil {
		return t
	}
	if isFloat(a) || isFloat(b) { // an alias of a float does not count
		single := func(t Type) bool { return t == F32 || t == FloatLit || !isFloat(c.under(t)) }
		if (a == F32 || b == F32) && single(a) && single(b) {
			return F32
		}
		return F64
	}
	for _, wide := range []Type{U128, I128} {
		if ua != wide && ub != wide {
			continue
		}
		if _, alias := a.(*Named); alias && (ua != U128 && ua != I128 || isFloat(ub)) {
			return a
		}
		return wide
	}
	switch { // another name for a float stays if it is the first one
	case isFloat(ua):
		return a
	case isFloat(ub):
		return ub
	}
	if t := widened(settle(ua), settle(ub)); t != nil {
		return t
	}
	if ranks[settle(ua)] == 0 || ranks[settle(ub)] == 0 { // such as u24
		return nil
	}
	return settle(a)
}

// byWidth is what an operation of integers of the types ua and ub gives, if one of them is named by its width, like u24. The
// name of the first one is a.
func byWidth(a, ua, ub Type) Type {
	x, ok := settle(ua).(*Basic)
	y, isBasic := settle(ub).(*Basic)
	if !ok || !isBasic || !x.ofWidth() && !y.ofWidth() || x.num == float || y.num == float {
		return nil
	}
	plus := func(b *Basic) bool { return b.num != signed && b != Rune } // V takes a rune for an i32
	wide := x
	switch {
	case plus(x) == plus(y) && y.bits <= x.bits, !plus(x) && plus(y) && x.bits > y.bits:
	case plus(x) == plus(y), plus(x) && !plus(y) && y.bits > x.bits:
		wide = y
	default:
		return a // V keeps its name then
	}
	return wide
}

// unsignedOf is the type of `x >>> n` for an x of type t.
func unsignedOf(t Type) Type {
	switch t {
	case I8:
		return U8
	case I16:
		return U16
	case I32, Rune, IntLit:
		return U32
	case Int, I64:
		return U64
	case I128:
		return U128
	case Isize:
		return Usize
	}
	return t
}

// atNames are those that V gives a value to, such as the file where they are written.
var atNames = strings.Fields(`@BACKEND @BUILD_DATE @BUILD_TIME @BUILD_TIMESTAMP @CCOMPILER @COLUMN @DIR @FILE @FILE_LINE @FN @LINE
	@LOCATION @METHOD @MOD @OS @PLATFORM @STRUCT @VCURRENTHASH @VEXE @VEXEROOT @VHASH @VMOD_FILE @VMODHASH @VMODROOT @VROOT`)

func isParam(t Type) bool { _, ok := t.(*TypeParam); return ok }

func isFn(t Type) bool { _, ok := t.(*Fn); return ok }

func isAddress(t Type) bool {
	_, ok := t.(*Pointer)
	return ok || t == Voidptr || t == Byteptr || t == Charptr
}

// adopt is the type of an operation of the constant lit, of type t, with something of the
// type other, which stands for under: it counts as one of those if it fits. It returns nil
// if lit is not a constant that does so.
func (c *checker) adopt(lit syntax.Expr, t, other, under Type) Type {
	if t != IntLit && t != Int || other == IntLit || under == Int {
		return nil
	}
	switch bare(lit).(type) {
	case *syntax.If, *syntax.Match: // their value is an int
		return nil
	}
	n, known := c.constInt(lit)
	kind, bits := numeric(under)
	switch {
	case t == Int && (!known || converts(lit)):
		return nil
	case kind == float:
		return other
	case bits > 16 || under.(*Basic).ofWidth():
	case known && kind == signed && n != n<<(64-bits)>>(64-bits),
		known && kind == unsigned && n>>bits != 0:
		return Int
	}
	return under
}

// converts reports whether something of x is written as a conversion, such as `int(3)`.
func converts(x syntax.Expr) bool {
	found := false
	syntax.Walk(x, func(n syntax.Node) bool {
		found = found || isA[*syntax.Call](n)
		return !found
	})
	return found
}

// constInt returns the value of a number that is written, or that of a constant.
func (c *checker) constInt(x syntax.Expr) (int64, bool) {
	local := false
	syntax.Walk(x, func(n syntax.Node) bool {
		if id, ok := n.(*syntax.Ident); ok && !local {
			o, _ := c.local(Plain(id.Name))
			local = o != nil
		}
		return !local
	})
	if local {
		return 0, false
	}
	outer := c.env.c
	c.env.c = nil
	n, ok := c.evalInt(x, 0)
	c.env.c = outer
	return n, ok
}

// ranks is the order in which V takes one integer for another.
var ranks = map[Type]int{I8: 5, I16: 6, I32: 7, Int: 8, I64: 9, Isize: 10, U8: 11, U16: 12, U32: 13, U64: 14, Uint: 15, U128: 17, Rune: 22}

// widened returns the one of two types of integers that can take the values of the other,
// nil if there is none.
func widened(a, b Type) Type {
	low, high := ranks[a], ranks[b]
	if low > high {
		a, b, low, high = b, a, high, low
	}
	switch {
	case low == 0:
		return nil
	case low >= ranks[U8], low != ranks[I64] && (high <= ranks[Isize] || high == ranks[Rune]):
		return b
	case low == ranks[I64] && (high <= ranks[Isize] || high == ranks[Rune]),
		high == ranks[U8] && low > ranks[I8],
		high == ranks[U16] && low > ranks[I16],
		high == ranks[U32] && low > ranks[Int],
		high == ranks[U64] && low >= ranks[I64],
		high == ranks[Uint] && low >= ranks[Isize]:
		return a
	}
	return nil
}
