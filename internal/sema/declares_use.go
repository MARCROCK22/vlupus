package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what the declarations ask of the code that uses them: the types that a literal is
// given, and what the struct of one needs.

// litRules reports a literal x whose type, t, is not complete.
func (c *checker) litRules(x *syntax.StructLit, t Type) {
	if !c.ruled() {
		return
	}
	if len(c.tparams) > 0 { // V leaves generic code for its calls
		return
	}
	switch typ := x.Type.(type) {
	case *syntax.ArrayType:
		c.heldRules(typ, false)
	case *syntax.MapType, *syntax.ChanType:
		c.heldRules(typ, false)
	case *syntax.Ident, *syntax.Selector:
		if n, ok := t.(*Named); ok && len(n.Args) == 0 {
			if o := c.w.decl(c.pkg, n); o != nil && o.Kind == StructObj {
				c.inferred(x, o)
			}
		}
	}
}

// heldRules reports what a list, a map or a channel cannot be made of. deep tells that x is in one.
func (c *checker) heldRules(x syntax.Expr, deep bool) {
	direct := true // it is what the list holds, and not a reference to it
	key := false
	for {
		switch y := x.(type) {
		case *syntax.ArrayType:
			x, direct = y.Elem, true
			continue
		case *syntax.MapType:
			c.heldRules(y.Key, true)
			x, direct, key = y.Val, false, true
			continue
		case *syntax.ChanType:
			if y.Elem == nil || y.Thread {
				return
			}
			if id, ok := y.Elem.(*syntax.Ident); ok && id.Name == "any" {
				c.noAny(id)
			}
			return
		case *syntax.PrefixType:
			if y.X == nil {
				return
			}
			x, direct = y.X, false
			continue
		case *syntax.Ident:
			switch {
			case y.Name == "any":
				c.noAny(y)
				return
			case y.Name == "void" && direct && !key && !deep:
				c.rule(y, Error, "type", "a list cannot hold `void`")
				return
			case looksGeneric(y.Name) && !key && !deep && c.fn != nil: // it has been told
				return
			}
		case *syntax.Selector:
		default:
			return
		}
		break
	}
	n, ok := c.typeWritten(x).(*Named)
	if !ok || len(n.Args) > 0 {
		return
	}
	if o := c.w.decl(c.pkg, n); o != nil && o.Lang == "" && !o.Unsure && (o.Kind == StructObj || o.Kind == InterfaceObj && direct && !deep) && len(o.TypeParams()) > 0 {
		c.needsArgs(x, o)
	}
}

func (c *checker) noAny(id *syntax.Ident) {
	c.rule(id, Error, "type", "`any` cannot be here: use an interface or a sum type")
}

// inferred reports a literal of the struct o whose type parameters nothing in it tells.
func (c *checker) inferred(x *syntax.StructLit, o *Object) {
	params := o.TypeParams()
	if len(params) == 0 || o.Unsure || o.Lang != "" {
		return
	}
	d, ok := o.Node.(*syntax.StructDecl)
	if !ok || slices.ContainsFunc(d.Fields, func(f *syntax.Field) bool { return f.Name == nil }) {
		return
	}
	fields := c.w.info(o).fields
	empty := func(x syntax.Expr, t Type) bool {
		in := x
		if u, ok := x.(*syntax.Unsafe); ok && len(u.Body.Stmts) == 1 {
			if s, ok := u.Body.Stmts[0].(*syntax.ExprStmt); ok {
				in = s.X
			}
		}
		if _, plain := t.(*TypeParam); !plain || !isNothing(in) {
			return false
		}
		c.rule(x, Error, "type-parameter", "`"+in.(*syntax.Lit).Text+"` does not tell what this field holds: write the type, as in `"+o.Name+"[int]{}`")
		return true
	}
	var given []Type
	for i, a := range x.Fields {
		if a.Spread {
			return
		}
		if a.Name == nil {
			if i < len(fields) {
				if empty(a.X, fields[i].Type) {
					return
				}
				given = append(given, fields[i].Type)
			}
			continue
		}
		if at := slices.IndexFunc(fields, func(f *Object) bool { return f.Name == Plain(a.Name.Name) }); at >= 0 {
			if empty(a.X, fields[at].Type) {
				return
			}
			given = append(given, fields[at].Type)
		} else {
			return // it is reported
		}
	}
	for _, p := range params {
		if !slices.ContainsFunc(given, func(t Type) bool { return t == nil || uses(t, p) }) {
			c.rule(x.Type, Error, "type-parameter", "nothing here tells what `"+p+"` is: write it, as in `"+o.Name+"[int]{}`")
			return
		}
	}
}

// genericCall reports a call of the function obj whose type parameters are not right, or not known.
// infer has what the arguments say of them.
func (c *checker) genericCall(x *syntax.Call, obj *Object, infer map[string]Type, miscounted bool) {
	ix, _ := x.Fn.(*syntax.Index)
	if ix == nil && len(infer) == 0 && obj != nil && obj.Kind == FnObj && len(obj.TypeParams()) == 0 || obj == nil || len(c.tparams) > 0 {
		return
	}
	d, ok := obj.Node.(*syntax.FnDecl)
	if !ok || obj.Lang != "" || obj.Unsure || obj.Kind != FnObj && obj.Kind != MethodObj || ix == nil && len(d.TypeParams) == 0 || !c.ruled() {
		return
	}
	name := obj.Name
	if ix != nil {
		if len(d.TypeParams) == 0 || len(receiverArgs(d)) > 0 || len(ix.Args) == 0 { // only lifetimes
			return
		}
		if len(ix.Args) != len(d.TypeParams) {
			c.rule(ix, Error, "type-parameter", "`"+name+"` has "+count(len(d.TypeParams), "type parameter")+", got "+count(len(ix.Args), "type"))
			return
		}
		return
	}
	if miscounted {
		return
	}
	of := receiverIdents(d)
	f := c.w.Signature(obj)
	for _, p := range d.TypeParams {
		if _, told := infer[p.Name]; told || slices.ContainsFunc(of, func(id *syntax.Ident) bool { return id != nil && id.Name == p.Name }) {
			continue
		}
		asked := func(q Param) bool { return q.Type == nil || uses(q.Type, p.Name) }
		told := false // by what another one can be, as in [C Shelf[T], T]: see learn
		for i, l := range c.w.limits(obj) {
			told = told || l != nil && obj.TypeParams()[i] != p.Name && uses(l.by, p.Name)
		}
		if told {
			continue
		}
		if !slices.ContainsFunc(f.Params, asked) || len(x.Args) == 0 && f.Variadic && len(f.Params) == 1 {
			c.rule(x.Fn, Error, "type-parameter", "nothing here tells what `"+p.Name+"` of `"+name+"` is: write it, as in `"+name+"[int]()`")
			return
		}
	}
	first := map[string]int{}
	for i, a := range x.Args {
		if i >= len(f.Params) && !f.Variadic || a.Name != nil || a.Spread {
			return
		}
		want := f.Params[min(i, len(f.Params)-1)].Type
		if want == nil || Known(want) {
			continue
		}
		got := c.info.typeOf(a.X)
		if list, ok := a.X.(*syntax.ArrayLit); ok && len(list.Elems) == 0 {
			c.rule(a, Error, "type-parameter", "`[]` does not tell what it holds: write it, as in `[]int{}`")
			return
		}
		if got == None {
			c.rule(a, Error, "type-parameter", "`none` does not tell what the type of `"+name+"` is")
			return
		}
		p, ok := want.(*TypeParam)
		if !ok {
			continue
		}
		at, before := first[p.Name]
		if !before {
			first[p.Name] = i
			continue
		}
		old := c.info.typeOf(x.Args[at].X)
		switch {
		case old != IntLit && old != FloatLit || !isA[*syntax.Lit](x.Args[at].X): // the types of the others are of no use
		case c.notNumber(got):
			c.rule(x.Args[at], Error, "mismatch", "`"+p.Name+"` of `"+name+"` cannot be both a number and a `"+c.fmt(got)+"`")
			return
		case f.Variadic && old == IntLit && isFloat(got), !f.Variadic && old == FloatLit && isNumber(got) && !isFloat(got) && got != IntLit:
			c.rule(a, Error, "mismatch", "`"+p.Name+"` of `"+name+"` cannot be both an integer and a number with decimals: convert one of them")
			return
		}
	}
}

// paramsOf reports the type parameters that x gives to the generic function o where there are none.
func (c *checker) paramsOf(x *syntax.Index, o *Object) {
	if len(x.Args) != len(o.TypeParams()) && o.Kind == FnObj {
		return
	}
	for _, a := range x.Args {
		if n, ok := c.typeWritten(a).(*Named); ok && len(c.tparams) == 0 && len(n.Args) == 0 && !isA[*syntax.Index](a) && c.ruled() {
			if of := c.w.decl(c.pkg, n); of != nil && of.Kind != InterfaceObj && !of.Unsure && len(of.TypeParams()) > 0 {
				c.needsArgs(a, of)
				continue
			}
		}
	}
}

// givesOther reports `a += b` if the operator of the struct that a is, of type t, which it takes
// twice, returns something else.
func (c *checker) givesOther(s *syntax.AssignStmt, l syntax.Expr, t, rt Type) {
	if s.Op < syntax.PlusAssign || s.Op > syntax.PercentAssign || !c.isStruct(t) || !identical(t, rt) {
		return
	}
	n, ok := t.(*Named)
	if !ok || !known(n) || !c.ruled() {
		return
	}
	op := s.Op - syntax.PlusAssign + syntax.Plus
	if m, ok := c.ownMethod(n, op.String()); ok {
		if f, ok := m.Type.(*Fn); ok && f != nil && known(f.Ret) && !identical(c.under(f.Ret), c.under(n)) {
			c.errorf(l, "mismatch", "`"+op.String()+"` of `"+c.fmt(n)+"` returns `"+c.fmt(f.Ret)+"`: `"+s.Op.String()+"` needs that it returns `"+c.fmt(n)+"`")
		}
	}
}

// notNumber reports whether t is surely nothing that a number can be.
func (c *checker) notNumber(t Type) bool {
	switch u := c.under(t).(type) {
	case *Basic:
		return u == String || u == Bool
	case *Array, *Map, *Fixed:
		return true
	case *Named:
		o := c.w.decl(c.pkg, u)
		return o != nil && (o.Kind == StructObj || o.Kind == EnumObj)
	}
	return false
}

// bareFn notes the function with type parameters that x names without a call nor types. It can only
// be what a call is given, which c.passed knows.
func (c *checker) bareFn(x *syntax.Ident, o *Object) {
	if c.typeArgs != nil && c.typeArgs.X == syntax.Expr(x) || o.Kind != FnObj || o.Unsure || c.doubt || !c.ruled() {
		return
	}
	c.bare = append(c.bare, bareFn{x: x, o: o})
}

type bareFn struct {
	x    *syntax.Ident
	o    *Object
	lost bool // it is given to something that does not say which types it takes
}

// bareMethod reports a method with type parameters of its own that is a value without them.
func (c *checker) bareMethod(x *syntax.Selector, o *Object) {
	if o == nil || len(o.TypeParams()) == 0 || o.Unsure || len(c.tparams) > 0 || !c.ruled() {
		return
	}
	if ofType(o) {
		c.noInstance(x, x)
	} else if d, ok := o.Node.(*syntax.FnDecl); ok && len(d.TypeParams) > 0 && len(receiverArgs(d)) == 0 {
		c.rule(x, Error, "type-parameter", "`"+o.Name+"` has type parameters: say which types it takes, as in `"+o.Name+"[int]`")
	}
}

// ofType reports whether o is a function of a type, as in `fn Foo.new()`.
func ofType(o *Object) bool {
	d, ok := o.Node.(*syntax.FnDecl)
	return ok && o.Kind == FnObj && d.Static != nil
}

// noInstance reports x, a value that is the function of a type that sel names and has type parameters: V does not write it in C.
func (c *checker) noInstance(x syntax.Expr, sel *syntax.Selector) {
	c.rule(x, Error, "type-parameter", "V only calls `"+c.text(sel)+"`, which has type parameters: it is no value")
}

// readsAsValue reports x, a function with the types that it takes that is used as a value, if one of those is a list or a map: V reads
// that one as a value, which it is not if the function is called.
func (c *checker) readsAsValue(x *syntax.Index) {
	for _, a := range x.Args {
		l, isList := a.(*syntax.ArrayType)
		_, isMap := a.(*syntax.MapType)
		if (isList && l.Len == nil || isMap) && c.plainlyOrUnsafe() {
			c.rule(x, Error, "type-parameter", "V reads `"+c.text(a)+"` as a value here, and only as a type where the function is called: call it in another function, or give the type a name")
			return
		}
	}
}

// losesBare looks at those that are an argument of x, which calls f, declared by o if it is not a variable: V only writes one for
// the types of a parameter that depends on those of the function that is called.
func (c *checker) losesBare(x *syntax.Call, f *Fn, o *Object) {
	named := f
	if o != nil && o.Kind != FieldObj && len(o.TypeParams()) > 0 {
		if of := c.w.Signature(o); of != nil && len(of.Params) == len(f.Params) {
			named = of // f has the types that are written in the place of its own
		}
	}
	for i := range c.bare {
		b := &c.bare[i]
		at := slices.IndexFunc(x.Args, func(a *syntax.Arg) bool { return a.X == syntax.Expr(b.x) })
		if at < 0 || len(f.Params) == 0 {
			continue
		}
		ret := c.w.Signature(b.o)
		open := ret != nil && has(ret.Ret, isParam)
		at = min(at, len(f.Params)-1)
		switch p := f.Params[at].Type; {
		case o != nil && o.Pkg == c.w.Builtin && o.Kind == MethodObj:
			b.lost = open && o.Name == "map"
		case has(named.Params[at].Type, isParam):
			b.lost = len(c.tparams) > 0 || open && len(x.Args) == 1 && !isA[*syntax.Index](x.Fn)
		default:
			held, _ := unwrap(p)
			b.lost = isA[*Fn](c.under(held)) || isAddress(c.under(p))
		}
	}
}

// passed forgets those that are what a call is given.
func (c *checker) passed(x *syntax.Call) {
	if id, ok := x.Fn.(*syntax.Ident); ok && len(c.tparams) > 0 {
		if o := c.lookupQuiet(Plain(id.Name)); o != nil && o.Kind == FnObj && o.Lang == "" && o.Pkg == c.pkg && len(o.TypeParams()) == 0 {
			return // V does not see which ones they are in a function that has type parameters too
		}
	}
	c.bare = slices.DeleteFunc(c.bare, func(b bareFn) bool {
		return !b.lost && slices.ContainsFunc(x.Args, func(a *syntax.Arg) bool { return a.X == syntax.Expr(b.x) })
	})
}

// bareFns reports those that are left.
func (c *checker) bareFns() {
	for _, b := range c.bare {
		c.rule(b.x, Error, "type-parameter", "`"+b.o.Name+"` has type parameters: say which types it takes, as in `"+b.o.Name+"[int]`")
	}
	c.bare = c.bare[:0]
}

// noTypeArgs reports the types that are given to a function without type parameters.
func (c *checker) noTypeArgs(x *syntax.Index, o *Object) {
	if o == nil || len(x.Args) == 0 || o.Lang != "" || o.Unsure || len(c.tparams) > 0 || !c.ruled() {
		return
	}
	d, ok := o.Node.(*syntax.FnDecl)
	if !ok || len(d.TypeParams) > 0 || d.Receiver != nil && len(receiverArgs(d)) > 0 {
		return
	}
	c.rule(x, Error, "type-parameter", "`"+o.Name+"` has no type parameters")
}

// optionFor reports the options in args, the types that a generic function is called for. V takes them only
// if they are of a type parameter.
func (c *checker) optionFor(args []syntax.Expr) {
	for _, a := range args {
		p, ok := a.(*syntax.PrefixType)
		if !ok || p.Op != syntax.Question && p.Op != syntax.Not || p.X == nil || isA[*syntax.FnType](p.X) {
			continue
		}
		if id, ok := p.X.(*syntax.Ident); ok && slices.Contains(c.tparams, id.Name) {
			continue
		}
		of := c.text(p.X)
		c.rule(p, Error, "type", "V takes no option or result as the type that a function is for: write `"+of+"`, and the `"+p.Op.String()+"` where the function takes or gives it")
	}
}
