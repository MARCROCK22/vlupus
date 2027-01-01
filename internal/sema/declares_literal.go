package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what a literal of a struct has to give, and what it can take the rest from.

// cannotMake reports a literal x of what has no values by itself.
func (c *checker) cannotMake(x *syntax.StructLit, t Type, o *Object) {
	if x.Type == nil || len(c.tparams) > 0 || o.Unsure || !c.ruled() {
		return
	}
	switch o.Kind {
	case StructObj:
		if c.isSchema(o) {
			c.errorf(x, "literal", "`"+c.fmt(t)+"` only describes an attribute, as in `@["+c.fmt(t)+"]`: it has no values")
		}
	case InterfaceObj:
		c.errorf(x, "literal", "`"+c.fmt(t)+"` is an interface: give a value of a type that implements it, as `"+c.fmt(t)+"(value)`")
	case EnumObj:
		if len(x.Fields) == 0 && c.unit.File.Translated {
			return
		}
		c.errorf(x, "literal", "`"+c.fmt(t)+"` is an enum: give one of its values, as `"+c.fmt(t)+".value`")
	}
}

// noEmpty reports a literal x of t if it is a basic type, as in `int{}`: V only makes one of them after an `&`.
func (c *checker) noEmpty(x *syntax.StructLit, t Type) {
	b, ok := t.(*Basic)
	id, named := x.Type.(*syntax.Ident)
	if !ok || !named || b == String || slices.Contains(c.tparams, id.Name) || strings.HasSuffix(strings.TrimRight(c.unit.File.Src[:x.Pos()], " "), "&") {
		return
	}
	zero := "0"
	switch {
	case isFloat(b):
		zero = "0.0"
	case b == Bool:
		zero = "false"
	case !isNumber(b):
		zero = "unsafe { nil }"
	}
	c.rule(x, Error, "literal", "`"+c.fmt(t)+"` is not a struct, and has no literal with braces: write `"+zero+"`")
}

// noFnLit reports a literal x of t, which is a function type.
func (c *checker) noFnLit(x *syntax.StructLit, t Type) {
	if x.Type != nil && len(c.tparams) == 0 && c.ruled() {
		c.errorf(x, "literal", "`"+c.fmt(t)+"` is a function type: give a function, as in `fn () { ... }`")
	}
}

// spreads checks x, of type from, which gives a literal of the struct n, declared by o, the fields
// that are not in given.
func (c *checker) spreads(x syntax.Expr, from Type, n *Named, o *Object, given map[string]bool) {
	if !known(from) || len(c.tparams) > 0 || o.Unsure || !c.ruled() {
		return
	}
	src, _ := c.under(deref(c.under(from))).(*Named)
	var so *Object
	if src != nil {
		if so = c.w.decl(c.pkg, src); so == nil || so.Unsure {
			return
		}
	}
	if so == nil || so.Kind != StructObj {
		c.errorf(x, "mismatch", "`...` takes the fields of a struct, and `"+c.fmt(settle(from))+"` is not one")
		return
	}
	if so == o && len(n.Args) == 0 || len(n.Args) < len(o.TypeParams()) || len(src.Args) < len(so.TypeParams()) {
		return
	}
	in, has := c.w.info(o), c.w.info(so)
	args, hasArgs := typeArgs(o.TypeParams(), n.Args), typeArgs(so.TypeParams(), src.Args)
	lacks := func(why string) {
		c.errorf(x, "mismatch", "a `"+c.fmt(settle(from))+"` cannot give the rest of `"+c.fmt(n)+"`: "+why)
	}
	for _, f := range in.fields {
		if given[f.Name] {
			continue
		}
		i := slices.IndexFunc(has.fields, func(g *Object) bool { return g.Name == f.Name })
		if i < 0 {
			if f.Name == "" {
				return
			}
			lacks("it has no field `" + f.Name + "`")
			return
		}
		want, got := subst(f.Type, args), subst(has.fields[i].Type, hasArgs)
		if c.apartTypes(want, got) {
			lacks("its field `" + f.Name + "` is a `" + c.fmt(got) + "`, not a `" + c.fmt(want) + "`")
			return
		}
	}
	for _, e := range in.embeds {
		e = subst(e, args)
		name := embeddedName(e)
		if name == "" || given[name] || slices.ContainsFunc(has.embeds, func(t Type) bool { return embeddedName(t) == name }) ||
			slices.ContainsFunc(has.fields, func(g *Object) bool { return g.Name == name }) {
			continue
		}
		if c.w.givesAny(c.pkg, e, given) { // it may be all that there is in it
			continue
		}
		lacks("it does not embed `" + c.fmt(e) + "`")
		return
	}
}

// embeddedName is the name that a literal gives an embedded struct by.
func embeddedName(t Type) string {
	if n, ok := deref(t).(*Named); ok {
		return n.Name
	}
	return ""
}

// apartTypes reports whether no value of one of two types can be one of the other. V does not look
// at how big numbers are there.
func (c *checker) apartTypes(a, b Type) bool {
	if !known(a) || !known(b) {
		return false
	}
	a, b = c.under(a), c.under(b)
	if identical(a, b) || isPointer(a) || isPointer(b) || a == Voidptr || b == Voidptr {
		return false
	}
	if isNumber(a) && isNumber(b) {
		return isFloat(a) != isFloat(b)
	}
	switch a.(type) {
	case *Array, *Fixed:
		return !isList(b)
	case *Map:
		_, same := b.(*Map)
		return !same
	case *Fn:
		_, same := b.(*Fn)
		return !same
	case *Option:
		_, same := b.(*Option)
		return !same
	case *Named, *Basic:
		switch b.(type) {
		case *Named, *Basic, *Array, *Fixed, *Map, *Fn, *Option:
			return true
		}
	}
	return false
}

// requires reports whether a struct, or one that is inside of it, has a field that has to be given.
func (c *checker) requires(o *Object, inside []*Object) bool {
	in := c.w.info(o)
	switch in.requires.Load() {
	case 1:
		return false
	case 2:
		return true
	}
	if slices.Contains(inside, o) || len(inside) > 15 {
		return false
	}
	inside = append(slices.Clip(inside), o)
	yes := slices.ContainsFunc(in.fields, func(f *Object) bool { return f.HasAttr("required") })
	for _, f := range in.fields {
		if d, ok := f.Node.(*syntax.Field); yes || ok && d.Default != nil {
			continue
		}
		_, at := c.structNamed(f.Type)
		yes = at != nil && c.requires(at, inside)
	}
	for _, e := range in.embeds {
		_, at := c.structNamed(e)
		yes = yes || at != nil && c.requires(at, inside)
	}
	if yes {
		in.requires.Store(2)
	} else if len(inside) == 1 {
		in.requires.Store(1)
	}
	return yes
}

// structNamed returns the struct that t is by value.
func (c *checker) structNamed(t Type) (*Named, *Object) {
	if n, ok := c.under(t).(*Named); ok {
		if o := c.w.decl(c.pkg, n); o != nil && o.Kind == StructObj && !o.Unsure {
			return n, o
		}
	}
	return nil, nil
}

// unset returns what a literal of the struct n has to give and does not: given are the names of what it
// does. The fields of n itself are not there if inner is set.
func (c *checker) unset(n *Named, o *Object, given map[string]bool, inner bool, inside []*Object) []string {
	if slices.Contains(inside, o) || len(inside) > 15 || len(n.Args) < len(o.TypeParams()) || len(n.Args) == 0 && !c.requires(o, nil) {
		return nil
	}
	inside = append(slices.Clip(inside), o)
	var out []string
	in, args := c.w.info(o), typeArgs(o.TypeParams(), n.Args)
	for _, f := range in.fields {
		if given[f.Name] {
			continue
		}
		if f.HasAttr("required") {
			if !inner {
				out = append(out, "field `"+f.Name+"` of `"+c.fmt(n)+"` must be given")
			}
			continue
		}
		if d, ok := f.Node.(*syntax.Field); !ok || d.Default != nil {
			continue
		}
		if in, io := c.structNamed(subst(f.Type, args)); io != nil && len(c.unset(in, io, nil, false, inside)) > 0 {
			out = append(out, "field `"+f.Name+"` of `"+c.fmt(n)+"` must be given: a `"+c.fmt(in)+"` has fields that are required")
		}
	}
	for _, e := range in.embeds {
		in, io := c.structNamed(subst(e, args))
		if io == nil || given[in.Name] {
			continue
		}
		out = append(out, c.unset(in, io, given, false, inside)...)
	}
	return out
}

// leftOut reports the fields that the last parameters of a function have to be given, when a call
// of it gives pos values, and then some fields by their names if options is set.
func (c *checker) leftOut(x *syntax.Call, f *Fn, pos int, options *Named) {
	if pos >= len(f.Params) || f.Variadic || len(c.tparams) > 0 || !c.ruled() {
		return
	}
	if options != nil {
		n, o := c.structNamed(options)
		if o == nil || !c.requires(o, nil) {
			return
		}
		given := map[string]bool{}
		var at syntax.Node
		for _, a := range x.Args {
			if a.Spread {
				return
			}
			if a.Name != nil {
				if at == nil {
					at = a
				}
				given[Plain(a.Name.Name)] = true
			}
		}
		for _, why := range c.unset(n, o, given, false, nil) {
			c.errorf(at, "required", why)
		}
		return
	}
	for _, p := range f.Params[pos:] {
		n, o := c.structNamed(deref(p.Type))
		if o == nil || !o.HasAttr("params") || !c.requires(o, nil) {
			continue
		}
		for _, why := range c.unset(n, o, nil, false, nil) {
			c.errorf(x, "required", "`"+calleeName(x)+"` needs more: "+why)
		}
	}
}

func isPointer(t Type) bool { _, ok := t.(*Pointer); return ok }

// severalValues reports x, which gives the values of t where one is needed.
func (c *checker) severalValues(x syntax.Expr, t *Tuple) {
	if len(c.tparams) == 0 && len(t.Elems) > 1 && c.ruled() {
		c.errorf(x, "count", "this gives "+count(len(t.Elems), "value")+", and only one is expected: take them first, as in `a, b := f()`")
	}
}
