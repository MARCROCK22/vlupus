package sema

import (
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of the variants of a sum type that have a name, as `Shape.Circle(2)`,
// and of what is asked of a type as if it had them.

// payload reports x, the variant m of a sum type, if it is not given what it holds, or is given
// something and holds nothing.
func (c *checker) payload(x *syntax.Selector, m *Member, call bool) {
	if !c.ruled() || c.typed == x || call == (m.Obj.Type != Void) {
		return
	}
	name := c.unit.File.Src[x.Pos():x.End()]
	if call {
		c.errorf(x, "count", "`"+name+"` holds nothing: write it without the parentheses")
	} else if t := m.Obj.Type; t != nil {
		c.errorf(x, "count", "`"+name+"` has to hold a `"+c.fmt(t)+"`: give it, as in `"+name+"(value)`")
	}
}

// unnamed reports x, which asks the type t, declared by o, for a variant with the name name.
func (c *checker) unnamed(x *syntax.Selector, t Type, o *Object, name string) {
	msg := "`" + c.fmt(t) + "` has no variant `" + name + "`"
	if o.Kind == SumObj || o.Kind == AliasObj && c.isSum(t) {
		msg += ", as its variants have no names: convert a value to it, as in `" + c.fmt(t) + "(value)`"
	}
	c.noMember(x, x.Sel, "no-member", msg)
}

// lowered reports whether V gives the field name of a value of type t although it has none: in C, a
// sum type has one for each variant and the number of the one that it is.
func (c *checker) lowered(t Type, name string) bool {
	return (name == "typ" || capitalized(name)) && c.isSum(deref(t))
}

// methodOfSum reports x, the method name of a value of type t, if t is a sum type: V only finds it
// to call it.
func (c *checker) methodOfSum(x *syntax.Selector, t Type, name string) {
	if n, ok := deref(t).(*Named); ok && c.isSum(n) && known(n) && c.ruled() && len(c.tparams) == 0 {
		if _, own := c.ownMethod(n, name); own && c.isAlias(n) {
			return
		}
		c.errorf(x.Sel, "no-member", "a method of a sum type can only be called: write `"+name+"(...)`, or a function that calls it")
	}
}

// notCallable reports x, of type t, which is called and is no function.
func (c *checker) notCallable(x syntax.Expr, t Type) {
	if isA[*syntax.ArrayLit](x) || isA[*syntax.MapLit](x) || isA[*syntax.StructLit](x) {
		c.rule(x, Error, "not-callable", "`"+c.fmt(settle(t))+"` is not a function")
		return
	}
	if len(c.tparams) > 0 || !c.ruled() {
		return
	}
	if n, ok := c.base(t).(*Named); ok {
		if o := c.w.decl(c.pkg, n); o == nil || o.Lang != "" || o.Unsure {
			return
		}
	}
	if id, ok := x.(*syntax.Ident); ok {
		if c.pkg.Function(Plain(id.Name)) != nil {
			return
		}
		if o, _ := c.local(Plain(id.Name)); o == nil && c.pkg.Lookup(Plain(id.Name)) == nil {
			return
		}
	}
	c.errorf(x, "not-callable", "`"+c.fmt(settle(t))+"` is not a function")
}

// unlabeled reports x, which asks a value of type t which type it is: only the ones that can be of several know it.
func (c *checker) unlabeled(x *syntax.Selector, t Type) {
	t = deref(settle(t))
	if !known(t) || c.isSum(t) {
		return
	}
	switch u := c.base(t).(type) {
	case *TypeParam:
		return
	case *Named:
		if o := c.w.decl(c.pkg, u); o == nil || o.Lang != "" || o.Unsure || o.Kind == InterfaceObj || o.Kind == SumObj {
			return
		}
	}
	of := "typeof(" + c.text(x.X) + ")"
	use := of + ".name"
	if x.Sel.Name == "type_idx" {
		use = of + ".idx"
	}
	c.errorf(x.Sel, "no-member", "only sum types and interfaces have a method `"+x.Sel.Name+"`, and this is always `"+c.fmt(t)+"`: use `"+use+"`")
}
