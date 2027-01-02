package sema

import (
	"strings"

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

// variantAsType reports x, a variant with a name, where a type is expected.
func (c *checker) variantAsType(x *syntax.Selector) {
	c.rule(x, Error, "type", "`"+c.text(x)+"` is one of the values of `"+c.text(x.X)+"`, not a type: write `"+c.text(x.X)+"`")
}

// unnamed reports x, which asks the type t, declared by o, for a variant with the name name.
func (c *checker) unnamed(x *syntax.Selector, t Type, o *Object, name string) {
	msg := "`" + c.fmt(t) + "` has no variant `" + name + "`"
	if o.Kind == SumObj || o.Kind == AliasObj && c.isSum(t) {
		msg += ", as its variants have no names: convert a value to it, as in `" + c.fmt(t) + "(value)`"
	}
	c.noMember(x, x.Sel, "no-member", msg)
}

// typeParts are the members that V gives to the type parameters of a function.
var typeParts = strings.Fields(`name idx typ unaliased_typ indirections key_type value_type element_type pointee_type payload_type
	variant_types fields methods attributes attrs params return_type variants values`)

// ofValues reports x, the member name of the type t itself, if only the values of t have it. V says
// nothing of most of them, and the C that it writes is wrong.
func (c *checker) ofValues(x *syntax.Selector, t Type, name string) bool {
	if n, ok := t.(*Named); !ok && !isA[*syntax.Ident](x.X) || ok && c.w.decl(c.pkg, n).Kind == EnumObj || c.typing == x {
		return false
	}
	m, f := c.find(t, name, false)
	if f != present || m.Obj != nil && m.Obj.Kind == VariantObj {
		return false
	}
	what := "field"
	if m.Method {
		if _, o := c.declOf(t); m.Obj != nil && o != nil && o.Kind == InterfaceObj {
			return true // V gives a function for it
		}
		what = "method"
	}
	if c.plain() || c.given != nil && c.typed != x {
		c.noMember(x, x.Sel, "no-member", "`"+name+"` is a "+what+" of the values of `"+c.fmt(t)+"`, not of the type: write it after one of them")
	}
	return true
}

// lowered reports whether V gives the field name of a value of type t although it has none: in C, a
// sum type has one for each variant and the number of the one that it is.
func (c *checker) lowered(t Type, name string) bool {
	return (name == "typ" || capitalized(name)) && c.isSum(deref(t))
}

// methodOfList reports x, the method m of a value of type t as a value, if t is a list, a map or so: V only calls those.
func (c *checker) methodOfList(x *syntax.Selector, t Type, m *Member) {
	var what string
	switch deref(t).(type) {
	case *Array, *Fixed:
		what = "a list"
	case *Map:
		what = "a map"
	case *Chan:
		what = "a channel"
	case *Thread:
		what = "a thread"
	default:
		return
	}
	if m.Obj != nil && m.Obj.Pkg != c.w.Builtin || !c.plainlyOrUnsafe() {
		return
	}
	c.errorf(x.Sel, "no-member", "`"+x.Sel.Name+"` is a method of "+what+", which V only calls: write `()` after it")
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

// ofParam reports x if it asks a type parameter, which is t here, for a member of t that V does not find through it: it only has
// the constants and, in a call, the static functions of a type that has no parameters of its own.
func (c *checker) ofParam(x *syntax.Selector, t Type, m *Member, f found, call bool) bool {
	id, ok := x.X.(*syntax.Ident)
	if !ok || c.given == nil || c.given[id.Name] == nil || c.typed == x && !call {
		return false
	}
	name := Plain(x.Sel.Name)
	if f != present {
		if n, ok := t.(*Named); call && ok && (name == "from" || name == "zero") && c.enumOf(n) == nil || call && !ok && !isA[*Basic](t) {
			c.noMember(x, x.Sel, "no-member", "`"+c.fmt(t)+"` has no static function `"+name+"`")
			return true
		}
		return false
	}
	n, _ := t.(*Named)
	narrow := n != nil && len(n.Args) > 0
	isConst := m.Obj != nil && m.Obj.Kind == ConstObj
	switch {
	case isConst && !narrow, !isConst && call && !narrow && (m.Method || m.Obj == nil), m.Obj != nil && m.Obj.Kind == VariantObj:
		return false
	case isConst:
		c.noMember(x, x.Sel, "no-member", "V does not find `"+name+"` through `"+id.Name+"`, as `"+c.fmt(t)+"` has types of its own: write `"+n.Name+"."+name+"`")
	case m.Obj != nil && m.Obj.Kind != FnObj && m.Obj.Kind != MethodObj:
		c.noMember(x, x.Sel, "enum-value", "V does not find the value `"+name+"` of `"+c.fmt(t)+"` through `"+id.Name+"`: write `"+c.fmt(t)+"."+name+"`")
	case m.ofValue():
		if call {
			return false
		}
		c.noMember(x, x.Sel, "no-member", "`"+name+"` is a method of the values of `"+c.fmt(t)+"`, not of the type: write it after one of them")
	case call:
		c.noMember(x, x.Sel, "no-member", "V does not find `"+name+"` through `"+id.Name+"`, as `"+c.fmt(t)+"` has types of its own: write `"+n.Name+"."+name+"()`")
	default:
		c.noMember(x, x.Sel, "no-member", "V only calls the static functions of a type parameter: write `"+c.text(x)+"(...)`")
	}
	return true
}

// noSizeOf says why x, a constant of a type or something else of it, cannot be the size of an array. It is empty if it can.
func (c *checker) noSizeOf(x *syntax.Selector) string {
	if id, ok := x.X.(*syntax.Ident); ok && c.given[id.Name] != nil {
		return "V does not know there what `" + id.Name + "` stands for"
	}
	in := x.X
	ix, narrow := in.(*syntax.Index)
	if narrow {
		in = ix.X
	}
	if !isA[*syntax.Ident](in) || c.silent() || len(c.tparams) > 0 {
		return ""
	}
	t, ok := c.asType(x.X)
	if !ok || !known(t) {
		return ""
	}
	if o := c.constantOfType(x); o != nil {
		if narrow {
			return "V does not find it with the types in between: write `" + c.text(in) + "." + x.Sel.Name + "`"
		}
		return ""
	}
	if n, ok := t.(*Named); !ok || c.constantElsewhere(n, Plain(x.Sel.Name)) {
		return ""
	}
	return "`" + c.fmt(t) + "` has no constant `" + x.Sel.Name + "`"
}
