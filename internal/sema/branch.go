package sema

import (
	"maps"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file tells what the type parameters of a function can be in each branch of a $if or a
// $match that asks for it.

// typeTest is a test about a type parameter: that it is one of some types, or none of them.
type typeTest struct {
	param  string // "" if it is about something else
	types  []Type
	groups []string // such as int, for $int
	not    bool
}

// typeCond is the condition of a $if: some alternatives, with several tests that must hold at
// once each.
type typeCond struct {
	any [][]typeTest
	// params are the type parameters that it names, and vague tells that what it asks for them
	// is not known.
	params []string
	vague  bool
}

func (t *typeCond) name(param string) {
	if !slices.Contains(t.params, param) {
		t.params = append(t.params, param)
	}
}

// paramOf returns the type parameter that x is, or that is the type of the variable x.
func (c *checker) paramOf(x syntax.Expr) string {
	id, ok := x.(*syntax.Ident)
	if !ok {
		return ""
	}
	if slices.Contains(c.tparams, id.Name) {
		return id.Name
	}
	if o, _ := c.local(Plain(id.Name)); o != nil {
		if p, ok := o.Type.(*TypeParam); ok {
			return p.Name
		}
	}
	return ""
}

// typeCondOf reads the condition of a $if.
func (c *checker) typeCondOf(x syntax.Expr) (out typeCond) {
	c.paramsIn(x, &out)
	for _, any := range operandsOf(x, syntax.OrOr) {
		var all []typeTest
		for _, x := range operandsOf(any, syntax.AndAnd) {
			t, ok := c.typeTest(bare(x))
			out.vague = out.vague || !ok
			all = append(all, t)
		}
		out.any = append(out.any, all)
	}
	return out
}

// paramsIn adds to out the type parameters that x names.
func (c *checker) paramsIn(x syntax.Expr, out *typeCond) {
	syntax.Walk(x, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Selector: // the name of a member is not that of a type
			c.paramsIn(n.X, out)
			return false
		case *syntax.Ident:
			if slices.Contains(c.tparams, n.Name) {
				out.name(n.Name)
			}
		case *syntax.Binary:
			if asksType(n.Op) {
				if p := c.paramOf(n.X); p != "" {
					out.name(p)
				}
			}
		}
		return true
	})
}

func asksType(op syntax.Kind) bool {
	return op == syntax.KwIs || op == syntax.NotIs || op == syntax.KwIn || op == syntax.NotIn
}

// operandsOf returns the operands of a chain of op, x itself if it is not one.
func operandsOf(x syntax.Expr, op syntax.Kind) []syntax.Expr {
	if b, ok := x.(*syntax.Binary); ok && b.Op == op {
		return append(operandsOf(b.X, op), operandsOf(b.Y, op)...)
	}
	return []syntax.Expr{x}
}

// typeTest reads one of the tests of a $if. The answer is false if it asks for a type parameter
// in another way.
func (c *checker) typeTest(x syntax.Expr) (typeTest, bool) {
	var in typeCond
	c.paramsIn(x, &in)
	b, ok := x.(*syntax.Binary)
	if len(in.params) == 0 || !ok || !asksType(b.Op) || strings.ContainsAny(c.text(x), "()") {
		return typeTest{}, len(in.params) == 0
	}
	t := typeTest{param: c.paramOf(b.X), not: b.Op == syntax.NotIs || b.Op == syntax.NotIn}
	list := []syntax.Expr{b.Y}
	if b.Op == syntax.KwIn || b.Op == syntax.NotIn {
		a, ok := b.Y.(*syntax.ArrayLit)
		if !ok {
			return typeTest{}, false
		}
		list = a.Elems
	}
	ok = c.typesIn(list, &t) && t.param != ""
	return t, ok
}

// typesIn adds to t the types of a list, false if there is something else in it.
func (c *checker) typesIn(list []syntax.Expr, t *typeTest) bool {
	by := *c.env
	by.c = nil
	for _, x := range list {
		if g, ok := x.(*syntax.ComptimeType); ok && len(g.Args) == 0 {
			t.groups = append(t.groups, g.Name.Name)
		} else if is := by.typ(x); is != nil {
			t.types = append(t.types, is)
		} else {
			return false
		}
	}
	return true
}

// matchCond is what a branch of a $match asks for: that its subject is one of some types.
func (c *checker) matchCond(x *syntax.Match, b *syntax.MatchBranch) (out typeCond) {
	t := typeTest{param: c.paramOf(x.Subject)}
	c.paramsIn(x.Subject, &out)
	if t.param != "" {
		out.name(t.param)
		out.vague = !c.typesIn(b.Conds, &t)
	} else {
		out.vague = true
	}
	out.any = [][]typeTest{{t}}
	return out
}

// branchLimits returns what the type parameters can be in the branch of a $if for a condition, and
// in those after it, where left says what they can be if the ones before are false.
func (c *checker) branchLimits(cond syntax.Expr, left map[string]*limit) (in, rest map[string]*limit) {
	if cond == nil {
		return left, nil
	}
	t := c.typeCondOf(cond)
	c.raw.conds = append(c.raw.conds, t)
	return c.whatIf(t, left)
}

// inBranch calls f, which reads the branch b of a $if or a $match, where the type parameters can
// be what limits say. Nobody looks at what they are used for if it is nil.
func (c *checker) inBranch(b syntax.Node, limits map[string]*limit, f func()) {
	old, lax := c.limits, c.lax
	if limits == nil || lax {
		c.lax = true
	} else {
		c.limits, c.raw.limits[b] = limits, limits
	}
	s := c.open(b)
	f()
	c.close(s)
	c.limits, c.lax = old, lax
}

// whatIf returns what the type parameters that can be what limits say can be where t is true, and
// where it is false. They are nil where nobody looks.
func (c *checker) whatIf(t typeCond, limits map[string]*limit) (then, rest map[string]*limit) {
	params := slices.DeleteFunc(slices.Clone(t.params), func(p string) bool { return limits[p] == nil })
	if limits == nil || len(params) == 0 {
		return limits, limits
	}
	if len(params) > 1 || t.vague || limits[params[0]].endless {
		return nil, nil
	}
	p := params[0]
	l := limits[p]
	in := func(list []Type, t Type) bool {
		return slices.ContainsFunc(list, func(o Type) bool { return same(o, t) })
	}
	var types []Type
	for _, all := range t.any {
		var both []Type
		for i, one := range all {
			is, ok := c.those(l, one)
			if !ok {
				return nil, nil
			}
			if i == 0 {
				both = is
			} else {
				both = slices.DeleteFunc(slices.Clone(both), func(t Type) bool { return !in(is, t) })
			}
		}
		for _, t := range both {
			if !in(types, t) {
				types = append(types, t)
			}
		}
	}
	set := func(types []Type) map[string]*limit {
		if len(types) == 0 {
			return nil
		}
		out := maps.Clone(limits)
		out[p] = l.only(types)
		return out
	}
	if l.face != nil {
		return set(types), limits
	}
	return set(types), set(slices.DeleteFunc(slices.Clone(l.types), func(t Type) bool { return in(types, t) }))
}

// those returns the types of l for which t is true, false if they are not known.
func (c *checker) those(l *limit, t typeTest) ([]Type, bool) {
	switch {
	case t.param == "":
		return l.types, l.face == nil
	case l.face != nil:
		return t.types, !t.not && len(t.groups) == 0
	}
	var out []Type
	has := func(list []Type, t Type) bool {
		return slices.ContainsFunc(list, func(o Type) bool { return same(o, t) })
	}
	for _, v := range l.types {
		_, face := c.iface(v)
		several := face != nil || l.kin(v)
		if several && len(t.groups) > 0 {
			return nil, false
		}
		if (has(t.types, v) || slices.ContainsFunc(t.groups, func(g string) bool { return c.inGroup(v, g) })) != t.not {
			out = append(out, v)
		}
		if several && !t.not {
			for _, n := range t.types {
				if !same(n, v) && c.includes(l, v, n) && !has(out, n) {
					out = append(out, n)
				}
			}
		}
	}
	return out, true
}

// inGroup reports whether t is one of the types that $name stands for.
func (c *checker) inGroup(t Type, name string) bool {
	u := c.under(t)
	switch u := u.(type) {
	case *Basic:
		switch class, _ := numeric(u); name {
		case "int":
			return class == signed || class == unsigned
		case "float":
			return class == float
		case "string":
			return u == String
		}
	case *Array, *Fixed:
		if name == "array" {
			return true
		}
	case *Map:
		if name == "map" {
			return true
		}
	case *Option:
		if name == "option" {
			return true
		}
	case *Fn:
		if name == "function" {
			return true
		}
	case *Named:
		if o := c.w.decl(c.pkg, u); o != nil {
			switch name {
			case "struct":
				return o.Kind == StructObj
			case "enum":
				return o.Kind == EnumObj
			case "sumtype":
				return o.Kind == SumObj
			case "interface":
				return o.Kind == InterfaceObj
			}
		}
	}
	if n, ok := t.(*Named); ok && name == "alias" {
		o := c.w.decl(c.pkg, n)
		return o != nil && o.Kind == AliasObj
	}
	return false
}
