package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of functions: what they can take and give, which types can have
// methods, and what those with a meaning for V have to be like.

// headFn begins to read what a function takes and gives.
func (c *checker) headFn(d *syntax.FnDecl) {
	if d.Lang == "" && !d.Comptime {
		c.heading = headed{what: "function", name: d.Name}
	}
	c.takenFn(d)
}

// fnSignature reports what is wrong with the types that a function takes and gives.
func (c *checker) fnSignature(d *syntax.FnDecl, ret Type) {
	c.heading = headed{}
	if d.Lang != "" || d.Comptime || !c.ruled() {
		return
	}
	for _, o := range c.scope.Vars {
		p, ok := o.Node.(*syntax.Param)
		if !ok || !p.Mut || p.Kind != 0 || o.Type == nil {
			continue
		}
		if x := c.structOf(deref(o.Type)); x != nil && x.HasAttr("params") {
			c.rule(p.Type, Error, "mut", "a parameter with `@[params]` cannot be `mut`: whoever calls can leave it out")
		} else if p != d.Receiver && !c.canChange(o.Type) {
			c.rule(p.Type, Error, "mut", "a parameter of type `"+c.fmt(o.Type)+"` cannot be `mut`: return the new value, or take a reference to it")
		}
	}
	c.resultRules(d, ret)
	if len(d.TypeParams) > 0 {
		if o, _ := c.bareGeneric(ret); o != nil {
			c.needsArgs(d.Ret, o)
		}
	}
	for _, p := range d.Params {
		if o, _ := c.bareGeneric(c.typeWritten(p.Type)); o != nil && (o.Kind == InterfaceObj || o.Kind == AliasObj && c.isFnType(o)) {
			c.needsArgs(p.Type, o)
		}
	}
	if d.Static != nil && len(d.TypeParams) == 0 {
		if o := c.pkg.Lookup(d.Static.Name); o != nil {
			for _, name := range o.TypeParams() {
				if uses(ret, name) || slices.ContainsFunc(d.Params, func(p *syntax.Param) bool { return uses(c.typeWritten(p.Type), name) }) {
					c.rule(d.Name, Error, "type-parameter", "this function has to declare `"+name+"` after its name: `"+d.Name.Name+"["+name+"]`")
					break
				}
			}
		}
	}
	if d.Receiver != nil {
		c.methodRules(d, ret)
	}
}

func (c *checker) isFnType(o *Object) bool {
	v := c.w.info(o).variants
	if len(v) != 1 {
		return false
	}
	_, ok := c.under(v[0]).(*Fn)
	return ok
}

func uses(t Type, param string) bool {
	return has(t, func(t Type) bool {
		p, ok := t.(*TypeParam)
		return ok && p.Name == param
	})
}

// canChange reports whether V lets a parameter of type t be `mut`.
func (c *checker) canChange(t Type) bool {
	switch t := t.(type) {
	case *Basic:
		return t == Voidptr || t == Byteptr || t == Charptr
	case *Option:
		return c.canChange(t.Elem)
	case *Result, *Fn, *Chan, *Tuple:
		return false
	}
	return true
}

// resultRules reports what a function cannot give.
func (c *checker) resultRules(d *syntax.FnDecl, ret Type) {
	if d.Ret == nil {
		return
	}
	if p, ok := d.Ret.(*syntax.PrefixType); ok && p.X != nil {
		switch id, _ := p.X.(*syntax.Ident); {
		case p.Op == syntax.Question && id != nil && id.Name == "void":
			c.rule(d.Ret, Error, "type", "write `?` alone for an option without a value")
		case p.Op == syntax.Not:
			if inner := c.typeWritten(p.X); inner != nil {
				if _, mixed := c.under(inner).(*Option); mixed {
					c.rule(d.Ret, Error, "type", "`"+c.fmt(inner)+"` is an option already, and it cannot be a result too")
				}
			}
		}
	}
	if t, ok := ret.(*Tuple); ok && slices.ContainsFunc(t.Elems, func(t Type) bool {
		n, ok := t.(*Named)
		return ok && n.Name == "IError" && n.Pkg == c.w.Builtin.Key
	}) {
		c.rule(d.Ret, Error, "type", "`IError` cannot be one of several values: give a result, `!`")
	}
}

// methodRules reports a type that cannot have a method, or not that one.
func (c *checker) methodRules(d *syntax.FnDecl, ret Type) {
	name := Plain(d.Name.Name)
	at := d.Receiver.Type
	t := c.typeWritten(at)
	own := t
	for {
		p, ok := own.(*Pointer)
		if !ok {
			break
		}
		own = p.Elem
	}
	if opt, ok := own.(*Option); ok {
		c.rule(at, Error, "method", "an option cannot have methods: give them to `"+c.fmt(opt.Elem)+"`")
		return
	}
	if _, ok := own.(*Array); ok && name == "map" {
		c.rule(d.Name, Error, "method", "lists have a method `map` already")
		return
	}
	if !c.canHaveMethods(own) {
		c.rule(at, Error, "method", "`"+c.fmt(own)+"` is of another module, and cannot have more methods: declare `type Name = "+c.fmt(own)+"` and use that")
		return
	}
	if g, _ := c.bareGeneric(own); g != nil {
		c.needsArgs(at, g)
		return
	}
	n, ok := own.(*Named)
	if !ok {
		return
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Unsure || o.Lang != "" {
		return
	}
	if len(o.TypeParams()) > 0 {
		for _, id := range receiverIdents(d) {
			if id != nil && !looksGeneric(id.Name) && c.lookupQuiet(Plain(id.Name)) == nil && !c.imported(id.Name) && !c.importsType(id.Name) && !c.w.elsewhere(c.pkg, id.Name) {
				c.rule(id, Error, "unknown-type", "unknown type `"+id.Name+"`: the name of a type parameter is one letter")
			}
		}
	}
	if o.Kind == AliasObj || o.Kind == SumObj {
		for _, id := range receiverIdents(d) {
			if id != nil && looksGeneric(id.Name) && !slices.ContainsFunc(d.TypeParams, func(p *syntax.Ident) bool { return p.Name == id.Name }) && c.pkg.Lookup(id.Name) == nil {
				c.rule(d.Name, Error, "type-parameter", "this method has to declare `"+id.Name+"` after its name: `"+name+"["+id.Name+"]`")
				break
			}
		}
	}
	switch name {
	case "str":
		c.strRules(d, ret)
	case "free":
		c.freeRules(d, t, ret)
	case "type_name", "type_idx":
		if o.Kind == SumObj {
			c.rule(d.Name, Error, "method", "V gives `"+name+"` to every sum type already")
		}
	case "has", "all", "set", "clear", "toggle", "set_all", "clear_all":
		if o.Kind == EnumObj && o.HasAttr("flag") {
			c.rule(d.Name, Error, "method", "an enum with `@[flag]` has a method `"+name+"` already")
		}
	}
	in := c.w.info(o)
	switch o.Kind {
	case InterfaceObj:
		if slices.ContainsFunc(in.methods, func(m *Object) bool { return m.Name == name }) {
			c.rule(d.Name, Error, "method", "`"+o.Name+"` asks for `"+name+"`, and cannot have it itself")
		}
	case StructObj:
		if slices.ContainsFunc(in.fields, func(f *Object) bool {
			_, isFn := c.under(f.Type).(*Fn)
			return isFn && f.Name == name
		}) {
			c.rule(d.Name, Error, "redefined", "`"+o.Name+"` has a field `"+name+"` that can be called already")
		}
	}
	if name != "" && !isWord(name[0]) {
		c.operatorRules(d, name, t, n, o, ret)
	}
}

// canHaveMethods reports whether this module can give methods to t.
func (c *checker) canHaveMethods(t Type) bool {
	switch t := t.(type) {
	case *Basic:
		return t == Voidptr || t == Void || t == None || t == Nil || t == Charptr
	case *Fixed, *Chan, *Fn, *Tuple:
		return false
	case *Array:
		return c.ofModule(t.Elem)
	case *Map:
		return c.ofModule(t.Val)
	case *Named:
		return t.foreign() || c.ofModule(t)
	}
	return true
}

// ofModule reports whether t is declared by this module, or holds what is, or it is not known.
func (c *checker) ofModule(t Type) bool {
	switch t := deref(t).(type) {
	case nil, *TypeParam:
		return true
	case *Named:
		if t.foreign() {
			return false
		}
		o := c.w.decl(c.pkg, t)
		return o == nil || o.Pkg == c.pkg || o.Pkg.Name == c.pkg.Name
	case *Array:
		return c.ofModule(t.Elem)
	case *Fixed:
		return c.ofModule(t.Elem)
	case *Map:
		return c.ofModule(t.Val)
	case *Option:
		return c.ofModule(t.Elem)
	case *Result:
		return c.ofModule(t.Elem)
	}
	return false
}

func (c *checker) strRules(d *syntax.FnDecl, ret Type) {
	if len(d.Params) > 0 {
		c.rule(d.Name, Error, "method", "`str` takes no arguments")
	}
	if u := c.under(ret); u != nil && u != String {
		c.rule(d.Name, Error, "method", "`str` returns a `string`, which V prints")
	}
}

func (c *checker) freeRules(d *syntax.FnDecl, t, ret Type) {
	if _, isPointer := c.under(t).(*Pointer); !isPointer && t != nil && !d.Receiver.Mut {
		c.rule(d.Receiver, Error, "method", "`free` needs the value itself, not a copy: write `(mut x "+c.fmt(t)+")`")
	}
	if ret != nil && ret != Void {
		c.rule(d.Name, Error, "method", "`free` returns nothing")
	}
	if len(d.Params) > 0 {
		c.rule(d.Name, Error, "method", "`free` takes no arguments")
	}
}

// operatorRules reports an operator that a type cannot have, or not like that. t is what the
// receiver is written with, and n, declared by o, the type without references.
func (c *checker) operatorRules(d *syntax.FnDecl, op string, t Type, n *Named, o *Object, ret Type) {
	bad := func(at syntax.Node, msg string) { c.rule(at, Error, "method", msg) }
	switch op {
	case "+", "-", "*", "**", "/", "%", "<", "==":
		if o.Kind == EnumObj || o.Kind == InterfaceObj {
			bad(d.Name, "only structs, sum types and other names of a type can have operators")
			return
		}
	}
	switch op {
	case "+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "<<", ">>", "&", "|", "^":
	default:
		return
	}
	if len(d.Params) != 1 {
		bad(d.Name, "an operator takes exactly one argument, which is what is on its right")
	}
	if d.Receiver.Mut {
		bad(d.Receiver, "an operator cannot change what is on its left: take `mut` away")
	}
	alike := len(d.Params) == 1
	if len(d.Params) > 0 {
		p := d.Params[0]
		if p.Mut {
			bad(p, "an operator cannot change what is on its right: take `mut` away")
		}
		if u := c.typeWritten(p.Type); u != nil && t != nil {
			v := u
			for {
				q, ok := v.(*Pointer)
				if !ok {
					break
				}
				v = q.Elem
			}
			switch {
			case !Known(v, c.tparams...) || !Known(n, c.tparams...):
				alike = false
			case !identical(v, n):
				alike = false
				bad(p.Type, "both sides of an operator have the same type: `"+c.fmt(n)+"`, not `"+c.fmt(v)+"`")
			case !identical(t, u) && !d.Receiver.Mut && !p.Mut:
				alike = false
				bad(p.Type, "both sides of an operator have the same type: `"+c.fmt(t)+"`, not `"+c.fmt(u)+"`")
			}
		}
	}
	switch c.under(ret).(type) {
	case nil:
		return
	case *Option, *Result:
		bad(d.Name, "an operator gives a value, not an option or a result")
		return
	}
	if (op == "==" || op == "<") && ret != Bool {
		bad(d.Name, "`"+op+"` returns a `bool`")
		return
	}
	if b, basic := c.under(n).(*Basic); basic && alike && o.Kind == AliasObj && (isNumber(b) && b != Char && b != Rune || b == String) && !identical(ret, n) {
		switch op {
		case "+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^":
			bad(d.Name, "`"+op+"` of `"+o.Name+"` returns a `"+o.Name+"`")
		}
	}
}

// endless reports a function with `@[noreturn]` that may reach its end. What it does not do is
// return, which is reported where it does.
func (c *checker) endless(d *syntax.FnDecl) {
	if c.fn == nil || !c.fn.noreturn || !c.ruled() {
		return
	}
	returns := false
	syntax.Walk(d.Body, func(n syntax.Node) bool {
		switch n.(type) {
		case *syntax.FnLit:
			return false
		case *syntax.Return:
			returns = true
		}
		return !returns
	})
	if returns {
		return
	}
	var at syntax.Node = d.Name
	for _, s := range slices.Backward(d.Body.Stmts) {
		switch s.(type) {
		case *syntax.EmptyStmt, *syntax.HashStmt, *syntax.FnDecl, *syntax.Defer:
			continue
		}
		if at = s; c.terminates([]syntax.Stmt{s}) {
			return
		}
		break
	}
	c.rule(at, Error, "noreturn", "a function with `@[noreturn]` ends with `exit()`, `panic()` or a `for {}` without end")
}
