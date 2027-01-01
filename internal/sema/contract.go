package sema

import (
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// What functions and structs promise: the conditions after `requires` and `ensures`, and the
// `invariant` of a struct. V checks them while the program runs, and they can only look at values.

// contracts checks the conditions of d, whose parameters are in scope and which returns a ret.
func (c *checker) contracts(d *syntax.FnDecl, ret Type) {
	defer func(old bool) { c.promising = old }(c.promising)
	c.promising = true
	changes := slices.ContainsFunc(d.Contracts, func(x *syntax.Contract) bool { return x.Word == "modifies" })
	if changes {
		c.onlyChanges(d)
	}
	for _, x := range d.Contracts {
		s := c.open(x.Span)
		names := make([]string, 0, len(d.Params)+len(d.Results)+1)
		if changes && d.Receiver != nil && d.Receiver.Name != nil {
			names = append(names, Plain(d.Receiver.Name.Name))
		}
		for _, p := range d.Params {
			if p.Name != nil {
				names = append(names, Plain(p.Name.Name))
			}
		}
		t, _ := ret.(*Tuple)
		switch {
		case x.Word != "ensures":
		case t != nil && len(t.Elems) == len(d.Results):
			for i, id := range d.Results {
				c.declare(&Object{Kind: VarObj, Name: Plain(id.Name), Type: t.Elems[i], Unit: c.unit, Span: id.Span, Node: id, used: true})
				names = append(names, Plain(id.Name))
			}
		case ret != nil && !isVoid(ret):
			c.magic("result", ret, nil)
			names = append(names, "result")
		}
		c.magic("old", nil, nil)
		told := c.told()
		switch x.Word {
		case "requires", "ensures":
			t := c.gives(x.X, Bool)
			if !c.failed(told) && c.notBool(x.X, t) {
				c.errorf(x.X, "condition", "what `"+x.Word+"` asks for must be a `bool`, not `"+c.fmt(settle(t))+"`")
			}
		default:
			c.value(x.X, nil)
		}
		if !c.failed(told) {
			c.promises(x, d, names)
		}
		if x.Msg != nil {
			if t := c.value(x.Msg, String); known(t) && c.under(t) != String {
				c.errorf(x.Msg, "mismatch", "the message of a condition is a text, not `"+c.fmt(settle(t))+"`")
			} else if s, ok := bare(x.Msg).(*syntax.StringLit); ok && len(s.Parts) > 0 || path(x.Msg) != "" && path(x.Msg)[0] != '@' {
				c.errorf(x.Msg, "contract", "the message of a condition is a text as it is, without values in it")
			}
		}
		c.close(s)
	}
}

// promises checks what x, a condition of d, looks at: only names, which are its parameters and results.
func (c *checker) promises(x *syntax.Contract, d *syntax.FnDecl, names []string) {
	if c.silent() {
		return
	}
	param := func(name string) *syntax.Param {
		i := slices.IndexFunc(d.Params, func(p *syntax.Param) bool { return p.Name != nil && Plain(p.Name.Name) == name })
		if i < 0 {
			return nil
		}
		return d.Params[i]
	}
	switch x.Word {
	case "decreases":
		id, _ := x.X.(*syntax.Ident)
		if id == nil || param(Plain(id.Name)) == nil || !isNumber(c.info.typeOf(id)) || isFloat(c.info.typeOf(id)) {
			c.errorf(x.X, "contract", "`decreases` needs one of the parameters, which has to be an integer")
		}
		return
	case "modifies":
		p := x.X
		for s, ok := p.(*syntax.Selector); ok; s, ok = p.(*syntax.Selector) {
			p = s.X
		}
		id, _ := p.(*syntax.Ident)
		if id == nil {
			c.errorf(x.X, "contract", "`modifies` needs a parameter that is `mut`, one of its fields or a global")
			return
		}
		o, _ := c.local(Plain(id.Name))
		if o != nil && !o.Mut {
			c.errorf(x.X, "contract", "`"+o.Name+"` cannot change: write `mut "+o.Name+"`")
		} else if o == nil {
			if g := c.lookup(Plain(id.Name)); g != nil && g.Kind != GlobalObj {
				c.errorf(x.X, "contract", "`modifies` needs a parameter that is `mut`, one of its fields or a global")
			}
		}
		return
	}
	c.looksOnly(x.X, names, x.Word == "ensures")
}

// onlyChanges reports what the function d, which says with `modifies` what it changes, does besides.
func (c *checker) onlyChanges(d *syntax.FnDecl) {
	if c.silent() || d.Body == nil {
		return
	}
	var allowed []string
	for _, x := range d.Contracts {
		if p := path(x.X); x.Word == "modifies" && p != "" {
			allowed = append(allowed, p)
		}
	}
	var locals []string
	write := func(x syntax.Expr) {
		if id, ok := x.(*syntax.Ident); ok && slices.Contains(locals, id.Name) {
			return // what a local holds can be of another one, but not itself
		}
		root := x
		for ix, ok := root.(*syntax.Index); ok; ix, ok = root.(*syntax.Index) {
			root = ix.X
		}
		p := path(root)
		if !slices.ContainsFunc(allowed, func(a string) bool { return p == a || strings.HasPrefix(p, a+".") }) {
			c.errorf(x, "contract", "`"+c.text(x)+"` is not in the `modifies` of this function, which cannot change it")
		}
	}
	syntax.Walk(d.Body, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.DefineStmt:
			if len(n.Vars) == 1 && n.Vars[0].Name != nil {
				locals = append(locals, n.Vars[0].Name.Name)
			}
		case *syntax.AssignStmt:
			for _, x := range n.Lhs {
				write(x)
			}
		case *syntax.Postfix:
			if n.Op == syntax.Inc || n.Op == syntax.Dec {
				write(n.X)
			}
		case *syntax.ExprStmt:
			if b, ok := n.X.(*syntax.Binary); ok && b.Op == syntax.Shl {
				write(b.X)
			}
		case *syntax.Call, *syntax.Unsafe:
			c.errorf(n, "contract", "a function with `modifies` calls no other, nor has `unsafe`")
			return false
		}
		return true
	})
}

// looksOnly reports what a condition cannot do: V takes only values of the names it knows, and operations
// between them.
func (c *checker) looksOnly(x syntax.Expr, names []string, after bool) {
	fail := func(n syntax.Node, msg string) bool {
		c.errorf(n, "contract", msg)
		return false
	}
	failed := false
	syntax.Walk(x, func(n syntax.Node) bool {
		if failed || n == nil {
			return false
		}
		again := true
		switch n := n.(type) {
		case *syntax.Ident:
			if !slices.Contains(names, Plain(n.Name)) {
				again, failed = fail(n, "a condition only knows the parameters, and what the function returns after `ensures`, not `"+n.Name+"`"), true
			}
		case *syntax.Selector:
			c.looksOnly(n.X, names, after)
			return false
		case *syntax.Call:
			if !c.looks(n, names, after) {
				failed = true
			}
			return false
		case *syntax.StringLit:
			if len(n.Parts) > 0 {
				again, failed = fail(n, "a condition cannot make a text with values in it"), true
			}
		case *syntax.EnumVal:
			return false
		case *syntax.Lit, *syntax.Index, *syntax.ArrayLit, *syntax.Range, *syntax.Paren:
		case *syntax.Unary:
			if n.Op == syntax.Amp || n.Op == syntax.Star || n.Op == syntax.Arrow {
				again, failed = fail(n, "a condition has no `"+n.Op.String()+"`, only values"), true
			}
		case *syntax.Binary:
			if n.Op == syntax.KwIs || n.Op == syntax.NotIs || n.Op == syntax.Arrow || n.Op == syntax.Power {
				again, failed = fail(n, "a condition has no `"+n.Op.String()+"`"), true
			}
		case syntax.Expr:
			again, failed = fail(n, "a condition only looks at values: this does not go here"), true
		}
		return again
	})
}

// looks reports whether a condition can have the call x: a conversion, a `spec fn`, or `old(x)` if
// it is for after the function.
func (c *checker) looks(x *syntax.Call, names []string, after bool) bool {
	id, ok := x.Fn.(*syntax.Ident)
	if ok && !slices.Contains(names, Plain(id.Name)) {
		name := Plain(id.Name)
		if name == "old" {
			switch {
			case !after:
				c.errorf(x, "contract", "`old` is for `ensures`: it gives what something had when the function began")
				return false
			case len(x.Args) != 1 || path(x.Args[0].X) == "":
				c.errorf(x, "contract", "`old` takes a parameter, or one of its fields")
				return false
			}
			c.looksOnly(x.Args[0].X, names, after)
			return true
		}
		if b := basicType(name); b != nil {
			for _, a := range x.Args {
				c.looksOnly(a.X, names, after)
			}
			return true
		}
		if o := c.lookup(name); o != nil && isSpec(o) {
			if o.Unit != c.unit || o.Span.P > id.P {
				c.errorf(id, "contract", "a `spec fn` is declared before, in the same file")
				return false
			}
			f := c.w.Signature(o)
			for i, a := range x.Args {
				if arg, ok := a.X.(*syntax.Ident); !ok || !slices.Contains(names, Plain(arg.Name)) {
					c.errorf(a, "contract", "a `spec fn` is given only the parameters, or `result`, as they are")
					return false
				}
				if t := c.info.typeOf(a.X); f != nil && i < len(f.Params) && known(t) && known(f.Params[i].Type) && !identical(t, f.Params[i].Type) {
					c.errorf(a, "contract", "`"+o.Name+"` takes a `"+c.fmt(f.Params[i].Type)+"` here, and a `spec fn` converts nothing: this is a `"+c.fmt(t)+"`")
					return false
				}
			}
			return true
		}
	}
	c.errorf(x, "contract", "a condition calls no functions, only each `spec fn`")
	return false
}

// hasContracts reports whether the interface o is a `spec interface`.
func hasContracts(o *Object) bool {
	d, ok := o.Node.(*syntax.InterfaceDecl)
	return ok && d.Spec
}

func isSpec(o *Object) bool {
	d, ok := o.Node.(*syntax.FnDecl)
	return ok && d.Spec
}

// invariant checks what the fields of d always satisfy.
func (c *checker) invariant(d *syntax.StructDecl, o *Object) {
	if d.Invariant == nil || o == nil {
		return
	}
	s := c.open(syntax.Span{P: int32(d.Invariant.Pos()), E: int32(d.Invariant.End())})
	defer c.close(s)
	var names []string
	for _, f := range c.w.info(o).fields {
		c.declare(&Object{Kind: VarObj, Name: f.Name, Type: f.Type, Unit: f.Unit, Span: f.Span, Node: f.Node, used: true})
		names = append(names, f.Name)
	}
	told := c.told()
	t := c.gives(d.Invariant, Bool)
	if c.failed(told) {
		return
	}
	if c.notBool(d.Invariant, t) {
		c.errorf(d.Invariant, "condition", "what a struct promises must be a `bool`, not `"+c.fmt(settle(t))+"`")
		return
	}
	if !c.silent() {
		c.looksOnly(d.Invariant, names, false)
	}
}

// keepsPromise reports the literal x of the struct o if what it gives is surely not what the struct
// promises, which V only looks at if it compares two numbers that are written.
func (c *checker) keepsPromise(x *syntax.StructLit, o *Object) {
	d, ok := o.Node.(*syntax.StructDecl)
	if !ok || d.Invariant == nil || d.Late || !c.ruled() {
		return
	}
	b, ok := d.Invariant.(*syntax.Binary)
	if !ok {
		return
	}
	value := func(y syntax.Expr) (int64, bool) {
		if id, ok := y.(*syntax.Ident); ok {
			for _, f := range x.Fields {
				if f.Name != nil && f.Name.Name == id.Name {
					y = f.X
				}
			}
		}
		n, ok := y.(*syntax.Lit)
		if !ok || n.Kind != syntax.Number {
			return 0, false
		}
		v, err := strconv.ParseInt(n.Text, 10, 32)
		return v, err == nil
	}
	l, ok := value(b.X)
	r, also := value(b.Y)
	if !ok || !also {
		return
	}
	kept := true
	switch b.Op {
	case syntax.Le:
		kept = l <= r
	case syntax.Lt:
		kept = l < r
	case syntax.Ge:
		kept = l >= r
	case syntax.Gt:
		kept = l > r
	case syntax.Eq:
		kept = l == r
	case syntax.Ne:
		kept = l != r
	}
	if !kept {
		c.errorf(x, "contract", "this is not what a `"+o.Name+"` promises: `"+o.Unit.File.Src[b.Pos():b.End()]+"`")
	}
}

// notDeclared says why what has type t is not one of the `spec interface` o: only a struct of its file
// that says so is.
func (c *checker) notDeclared(t Type, o *Object) string {
	n, ok := t.(*Named)
	if !ok {
		return "only a struct can implement a `spec interface`"
	}
	of := c.w.decl(c.pkg, n)
	if of == nil || of.Same(o) {
		return ""
	}
	d, ok := of.Node.(*syntax.StructDecl)
	switch {
	case !ok:
		return "only a struct can implement a `spec interface`"
	case len(d.TypeParams) > 0:
		return "a struct with type parameters cannot implement a `spec interface`"
	case of.Unit.Path != o.Unit.Path:
		return "what implements a `spec interface` is in the same file"
	case !slices.ContainsFunc(d.Implements, func(x syntax.Expr) bool { return path(x) == o.Name }):
		return "the struct has to say it, `struct " + of.Name + " implements " + o.Name + "`, for a `spec interface`"
	}
	return ""
}
