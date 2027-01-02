package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Arguments that say which parameter each one is for, as in `move(y: 2, x: 1)`.

// byName returns the arguments of x in the order of the parameters of f, which obj declares, if
// they have their names. It says what is wrong with them, and there are none then.
func (c *checker) byName(x *syntax.Call, f *Fn, obj *Object) (args []*syntax.Arg, are bool) {
	if len(x.Args) == 0 || x.Args[0].Name == nil || obj == nil || obj.Kind != FnObj && obj.Kind != MethodObj {
		return nil, false
	}
	d, ok := obj.Node.(*syntax.FnDecl)
	if !ok || !namesParams(c.w, c.pkg, f, x.Args[0].Name.Name) || d.Static != nil || d.Lang != "" || len(d.Params) != len(f.Params) {
		return nil, false
	}
	args = make([]*syntax.Arg, len(f.Params))
	wrong := !c.seesCallee(x.Fn)
	if wrong {
		c.errorf(x.Args[0], "argument", "V does not see which function this calls before it knows the types, and only takes the arguments in order, without names")
	}
	for _, a := range x.Args {
		switch i := slices.IndexFunc(f.Params, func(p Param) bool { return a.Name != nil && p.Name == Plain(a.Name.Name) }); {
		case i < 0 && a.Name == nil:
			c.errorf(a, "argument", "the other arguments say which parameter they are for, and this one has to as well")
			wrong = true
		case i < 0:
			c.errorf(a.Name, "argument", "`"+obj.Name+"` has no parameter `"+a.Name.Name+"`")
			wrong = true
		case args[i] != nil:
			c.errorf(a.Name, "argument", "`"+a.Name.Name+"` is given twice")
			wrong = true
		default:
			if m := syntax.Node(a.X); a.Mut || isA[*syntax.MutExpr](a.X) {
				c.errorf(m, "mut", "`mut` does not go here: V takes what a `mut` parameter changes only by its place")
				wrong = true
			}
			p := d.Params[i]
			c.use(a.Name, &Object{Kind: ParamObj, Name: f.Params[i].Name, Type: f.Params[i].Type, Unit: obj.Unit, Span: p.Name.Span, Node: p, Mut: p.Mut})
			args[i] = &syntax.Arg{Span: a.Span, Mut: a.Mut, Spread: a.Spread, X: a.X}
		}
	}
	if !wrong {
		if i := slices.Index(args, nil); i >= 0 {
			c.errorf(syntax.Span{P: x.LParen, E: int32(x.End())}, "count", "this call gives nothing for `"+f.Params[i].Name+"`")
			wrong = true
		}
	}
	if wrong {
		for _, a := range x.Args {
			c.expr(a.X, nil)
		}
		return nil, true
	}
	return args, true
}

// seesCallee reports whether V finds the function x before it knows any type: by its name, or as the
// method of a struct that a parameter is, or that a variable was surely declared with.
func (c *checker) seesCallee(x syntax.Expr) bool {
	sel, ok := x.(*syntax.Selector)
	if !ok {
		at, compiled := x.(*syntax.ComptimeCall)
		return compiled && at.Runs() || isA[*syntax.Ident](x)
	}
	t := c.info.typeOf(sel.X)
	if _, isModule := t.(*moduleRef); isModule {
		return true
	}
	return c.isStruct(deref(t)) && c.surelyStruct(sel.X)
}

func (c *checker) surelyStruct(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.StructLit, *syntax.Call:
		return true
	case *syntax.Ident:
		o := c.variable(x)
		if o == nil || o.Kind == ParamObj {
			return o != nil
		}
		init := c.initializer(o)
		return init != nil && c.surelyStruct(init)
	}
	return false
}

// namesParams reports whether V takes the arguments of a call of f, the first of which has the name
// first, for its parameters, and not for the fields of a struct that is the last one.
func namesParams(w *World, pkg *Package, f *Fn, first string) bool {
	first = Plain(first)
	named := func(p Param) bool { return p.Name == first }
	if !slices.ContainsFunc(f.Params, named) {
		return false
	}
	last := len(f.Params) - 1
	if slices.ContainsFunc(f.Params[:last], func(p Param) bool { return !isOption(p.Type) }) {
		return true
	}
	n, ok := deref(f.Params[last].Type).(*Named)
	if !ok {
		return true
	}
	o := w.decl(pkg, n)
	return o == nil || o.Kind != StructObj || !slices.ContainsFunc(w.info(o).fields, func(f *Object) bool { return f.Name == first })
}

// ByName returns which parameter of the function that x calls each of its arguments is for, if they
// have their names.
func (x *CallInfo) ByName(w *World, pkg *Package) (at []int, are bool) {
	args := x.Call.Args
	if len(args) == 0 || args[0].Name == nil || x.Obj == nil || x.Fn == nil || !namesParams(w, pkg, x.Fn, args[0].Name.Name) {
		return nil, false
	}
	for _, a := range args {
		at = append(at, slices.IndexFunc(x.Fn.Params, func(p Param) bool { return a.Name != nil && p.Name == Plain(a.Name.Name) }))
	}
	return at, true
}
