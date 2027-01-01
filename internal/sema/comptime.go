package sema

import (
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of the code that it runs while it compiles: the calls with a `$`, the
// conditions of a `$if` and what a `$for` goes through.

// deferral is where the code is in relation to a `defer`.
type deferral uint8

const (
	notDeferred deferral = iota
	atBlockEnd           // in a `defer` that runs at the end of a block in the function
	atFnEnd              // in one that runs when the function ends
)

// deferred checks a `defer`.
func (c *checker) deferred(s *syntax.Defer) {
	own := c.fn != nil && slices.Contains(c.fn.body, syntax.Stmt(s))
	if own && s.Fn && !c.silent() {
		c.rule(syntax.Span{P: int32(s.Pos()), E: int32(s.Body.Pos())}, Warning, "defer", "this `defer` is of the function already: `(fn)` is for one in a block inside of it")
	}
	if s.Fn && c.locks > 0 && !c.silent() {
		c.errorf(syntax.Span{P: int32(s.Pos()), E: int32(s.Body.Pos())}, "defer", "`defer(fn)` cannot be in a `lock`, which ends before the function does")
	}
	if c.loops > 0 {
		c.stuck(s.Body, "` cannot leave a `defer`")
	}
	old := c.defers
	if c.defers = atBlockEnd; own || s.Fn {
		c.defers = atFnEnd
	}
	c.blockIn(s.Body, place{loop: c.place.loop, value: true, stays: true, unseen: c.place.unseen})
	c.defers = old
}

// stuck reports each `break` and `continue` in b that is for a loop outside of it. why tells what b is.
func (c *checker) stuck(b *syntax.Block, why string) {
	syntax.Walk(b, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Branch:
			if n.Kind != syntax.KwGoto && n.Label == nil {
				c.errorf(n, "loop", "`"+n.Kind.String()+why)
			}
		case *syntax.ForIn:
			return n.Comptime
		case *syntax.For, *syntax.FnLit, *syntax.Lambda, *syntax.Defer:
			return false
		}
		return true
	})
}

// deferredResult checks x, `$res()` or `$res(i)`, which is what the function returns.
func (c *checker) deferredResult(x *syntax.ComptimeCall) {
	if c.fn == nil || c.defers == notDeferred { // the parser tells
		return
	}
	bad := func(n syntax.Node, msg string) { c.rule(n, Error, "defer", msg) }
	if c.defers == atBlockEnd {
		bad(x, "`$res` has no value at the end of a block: write `defer(fn)`, which runs when the function ends")
		return
	}
	index := -1
	if len(x.Args) > 0 {
		l, ok := x.Args[0].(*syntax.Lit)
		if ok = ok && l.Kind == syntax.Number; ok {
			n, err := strconv.ParseInt(strings.ReplaceAll(l.Text, "_", ""), 0, 32)
			index, ok = int(n), err == nil
		}
		if !ok {
			bad(x.Args[0], "the index of `$res` is a number that is written there, as in `$res(0)`")
			return
		}
		if len(x.Args) > 1 {
			bad(x.Args[1], "`$res` only takes the index of a value")
			return
		}
	}
	switch ret := c.fn.ret.(type) {
	case nil, *Option:
	case *Result:
		bad(x, "there is no `$res` in a function that can fail with `!`")
	case *Tuple:
		if index < 0 {
			bad(x, "the function returns "+count(len(ret.Elems), "value")+": write which one, as in `$res(0)`")
		} else if index >= len(ret.Elems) {
			bad(x.Args[0], "the function only returns "+count(len(ret.Elems), "value")+", and the first one is `$res(0)`")
		}
	default:
		if ret == Void {
			bad(x, "the function returns nothing: there is no `$res`")
		} else if index >= 0 {
			bad(x.Args[0], "the function returns one value: write `$res()`")
		}
	}
}

// compiledCall checks what a call of the language with a `$` is given. types has those of the
// arguments.
func (c *checker) compiledCall(x *syntax.ComptimeCall, types []Type) {
	name := "`$" + x.Name.Name + "`"
	bad := func(n syntax.Node, msg string) { c.rule(n, Error, "comptime", msg) }
	written := func(x syntax.Expr) bool {
		s, ok := x.(*syntax.StringLit)
		return ok && len(s.Parts) == 0
	}
	switch x.Name.Name {
	case "env":
		switch {
		case len(x.Args) == 0:
			bad(x, name+" needs the name of a variable of the environment, as in `$env('HOME')`")
		case !written(x.Args[0]):
			bad(x.Args[0], name+" needs a name that is written there, as in `$env('HOME')`")
		case len(x.Args) > 1:
			bad(x.Args[1], name+" only takes a name")
		}
	case "d":
		switch {
		case len(x.Args) < 2:
			bad(x, name+" needs a name and the value to use without it, as in `$d('jobs', 4)`")
		case !written(x.Args[0]):
			bad(x.Args[0], name+" needs a name that is written there, as in `$d('jobs', 4)`")
		case len(x.Args) > 2:
			bad(x.Args[2], name+" only takes a name and a value")
		default:
			l, ok := x.Args[1].(*syntax.Lit)
			if !written(x.Args[1]) && (!ok || l.Kind == syntax.KwNone || l.Kind == syntax.KwNil) {
				bad(x.Args[1], "the value of "+name+" is a number, a text or a bool that is written there, without operations")
			}
		}
	case "res":
		c.deferredResult(x)
	case "embed_file", "embed_dir", "embed_files":
		c.embedsPaths(x, types)
	case "tmpl":
		if len(x.Args) == 0 {
			bad(x, name+" needs the path of a template, as in `$tmpl('page.txt')`")
		} else if !written(x.Args[0]) && (isA[*syntax.StringLit](x.Args[0]) || known(types[0]) && c.under(types[0]) != String) {
			bad(x.Args[0], name+" needs a path that is known while the code is compiled, as in `$tmpl('page.txt')`")
		}
	case "html":
		c.needsImport(x, "x.templating.html")
	case "veb":
		c.needsImport(x, "veb")
	case "zero", "new":
		if len(x.Args) == 0 {
			bad(x, name+" needs a type, as in `$"+x.Name.Name+"(int)`")
		}
	case "struct":
		if len(x.Args) != 1 || !isA[*syntax.Call](x.Args[0]) {
			bad(x, name+" needs the call of a function that returns a `type`")
		}
	case "pkgconfig":
		bad(x, name+" goes in the condition of a `$if`")
	case "comptime":
		switch {
		case len(x.Args) == 0:
			bad(x, name+" needs the expression to compute while the code is compiled")
		case len(x.Args) > 1:
			bad(x.Args[1], name+" takes one expression")
		default:
			c.atCompileTime(x.Args[0])
		}
	case "compile_error", "compile_notice", "compile_warn":
		c.says(x)
	}
}

// says reports the text of a `$compile_error` or one of its like, if the code gets there.
func (c *checker) says(x *syntax.ComptimeCall) {
	sev := Error
	if x.Name.Name != "compile_error" {
		sev = Warning
	}
	var s *syntax.StringLit
	if len(x.Args) > 0 {
		s, _ = x.Args[0].(*syntax.StringLit)
	}
	if s == nil || len(s.Parts) > 0 {
		if sev == Error || x.Name.Name == "compile_notice" {
			c.rule(x, Error, "comptime", "`$"+x.Name.Name+"` needs a text that is written there")
		}
		return
	}
	if text := c.textOf(s); len(c.tparams) == 0 && text != "" {
		c.rule(x, sev, "compile-time", text)
	}
}

// textOf returns what is between the quotes of s.
func (c *checker) textOf(s *syntax.StringLit) string {
	text := strings.TrimLeft(c.unit.File.Src[s.Pos():s.End()], "rc")
	if len(text) < 2 {
		return ""
	}
	return text[1 : len(text)-1]
}

// embedsPaths checks the paths and the options of `$embed_file` and its like.
func (c *checker) embedsPaths(x *syntax.ComptimeCall, types []Type) {
	name := "`$" + x.Name.Name + "`"
	paths := 0
	for i, a := range x.Args {
		if v, ok := a.(*syntax.EnumVal); ok {
			if !slices.Contains([]string{"none", "zlib", "gzip", ""}, Plain(v.Name.Name)) {
				c.rule(a, Error, "comptime", "V does not know how to compress with `"+v.Name.Name+"`: it is `.zlib`, `.gzip` or `.none`")
			}
			continue
		}
		if id, ok := a.(*syntax.Ident); ok && id.Name == "all" && x.Name.Name != "embed_file" && i > 0 {
			continue
		}
		if paths++; known(types[i]) && c.under(types[i]) != String {
			c.rule(a, Error, "comptime", name+" needs a path, a `string`, not `"+c.fmt(settle(types[i]))+"`")
		} else if paths > 1 && x.Name.Name == "embed_dir" {
			c.rule(a, Error, "comptime", name+" takes one directory: `$embed_files` takes several patterns")
		}
	}
	if paths == 0 {
		c.rule(x, Error, "comptime", name+" needs a path, as in `$"+x.Name.Name+"('assets')`")
	}
}

// needsImport reports x if the file does not import module.
func (c *checker) needsImport(x *syntax.ComptimeCall, module string) {
	if !slices.ContainsFunc(c.unit.Imports, func(im Import) bool { return im.Path == module }) {
		c.rule(x, Error, "comptime", "import `"+module+"` to use `$"+x.Name.Name+"`")
	}
}

// givenEarly checks the arguments of x if it is a call such as `$f(1)`.
func (c *checker) givenEarly(x *syntax.Call) {
	for fn := x.Fn; ; {
		switch f := fn.(type) {
		case *syntax.Index:
			fn = f.X
		case *syntax.Selector:
			fn = f.X
		case *syntax.ComptimeCall:
			if f.Runs() {
				for _, a := range x.Args {
					c.atCompileTime(a.X)
				}
			}
			return
		default:
			return
		}
	}
}

// atCompileTime reports the variables that x, which is computed while the code is compiled, takes
// from the code around it.
func (c *checker) atCompileTime(x syntax.Node) {
	if c.silent() {
		return
	}
	var look func(n syntax.Node) bool
	look = func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Selector:
			syntax.Walk(n.X, look)
			return false
		case *syntax.Arg:
			syntax.Walk(n.X, look)
			return false
		case *syntax.Builtin, *syntax.FnLit, *syntax.EnumVal, *syntax.ComptimeSelector:
			return false
		case *syntax.Ident:
			o, _ := c.local(Plain(n.Name))
			if o != nil && (o.Kind == VarObj || o.Kind == ParamObj) && !o.Magic && int(o.Span.P) < x.Pos() {
				c.rule(n, Error, "comptime", "`"+n.Name+"` has no value while the code is compiled: only constants do")
			}
		}
		return true
	}
	syntax.Walk(x, look)
}

// comptimeBlock checks the block of a `$comptime { ... }`, which ends in its value.
func (c *checker) comptimeBlock(x *syntax.Unsafe) {
	n := len(x.Body.Stmts)
	if n == 0 || !isA[*syntax.ExprStmt](x.Body.Stmts[n-1]) {
		at := int32(x.Body.End()) - 1
		c.rule(syntax.Span{P: at, E: at + 1}, Error, "comptime", "a `$comptime` block ends in a value, which is what it gives")
		return
	}
	c.atCompileTime(x.Body)
}

// flag reports cond, the whole condition of a `$if` that V gets to, if it is nothing that V knows.
func (c *checker) flag(cond syntax.Expr) {
	switch x := cond.(type) {
	case *syntax.Ident:
		name := Plain(x.Name)
		if name == "" || strings.HasPrefix(name, "@") || project.Knows(name) {
			return
		}
		if o, _ := c.local(name); o != nil {
			return
		}
		if o := c.lookupQuiet(name); o != nil && o.Kind == ConstObj {
			return
		}
		c.rule(x, Warning, "undefined", "V only takes this with `-d "+x.Name+"`, and refuses it without that: `$if "+x.Name+" ? {` is for both")
	case *syntax.Lit:
		if x.Kind != syntax.KwTrue && x.Kind != syntax.KwFalse {
			c.rule(x, Error, "condition", "the condition of a `$if` is a flag, a type or a comparison")
		}
	case *syntax.StringLit:
		c.rule(x, Error, "condition", "the condition of a `$if` is a flag, a type or a comparison")
	}
}

// givesNothing reports x, a `$if` that has to give a value, if no branch of it is compiled.
func (c *checker) givesNothing(x *syntax.If) {
	if c.silent() || len(c.tparams) > 0 {
		return
	}
	for _, b := range x.Branches {
		if b.Cond == nil || condTruth(b.Cond, c.w.Target) == project.Yes || ofTypes(c.unit.File.Src[b.Cond.Pos():b.Cond.End()]) {
			return
		}
	}
	c.rule(syntax.Span{P: int32(x.Pos()), E: int32(x.Branches[0].Cond.End())}, Error, "comptime", "this `$if` gives no value here: add an `$else`")
}

// goesThrough reports what a `$for` cannot go through. t is the type that x names, or that of x.
func (c *checker) goesThrough(s *syntax.ForIn) {
	bad := func(msg string) { c.rule(s.X, Error, "comptime", msg) }
	switch x := s.X.(type) {
	case *syntax.Lit, *syntax.StringLit, *syntax.ArrayLit, *syntax.MapLit, *syntax.Range:
		bad("`$for` goes through what a type has, as in `Foo.fields`, or the parts of a text, as in `'a b'.fields()`")
	case *syntax.Ident:
		bad("write what of `" + x.Name + "` the `$for` goes through, such as `" + x.Name + ".fields`")
	case *syntax.Selector:
		c.mute++
		t := c.expr(x.X, nil)
		c.mute--
		if v, ok := t.(*typeValue); ok {
			t = v.T
		}
		u := deref(c.under(deref(t)))
		if !known(u) || has(t, isParam) {
			return
		}
		kind := Kind(0)
		n, ok := u.(*Named)
		if ok {
			o := c.w.decl(c.pkg, n)
			if o == nil || o.Lang != "" {
				return
			}
			kind = o.Kind
		}
		name := "`" + c.fmt(t) + "`"
		switch x.Sel.Name {
		case "fields":
			if kind != StructObj && kind != InterfaceObj {
				bad("only structs and interfaces have fields, and " + name + " is neither")
			}
		case "values":
			if kind != EnumObj {
				bad("only an enum has values, and " + name + " is not one")
			}
		case "variants":
			if kind != SumObj {
				bad("only a sum type has variants, and " + name + " is not one")
			}
		case "params":
			if _, isFn := u.(*Fn); !isFn {
				bad("only a function has parameters, and " + name + " is not one")
			}
		}
	}
}

// reflected checks the name in `x.$(name)`, which says what field it is. called tells that it is
// called, as a method.
func (c *checker) reflected(x *syntax.ComptimeSelector, called bool) {
	if called || c.silent() {
		return
	}
	switch n := x.Name.(type) {
	case *syntax.Ident:
		if c.unit.File.Src[n.Pos()-1] != '(' { // x.$name
			return
		}
	case *syntax.StringLit, *syntax.Lit, *syntax.Binary:
	default:
		return
	}
	c.rule(x.Name, Error, "comptime", "the name of a field comes from a `$for`, as in `x.$(field.name)`")
}

func isA[T any](x any) bool { _, ok := x.(T); return ok }

// computesTypes reports whether d, a function that runs while the code is compiled, makes a type or
// code.
func computesTypes(d *syntax.FnDecl) bool {
	if isA[*syntax.BadExpr](d.Ret) { // `type`, which is not one of those that a value has
		return true
	}
	id, ok := d.Ret.(*syntax.Ident)
	return ok && id.Name == "code"
}

// hollowTypes reports the types of d, a function of C, that say nothing of what they hold. V does not
// look for the others.
func (c *checker) hollowTypes(d *syntax.FnDecl) {
	var look func(x syntax.Expr)
	look = func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.Ident:
			if ofNothing(x) {
				c.typ(x)
			}
		case *syntax.ChanType:
			if x.Elem == nil && !x.Thread {
				c.typ(x)
			}
		case *syntax.PrefixType:
			look(x.X)
		case *syntax.ArrayType:
			look(x.Elem)
		}
	}
	for _, p := range d.Params {
		look(p.Type)
	}
	look(d.Ret)
}

// ofNothing reports whether x is the name of a list or a map without what it holds.
func ofNothing(x syntax.Expr) bool {
	id, ok := x.(*syntax.Ident)
	return ok && (id.Name == "map" || id.Name == "array")
}
