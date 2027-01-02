package sema

import (
	"cmp"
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
	around := c.around
	c.around = c.unsafe
	c.blockIn(s.Body, place{loop: c.place.loop, value: true, stays: true, unseen: c.place.unseen})
	c.defers, c.around = old, around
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
		if len(x.Args) == 0 || written(x.Args[0]) && c.textOf(x.Args[0].(*syntax.StringLit)) == "" {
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
		case strings.HasPrefix(strings.TrimSpace(c.unit.File.Src[x.Args[0].End():x.End()]), ","):
			bad(x, name+" takes one expression, without a comma after it")
		default:
			c.precomputes = true
			if c.typeless(x.Args[0]); !c.unrun[x] {
				c.atCompileTime(x.Args[0])
			}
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
			only := c.onlyNames
			c.onlyNames = 0 // it is wrong whatever the types are
			msg := "`$" + x.Name.Name + "` needs a text that is written there"
			if s != nil {
				msg += ", without any `${}`"
			}
			c.rule(x, Error, "comptime", msg)
			c.onlyNames = only
		}
		return
	}
	text := c.textOf(s)
	switch {
	case text == "":
	case c.given != nil && sev == Error: // only what is there for these types is read
		c.errorf(x, refused, text)
	case len(c.tparams) == 0:
		c.rule(x, sev, refused, text)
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
		} else if s, ok := a.(*syntax.StringLit); x.Name.Name != "embed_file" && (ok && len(s.Parts) > 0 || isA[*syntax.Binary](a) || isA[*syntax.Call](a)) {
			c.rule(a, Error, "comptime", name+" needs a path that is written there")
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
			if f.Runs() && !c.unrun[f] {
				for _, a := range x.Args {
					c.atCompileTime(a.X)
				}
				if !c.silent() {
					c.runsEarly(x)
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
		case *syntax.FnLit:
			for _, v := range n.Captures {
				look(v.Name)
			}
			return false
		case *syntax.Builtin, *syntax.EnumVal, *syntax.ComptimeSelector:
			return false
		case *syntax.Ident:
			o, _ := c.local(Plain(n.Name))
			if o != nil && (o.Kind == VarObj || o.Kind == ParamObj) && !o.Magic && int(o.Span.P) < x.Pos() {
				c.rule(n, Error, "comptime", "`"+n.Name+"` has no value while the code is compiled: only constants do")
			}
		case *syntax.Call:
			c.runsEarly(n)
		case *syntax.Postfix:
			c.failsEarly(n)
		}
		return true
	}
	told := c.told()
	if syntax.Walk(x, look); c.failed(told) || !c.ruled() {
		return
	}
	e := c.early()
	if x, ok := x.(syntax.Expr); ok {
		if syntax.Walk(x, e.look); e.does != "" && e.at != nil {
			what := "`" + c.unit.File.Src[e.at.Pos():e.at.End()] + "` "
			if strings.Contains(what, "\n") {
				what = "this "
			}
			c.rule(e.at, Error, "comptime", what+e.does+", and this is computed while the code is compiled")
		}
	}
}

// startsEarly reports whether something in x, the value of a constant, is for when the code is compiled: then V computes all of x. It
// keeps in c.unrun what V does not come to.
func (c *checker) startsEarly(x syntax.Expr) (starts bool) {
	if c.silent() {
		return false
	}
	e := c.early()
	dead := 0
	var look func(n syntax.Node) bool
	apart := func(n syntax.Node, runs bool) {
		if !runs {
			dead++
			defer func() { dead-- }()
		}
		syntax.Walk(n, look)
	}
	found := func(n syntax.Node) {
		if starts = true; dead > 0 {
			if c.unrun == nil {
				c.unrun = map[syntax.Node]bool{}
			}
			c.unrun[n] = true
		}
	}
	look = func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.FnLit, *syntax.Lambda:
			return false
		case *syntax.Call:
			if !isA[*syntax.ComptimeCall](n.Fn) && c.whileCompiling(n.Fn) {
				found(n)
			}
		case *syntax.ComptimeCall:
			if n.Runs() || n.Name.Name == "comptime" {
				found(n)
			}
		case *syntax.Unsafe:
			starts = starts || n.Comptime
		case *syntax.If:
			if n.Comptime {
				return true
			}
			runs := true
			for _, b := range n.Branches {
				var is any
				if b.Cond != nil {
					apart(b.Cond, runs)
					is = e.value(b.Cond)
				}
				apart(b.Body, runs && is != false)
				runs = runs && is != true
			}
			return false
		case *syntax.Binary:
			if n.Op == syntax.AndAnd || n.Op == syntax.OrOr {
				apart(n.X, true)
				apart(n.Y, e.value(n.X) != (n.Op == syntax.OrOr))
				return false
			}
		}
		return true
	}
	syntax.Walk(x, look)
	return starts
}

// allEarly reports what V cannot do while it compiles of x, the value of a constant that it computes then, of type t.
func (c *checker) allEarly(x syntax.Expr, t Type) {
	if !c.ruled() {
		return
	}
	if r, fails := t.(*Result); fails {
		c.rule(x, Error, "comptime", "this gives `"+c.fmt(r)+"`: unwrap it where it is computed, as in `"+c.unwrapped(x)+"`")
		return
	}
	e := c.early()
	e.whole = true
	if syntax.Walk(x, e.look); e.does == "" || e.at == nil {
		return
	}
	what := "`" + c.unit.File.Src[e.at.Pos():e.at.End()] + "` "
	if strings.Contains(what, "\n") {
		what = "this "
	}
	c.rule(e.at, Error, "comptime", what+e.does+", and all of this is computed while the code is compiled")
}

// leavesCompile reports what is computed in n while the code is compiled and cannot be in the program then: V writes
// the value there, and it has no way to write a function or a reference.
func (c *checker) leavesCompile(n syntax.Node) {
	if !c.ruled() {
		return
	}
	syntax.Walk(n, func(n syntax.Node) bool {
		x, ok := n.(syntax.Expr)
		if !ok {
			return true
		}
		of := x
		switch y := x.(type) {
		case *syntax.Unsafe:
			if !y.Comptime {
				return true
			}
		case *syntax.ComptimeCall:
			if y.Name.Name != "comptime" || len(y.Args) != 1 {
				return true
			}
			of = y.Args[0]
		case *syntax.Call, *syntax.Selector, *syntax.Index, *syntax.OrExpr, *syntax.Postfix:
			if !computes(x) {
				return true
			}
		default:
			return true
		}
		if slices.ContainsFunc(c.info.diags, func(d Diag) bool { return x.Pos() <= d.Span.Pos() && d.Span.End() <= x.End() && d.Severity == Error }) {
			return false
		}
		if r, failed := c.info.typeOf(of).(*Result); failed {
			c.rule(x, Error, "comptime", "this gives `"+c.fmt(r)+"`: unwrap it where it is computed, as in `"+c.unwrapped(x)+"`")
		} else if what := c.unwritable(c.info.typeOf(of)); what != "" {
			c.rule(x, Error, "comptime", "this is computed while the code is compiled, and "+what+" cannot be kept from then")
		}
		return false
	})
}

// unwrapped is how x, which gives a result, would be without it.
func (c *checker) unwrapped(x syntax.Expr) string {
	if of, ok := x.(*syntax.ComptimeCall); ok && len(of.Args) == 1 {
		return "$comptime(" + c.text(of.Args[0]) + "!)"
	}
	return c.text(x) + "!"
}

// computes reports whether x begins with a call that is made while the code is compiled, as in `$f().x`. V computes all of it then.
func computes(x syntax.Expr) bool {
	for {
		switch y := x.(type) {
		case *syntax.Call:
			x = y.Fn
		case *syntax.Selector:
			x = y.X
		case *syntax.Index:
			x = y.X
		case *syntax.OrExpr:
			x = y.X
		case *syntax.Postfix:
			x = y.X
		case *syntax.ComptimeCall:
			return y.Runs()
		default:
			return false
		}
	}
}

// unwritable tells what t is, if V cannot write its values in the program.
func (c *checker) unwritable(t Type) string {
	if t == nil || !known(t) {
		return ""
	}
	if t == Nil {
		return "an address"
	}
	switch u := c.under(t).(type) {
	case *Fn:
		return "a function"
	case *Fixed:
		if isA[*Fn](c.under(u.Elem)) {
			return "a function"
		}
	case *Named:
		if o := c.w.decl(c.pkg, u); o != nil && o.Kind == StructObj && len(u.Args) == 0 {
			for _, f := range c.w.info(o).fields {
				if f.Type != nil && isAddress(c.under(f.Type)) {
					return "a struct with a reference, which is `" + f.Name + "`,"
				}
			}
		}
	case *Pointer:
		return "a reference"
	case *Thread:
		return "a thread"
	case *Tuple:
		return "what gives several values"
	}
	if isAddress(c.under(t)) {
		return "an address"
	}
	return ""
}

// runsEarly reports the call x, that V makes while the code is compiled, of a function that does something where the
// program runs.
func (c *checker) runsEarly(x *syntax.Call) {
	named := func(x syntax.Expr) *syntax.Ident {
		switch x := x.(type) {
		case *syntax.Ident:
			return x
		case *syntax.ComptimeCall:
			return x.Name
		}
		return nil
	}
	for _, a := range x.Args {
		if a.Spread {
			c.rule(a, Error, "comptime", "`"+c.text(a)+"` gives the elements of a list, and V only does so when the program runs: this is computed while the code is compiled")
			return
		}
	}
	if sel, ok := x.Fn.(*syntax.Selector); ok {
		e := c.early()
		if on, text := e.value(sel.X).(string); text {
			e.callOn(on, c.w.Builtin.method("string", sel.Sel.Name), x.Args)
			c.doesEarly(sel.Sel, e.does)
			return
		}
		id := named(sel.X)
		if id == nil {
			return
		}
		if o, _ := c.local(Plain(id.Name)); o != nil {
			return
		}
		m, _ := c.module(Plain(id.Name))
		if asksMachine(c.env, m, sel.Sel.Name) {
			c.rule(sel, Error, "comptime", "`"+c.text(sel)+"` asks the machine where the program runs, and this is computed while the code is compiled")
		} else if m != nil && m.Key != "" {
			if p := c.w.from(c.pkg, m.Key); p != nil {
				c.doesEarly(sel, c.doesAtOnce(p.Lookup(Plain(sel.Sel.Name)), x.Args))
			}
		}
		return
	}
	id := named(x.Fn)
	if id == nil {
		return
	}
	switch id.Name {
	case "print", "println", "eprint", "eprintln", "exit":
		if o := c.lookupQuiet(id.Name); o != nil && o.Pkg == c.w.Builtin {
			c.rule(id, Error, "comptime", "`"+id.Name+"` is for when the program runs, and this is computed while the code is compiled: `$compile_warn('...')` tells something then")
		}
	case "panic":
		if o := c.lookupQuiet(id.Name); o != nil && o.Pkg == c.w.Builtin {
			c.rule(id, Error, "comptime", "this runs while the code is compiled, which ends there: `$compile_error('...')` says why")
		}
	case "main":
		c.rule(id, Error, "misplaced", "`main` cannot be called: it is where the program begins")
	default:
		o, _ := c.local(Plain(id.Name))
		if o == nil {
			o = c.pkg.Lookup(Plain(id.Name))
		}
		c.doesEarly(id, c.doesAtOnce(o, x.Args))
	}
}

// doesEarly reports fn, a function that is called while the code is compiled, for what it does, if that is not "".
func (c *checker) doesEarly(fn syntax.Expr, does string) {
	if does != "" {
		c.rule(fn, Error, "comptime", "`"+c.text(fn)+"` "+does+", and this is computed while the code is compiled")
	}
}

// asksMachine reports whether fn, of the module m, asks the system, which nothing does while the code is compiled.
func asksMachine(e *env, m *moduleRef, fn string) bool {
	if m == nil || m.Key == "" || capitalized(fn) {
		return false
	}
	switch m.Key {
	case e.w.Resolve(e.unit, "os"):
		return true
	case e.w.Resolve(e.unit, "runtime"):
		return !slices.Contains([]string{"is_32bit", "is_64bit", "is_big_endian", "is_little_endian"}, fn)
	case e.w.Resolve(e.unit, "time"):
		return !slices.Contains([]string{"is_leap_year", "days_in_month"}, fn) // V works those out
	}
	return false
}

// failsEarly reports x, a `?` or a `!` after a function that is called while the code is compiled, if there is no value then.
func (c *checker) failsEarly(x *syntax.Postfix) {
	call, ok := x.X.(*syntax.Call)
	if !ok || x.Op != syntax.Question && x.Op != syntax.Not || c.silent() {
		return
	}
	var o *Object
	switch fn := call.Fn.(type) {
	case *syntax.Ident, *syntax.ComptimeCall:
		if local, _ := c.local(called(fn)); local == nil {
			o = c.pkg.Lookup(called(fn))
		}
	case *syntax.Selector:
		if m, _ := c.module(called(fn.X)); m != nil && m.Key != "" {
			if p := c.w.from(c.pkg, m.Key); p != nil {
				o = p.Lookup(Plain(fn.Sel.Name))
			}
		}
	}
	e := c.early()
	if e.call(o, call.Args); e.does == "" && e.fails != "" {
		c.rule(call, Error, "comptime", "`"+c.text(call)+"` gives "+e.fails+", and this is computed while the code is compiled: say what to do then with `or { ... }`")
	}
}

// called is the name of x, a function or a module, with a `$` or without. It is "" if it is something else.
func called(x syntax.Expr) string {
	switch x := x.(type) {
	case *syntax.Ident:
		return Plain(x.Name)
	case *syntax.ComptimeCall:
		return Plain(x.Name.Name)
	}
	return ""
}

// doesAtOnce tells what o does when it is given args, by itself or through the functions that it calls, that nothing can while
// the code is compiled, as in "calls `println`". It is "" if there is nothing.
func (c *checker) doesAtOnce(o *Object, args []*syntax.Arg) string {
	e := c.early()
	e.call(o, args)
	return e.does
}

// comptimeBlock checks the block of a `$comptime { ... }`, which ends in its value.
func (c *checker) comptimeBlock(x *syntax.Unsafe) {
	c.precomputes = true
	n := len(x.Body.Stmts)
	if n == 0 || !isA[*syntax.ExprStmt](x.Body.Stmts[n-1]) {
		at := int32(x.Body.End()) - 1
		c.rule(syntax.Span{P: at, E: at + 1}, Error, "comptime", "a `$comptime` block ends in a value, which is what it gives")
		return
	}
	c.atCompileTime(x.Body)
}

// platforms are the flags that V sets for what it compiles for and with.
var platforms = strings.Fields(`windows linux macos darwin mac android termux ios freebsd openbsd netbsd dragonfly solaris qnx haiku serenity vinix
	bsd x64 x32 amd64 arm64 aarch64 i386 arm32 rv64 rv32 little_endian big_endian gcc tinyc clang mingw msvc cplusplus`)

// cStandard is the name that only a `$if` knows, for the standard of C that the program is compiled with: 'gnu11' if
// nobody asks for another one.
const cStandard = "c_std"

// flag reports what cond, a condition of a `$if` that V gets to, has where only a flag, a type or a comparison can be.
func (c *checker) flag(cond syntax.Expr) {
	other := func(x syntax.Expr) {
		c.rule(x, Error, "condition", "the condition of a `$if` is a flag, a type or a comparison")
	}
	switch x := cond.(type) {
	case *syntax.Paren:
		c.flag(x.X)
	case *syntax.Unary:
		if x.Op == syntax.Not {
			c.flag(x.X)
		}
	case *syntax.Binary:
		switch x.Op {
		case syntax.AndAnd, syntax.OrOr:
			c.flag(x.X)
			c.flag(x.Y)
		case syntax.KwIs, syntax.NotIs:
			c.hasType(x.X)
		case syntax.Plus, syntax.Minus, syntax.Star, syntax.Slash, syntax.Percent, syntax.Power, syntax.Amp, syntax.Pipe, syntax.Caret, syntax.Shl, syntax.Shr, syntax.UShr:
			other(x)
		}
	case *syntax.Lit:
		if x.Kind != syntax.KwTrue && x.Kind != syntax.KwFalse {
			other(x)
		}
	case *syntax.StringLit, *syntax.Unsafe, *syntax.If, *syntax.Match, *syntax.OrExpr, *syntax.StructLit, *syntax.ArrayLit, *syntax.MapLit:
		other(x)
	case *syntax.Index, *syntax.Selector, *syntax.Call:
		root, ok := beginning(x).(*syntax.Ident)
		if ok && Plain(root.Name) == c.pkg.Name || c.unfixed(x, anIf) || !isA[*syntax.Selector](x) || ok && slices.Contains(c.tparams, root.Name) {
			break
		}
		if t := c.typeQuietly(x); known(t) && c.under(t) != Bool {
			c.rule(x, Error, "mismatch", "a `$if` needs a `bool`, not `"+c.fmt(settle(t))+"`")
		}
	case *syntax.Ident:
		o := c.variable(x)
		if o == nil {
			o = c.lookupQuiet(Plain(x.Name))
		}
		switch {
		case o == nil && x.Name == cStandard:
			c.rule(x, Error, "condition", "`"+x.Name+"` is a text: compare it with one, such as `"+x.Name+" == 'gnu11'`")
		case slices.Contains(c.tparams, x.Name) || o == nil && basics[x.Name] == nil || project.Knows(x.Name):
		case o == nil || o.Kind != VarObj && o.Kind != ParamObj && o.Kind != ConstObj:
			other(x)
		case !c.unfixed(x, anIf):
			if t := c.typeQuietly(x); known(t) && c.under(t) != Bool {
				c.rule(x, Error, "mismatch", "a `$if` needs a `bool`, not `"+c.fmt(settle(t))+"`")
			}
		}
	case *syntax.Postfix:
		if id, ok := x.X.(*syntax.Ident); ok && x.Op == syntax.Question && slices.Contains(platforms, id.Name) {
			c.rule(x, Warning, "condition", "with a `?` this is a flag given with `-d "+id.Name+"`: leave it out to ask what V compiles for")
		} else if x.Op == syntax.Not {
			other(x)
		}
	}
}

// hasType reports x, whose type a `$if` asks for, if it is none of what V looks at for that.
func (c *checker) hasType(x syntax.Expr) {
	switch y := x.(type) {
	case *syntax.Lit, *syntax.StringLit, *syntax.Index:
		c.rule(x, Error, "comptime", "a `$if` asks for the type of a type parameter or a variable: keep this in one first")
	case *syntax.Ident, *syntax.Selector:
		if c.constantNamed(y) != nil {
			c.rule(y, Error, "comptime", "a `$if` asks for the type of a type parameter or a variable, not of a constant")
		}
	case *syntax.Call:
		if id, ok := y.Fn.(*syntax.Ident); ok && !c.whileCompiling(id) {
			c.rule(x, Error, "comptime", "a `$if` asks for the type of a type parameter or a variable: keep this in one first")
		}
	}
}

// givesNothing reports x, a `$if` that has to give a value, if no branch of it is compiled.
func (c *checker) givesNothing(x *syntax.If) {
	if c.silent() || len(c.tparams) > 0 {
		return
	}
	for _, b := range x.Branches {
		if b.Cond != nil && ofTypes(c.unit.File.Src[b.Cond.Pos():b.Cond.End()]) {
			return
		}
		if b.Cond == nil || condTruth(b.Cond, c.w.Target) == project.Yes {
			if b.Body != nil {
				c.emptyBranch(b.Body)
			}
			return
		}
	}
	c.rule(syntax.Span{P: int32(x.Pos()), E: int32(x.Branches[0].Cond.End())}, Error, "comptime", "this `$if` gives no value here: add an `$else`")
}

// emptyBranch reports the block b, which is what V compiles of something that has to give a value, if it is empty.
func (c *checker) emptyBranch(b *syntax.Block) {
	if len(b.Stmts) == 0 {
		c.rule(b, Error, "comptime", "this is the branch that V compiles here, and it gives no value")
	}
}

// matchesNothing is givesNothing for a `$match` of a literal, of the system or of the backend that V compiles for. V itself breaks with one.
func (c *checker) matchesNothing(x *syntax.Match) {
	if c.silent() || len(c.tparams) > 0 {
		return
	}
	b, known := c.decided(x)
	if b != nil {
		c.emptyBranch(b.Body)
	} else if known {
		c.rule(syntax.Span{P: int32(x.Pos()), E: int32(x.Subject.End())}, Error, "comptime", "this `$match` gives no value here: add an `$else`")
	}
}

// decided returns the branch of x, a `$match`, that V takes here, if there is one. known is false if only V can tell.
func (c *checker) decided(x *syntax.Match) (b *syntax.MatchBranch, known bool) {
	var subject string
	switch s := x.Subject.(type) {
	case *syntax.Ident:
		switch s.Name {
		case "@OS":
			subject = c.w.Target.OS
		case "@BACKEND":
			subject = cmp.Or(c.w.Target.Backend, "c")
		default:
			return nil, false
		}
	case *syntax.Lit, *syntax.StringLit:
		subject = strings.Trim(c.text(s), "'\"")
	default:
		return nil, false
	}
	for _, b := range x.Branches {
		if b.Else {
			return b, true
		}
		for _, cond := range b.Conds {
			switch cond.(type) {
			case *syntax.Lit, *syntax.StringLit:
			default:
				return nil, false
			}
			if strings.Trim(c.text(cond), "'\"") == subject {
				return b, true
			}
		}
	}
	return nil, true
}

// hasNone reports whether neither the type t nor its values have something called name, for sure.
func (c *checker) hasNone(t Type, name string) bool {
	for _, call := range []bool{false, true} {
		if _, f := c.static(t, name, call); f != absent {
			return false
		}
		if _, f := c.find(t, Plain(name), call); f != absent {
			return false
		}
	}
	return !c.memberElsewhere(t, Plain(name))
}

// goesThrough reports what a `$for` cannot go through. t is the type that x names, or that of x.
func (c *checker) goesThrough(s *syntax.ForIn) {
	bad := func(msg string) { c.rule(s.X, Error, "comptime", msg) }
	switch x := s.X.(type) {
	case *syntax.Lit, *syntax.StringLit, *syntax.ArrayLit, *syntax.MapLit, *syntax.Range, *syntax.Index:
		bad("`$for` goes through what a type has, as in `Foo.fields`, or the parts of a text, as in `'a b'.fields()`")
	case *syntax.Call:
		if sel, ok := x.Fn.(*syntax.Selector); !ok || sel.Sel.Name != "split" && sel.Sel.Name != "split_any" && sel.Sel.Name != "fields" {
			bad("of a call, `$for` only goes through what `split`, `split_any` and `fields` give of a text")
		} else if o := c.variable(bare(sel.X)); !c.isFixed(sel.X) || slices.ContainsFunc(x.Args, func(a *syntax.Arg) bool { return !c.isFixed(a.X) }) || o != nil && o.Kind == ParamObj {
			bad("`" + c.text(sel.X) + "` is not known while the program is compiled, which the `$for` needs")
		}
	case *syntax.Ident:
		bad("write what of `" + x.Name + "` the `$for` goes through, such as `" + x.Name + ".fields`")
	case *syntax.EnumVal:
		if x.Name.Name != "" {
			bad("write before the dot of what the `$for` goes through `" + x.Name.Name + "`, as in `Foo.fields`")
		}
	case *syntax.Selector:
		if of, ok := x.X.(*syntax.Selector); ok && of.Sel.Name != "" && !c.silent() {
			if t, ok := c.asType(of.X); ok && known(t) && c.hasNone(t, of.Sel.Name) {
				c.errorf(of.Sel, "no-member", "`"+c.fmt(t)+"` has no `"+of.Sel.Name+"`")
				return
			}
		}
		if id, ok := x.X.(*syntax.Ident); ok && id.Name != "" && !isCapital(id.Name[0]) && !c.silent() && c.given == nil && c.raw == nil {
			c.anew(func() { c.expr(id, nil) })
		}
		if id, ok := x.X.(*syntax.Ident); ok && isCapital(id.Name[0]) && (!looksGeneric(id.Name) || len(c.tparams) == 0) && !c.silent() && c.given == nil && c.raw == nil {
			c.anew(func() { c.typ(id) })
		}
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

// anew runs f, which reads something that is also read elsewhere, only for what it reports.
func (c *checker) anew(f func()) {
	n := len(c.info.uses)
	f()
	c.info.uses = c.info.uses[:n]
}

// asksNow checks x, the condition of a `$if`, for what V asks only of all of it: that the names are there.
// Anything else that is not known makes the condition false for V.
func (c *checker) asksNow(x syntax.Expr) {
	if c.silent() || c.given != nil || c.raw != nil {
		return
	}
	if !c.decidable(x) {
		return
	}
	switch y := x.(type) {
	case *syntax.Ident:
		name := Plain(y.Name)
		if o, _ := c.local(name); o == nil && name != cStandard && c.pkg.Lookup(name) == nil && !project.Knows(name) && c.w.Target.Flag(name) == project.Maybe && !slices.Contains(c.tparams, name) {
			c.rule(y, Warning, "undefined", "V knows no flag `"+y.Name+"`, so this compiles only with `-d "+y.Name+"`: a `?` after it takes it as false without that, as in `$if "+y.Name+" ?`")
		}
	case *syntax.Binary:
		if y.Op != syntax.KwIs && y.Op != syntax.NotIs {
			c.fixedNow(y)
			return
		}
		root := y.X
		for sel, ok := root.(*syntax.Selector); ok; sel, ok = root.(*syntax.Selector) {
			root = sel.X
		}
		if id, ok := root.(*syntax.Ident); ok && looksGeneric(id.Name) && !slices.Contains(c.tparams, id.Name) && c.variable(id) == nil {
			c.rule(id, Error, "undefined", "undefined name `"+id.Name+"`")
		} else if ok && !slices.Contains(c.tparams, id.Name) {
			c.anew(func() { c.expr(id, nil) })
		}
		c.asksType(y.Y)
	}
}

// asksType checks the type x in a condition like `T is x`.
func (c *checker) asksType(x syntax.Expr) {
	named := x
	if p, ok := named.(*syntax.PrefixType); ok && (p.Op == syntax.Question || p.Op == syntax.Amp) {
		named = p.X
	}
	id, ok := named.(*syntax.Ident)
	if sel, isSel := named.(*syntax.Selector); isSel {
		id, ok = sel.X.(*syntax.Ident)
	}
	if ok && slices.Contains(c.tparams, id.Name) {
		if c.info != nil && !slices.ContainsFunc(c.info.uses[max(0, len(c.info.uses)-8):], func(u Use) bool { return u.Span == id.Span }) {
			c.useParam(id)
		}
		if sel, isSel := named.(*syntax.Selector); isSel && sel.Sel.Name != "" && !capitalized(sel.Sel.Name) && (sel.Sel.Name == "name" || !slices.Contains(typeParts, sel.Sel.Name)) {
			c.rule(sel.Sel, Error, "unknown-type", "`"+c.text(sel)+"` is not a type: of `"+id.Name+"` there are `"+id.Name+".unaliased_typ`, `"+id.Name+".element_type`, `"+id.Name+".pointee_type` and the like")
		}
	} else if ok {
		c.anew(func() {
			defer func(old syntax.Expr) { c.branch = old }(c.branch)
			c.branch = id
			c.typ(x)
		})
	}
}

// asksWhole is asksType for the type of a field or a method that a `$for` goes through, where no letter stands
// for a part of it.
func (c *checker) asksWhole(x syntax.Expr) {
	switch x := x.(type) {
	case *syntax.ArrayType, *syntax.MapType, *syntax.ChanType, *syntax.FnType, *syntax.PrefixType:
		defer func(old bool) { c.exact = old }(c.exact)
		c.exact = true
		c.anew(func() { c.typ(x) })
	default:
		c.asksType(x)
	}
}

// fixedNow reports what x, which compares, has on its sides and V does not know while it compiles.
func (c *checker) fixedNow(x syntax.Expr) {
	y, ok := x.(*syntax.Binary)
	if !ok {
		return
	}
	switch y.Op {
	case syntax.AndAnd, syntax.OrOr:
		c.fixedNow(y.X)
		c.fixedNow(y.Y)
	case syntax.Eq, syntax.Ne, syntax.Lt, syntax.Gt, syntax.Le, syntax.Ge:
		if c.asksPart(y.X) || c.asksPart(y.Y) || isA[*syntax.Ident](y.X) && c.dataOf(y.X.(*syntax.Ident)) != "" && c.namesType(y.Y) {
			return // it is that of a field, which comparesOdd looks at
		}
		if !c.unfixed(y.X, anIf) && !c.unfixed(y.Y, anIf) && !c.neverAlike(y.X, y.Y) {
			c.sameDigits(y, y.X, y.Y)
		}
	case syntax.KwIn, syntax.NotIn:
		if list, ok := y.Y.(*syntax.ArrayLit); ok && c.numbersType(y.X) {
			c.rule(y.X, Error, "comptime", "V does not look for the number of a type in a list while it compiles: compare it with each one, with `==`")
		} else if ok {
			for _, e := range list.Elems {
				if c.neverAlike(y.X, e) {
					break
				}
			}
		} else if !c.isFixed(y.Y) {
			c.rule(y.Y, Error, "comptime", "V only looks for a value while it compiles in a list that is written here, or in a text")
		}
	}
}

// asksPart reports whether x is the type of a field, of what a method returns or the like, in a `$for` that goes through them.
func (c *checker) asksPart(x syntax.Expr) bool {
	sel, ok := x.(*syntax.Selector)
	if !ok || sel.Sel.Name != "typ" && sel.Sel.Name != "unaliased_typ" && sel.Sel.Name != "return_type" {
		return false
	}
	id, ok := beginning(x).(*syntax.Ident)
	return ok && c.dataOf(id) != ""
}

// neverAlike reports y, which is compared with x, if they are values of different types. V compares how they are written.
func (c *checker) neverAlike(x, y syntax.Expr) bool {
	kind := func(x syntax.Expr) scalar {
		if c.numbersType(x) {
			return aCount
		}
		return c.scalarOf(x, 0)
	}
	a, b := kind(x), kind(y)
	if a <= aLiteral || b <= aLiteral || a == b {
		return false
	}
	shown := func(x syntax.Expr, is scalar) string {
		if t := c.typeQuietly(x); known(t) || is != aText {
			return c.fmt(settle(t))
		}
		return "string"
	}
	c.rule(y, Error, "mismatch", "this is a `"+shown(y, b)+"`, and `"+c.text(x)+"` is a `"+shown(x, a)+"`")
	return true
}

// sameDigits reports at if x and y are one number written in two ways.
func (c *checker) sameDigits(at syntax.Node, x, y syntax.Expr) {
	a, b := c.digits(x), c.digits(y)
	n, err := strconv.ParseInt(a, 0, 64)
	if m, wrong := strconv.ParseInt(b, 0, 64); a != b && n == m && err == nil && wrong == nil {
		c.rule(at, Error, "comptime", "V compares numbers as they are written while it compiles: `"+a+"` and `"+b+"` are not the same for it")
	}
}

// digits returns how the number is written that x is, or that it is a constant for.
func (c *checker) digits(x syntax.Expr) string {
	for range 20 {
		switch y := x.(type) {
		case *syntax.Lit:
			if y.Kind == syntax.Number {
				return y.Text
			}
			return ""
		case *syntax.Ident:
			o := c.variable(y)
			if o == nil {
				o = c.lookupQuiet(Plain(y.Name))
			}
			if o == nil || o.Mut {
				return ""
			}
			x = c.madeOf(o)
		default:
			return ""
		}
	}
	return ""
}

// These are what asks of a value while the program runs.
const (
	anIf   = "an `if`"
	aMatch = "a `match`"
)

// unfixed reports x, a side of a comparison in a `$if` or what a `$match` is for, if V does not know its value while it
// compiles. Of what it does not understand it only says that they are not the same. in is how that is without the `$`.
func (c *checker) unfixed(x syntax.Expr, in string) bool {
	instead := "use " + in + " without the `$`"
	no := func(at syntax.Node, why string) bool {
		c.rule(at, Error, "comptime", why)
		return true
	}
	if c.numbersType(x) {
		return false
	}
	switch y := x.(type) {
	case *syntax.Paren:
		if c.isFixed(y) && strings.Contains(c.text(y), "..") { // it computes all then, and compares how it is written if not
			return false
		}
		return no(y, "V takes no parentheses around what a `$if` compares: leave them out")
	case *syntax.Unary:
		if y.Op == syntax.Minus && !isA[*syntax.Lit](y.X) {
			return no(y, "V does not compute `"+c.text(y)+"` while it compiles: "+instead)
		}
		return false
	case *syntax.ComptimeCall:
		if n := y.Name.Name; n == "env" || n == "d" {
			return no(y, "V does not compare what this gives: give it a name first, as in `const name = "+c.text(y)+"`")
		}
	case *syntax.Binary:
		if c.isFixed(y) && strings.Contains(c.text(y), "..") { // as above
			return false
		}
		return no(y, "V does not compute `"+c.text(y)+"` while it compiles: "+instead+", or write what it gives")
	case *syntax.StringLit:
		if len(y.Parts) > 0 {
			return no(y, "V does not know what this text has inside while it compiles: "+instead)
		}
		return false
	case *syntax.Index:
		if c.isFixed(y) {
			return false
		}
		r, ok := y.Args[0].(*syntax.Range)
		switch {
		case !ok:
			return no(y, "V takes no element of anything while it compiles: "+instead)
		case r.Lo == nil && c.isFixed(y.X):
			return no(y, "V only takes a part of a text while it compiles if it says where it begins, as in `[0..n]`")
		}
		return no(y, "V only takes a part of a text while it compiles, and where it begins and ends has to be known: "+instead)
	case *syntax.Call:
		if id, ok := y.Fn.(*syntax.Ident); ok && !c.whileCompiling(id) {
			return no(y, "V does not call `"+c.text(id)+"` while it compiles: "+instead)
		}
	case *syntax.Selector:
		if o := c.constantOfType(y); o != nil {
			return !c.isFixed(y) && no(y, "the value of `"+c.text(y)+"` is not known while the program is compiled: "+instead)
		}
		if id, ok := y.X.(*syntax.Ident); ok && c.variable(id) == nil {
			if m, _ := c.env.module(Plain(id.Name)); m != nil && c.at(m.Key) != nil && y.Sel.Name != "" {
				switch o := c.constantIn(y); {
				case o != nil && in == aMatch:
					return no(y, "a `$match` only knows the constants of this module: "+instead)
				case o != nil && !c.isFixed(y):
					return no(y, "the value of `"+c.text(y)+"` is not known while the program is compiled: "+instead)
				case o == nil && c.at(m.Key).Lookup(Plain(y.Sel.Name)) == nil:
					c.errorf(y, "undefined", "module `"+id.Name+"` has no `"+y.Sel.Name+"`")
					return true
				case o == nil:
					return no(y, "of a module, V only knows the constants while it compiles: "+instead)
				}
				return false
			}
		}
	}
	root := beginning(x)
	if _, isName := root.(*syntax.Ident); !isName && root != x && !c.isFixed(x) {
		return no(x, "V does not compute this while it compiles: "+instead)
	}
	o := c.variable(root)
	constant := false
	if id, ok := root.(*syntax.Ident); ok && o == nil {
		if slices.Contains(c.tparams, id.Name) || strings.HasPrefix(id.Name, "@") {
			return false
		}
		o = c.lookupQuiet(Plain(id.Name))
		constant = o != nil && o.Kind == ConstObj
		if o == nil && id.Name == cStandard {
			if in == aMatch {
				return no(x, "a `$match` does not know `"+id.Name+"`: use a `$if`")
			}
			return false
		}
		if o == nil && root == x && !project.Knows(id.Name) && c.w.Target.Flag(id.Name) == project.Maybe {
			c.errorf(id, "undefined", "undefined name `"+id.Name+"`")
			return true
		}
	}
	if o == nil || !constant && o.Kind != VarObj || !constant && c.unstable(root, o) {
		return o != nil && !constant && o.Kind == VarObj
	}
	if init := c.madeOf(o); init != nil && !c.isFixed(init) {
		if !constant {
			instead = "use a constant, or " + in + " without the `$`"
		}
		return no(root, "the value of `"+o.Name+"` is not known while the program is compiled: "+instead)
	}
	return false
}

// numbersType reports whether x is the number that V gives to a type, as in `typeof[T]().idx`, which it knows while it
// compiles. It also computes with that of a variable whose type changes, as in `int(typeof(x).idx) >> 16`.
func (c *checker) numbersType(x syntax.Expr) bool {
	number := func(x syntax.Expr) (ok, changes bool) {
		sel, ok := x.(*syntax.Selector)
		if !ok || sel.Sel.Name != "idx" {
			return false, false
		}
		of, ok := sel.X.(*syntax.Builtin)
		if !ok || of.Kind != syntax.KwTypeOf || len(of.Args) != 1 {
			return false, false
		}
		if strings.HasPrefix(strings.TrimPrefix(c.unit.File.Src[of.P:], "$"), "typeof[") {
			return true, false
		}
		o := c.variable(of.Args[0])
		changes = o != nil && has(o.Type, isParam)
		return changes, changes
	}
	if ok, _ := number(x); ok {
		return true
	}
	one := false
	var computes func(x syntax.Expr) bool
	computes = func(x syntax.Expr) bool {
		switch y := x.(type) {
		case *syntax.Paren:
			return computes(y.X)
		case *syntax.Lit:
			return y.Kind == syntax.Number
		case *syntax.Binary:
			switch y.Op {
			case syntax.Pipe, syntax.Caret, syntax.Amp, syntax.Shl, syntax.Shr, syntax.Plus, syntax.Minus, syntax.Star, syntax.Slash, syntax.Percent:
				return computes(y.X) && computes(y.Y)
			}
			return false
		case *syntax.Call:
			id, ok := y.Fn.(*syntax.Ident)
			return ok && id.Name == "int" && len(y.Args) == 1 && computes(y.Args[0].X)
		}
		_, changes := number(x)
		one = one || changes
		return changes
	}
	return computes(x) && one
}

// constantNamed returns the constant of this module that x names, by itself or after its type.
func (c *checker) constantNamed(x syntax.Expr) *Object {
	var o *Object
	switch x := x.(type) {
	case *syntax.Ident:
		if c.variable(x) == nil {
			o = c.lookupQuiet(Plain(x.Name))
		}
	case *syntax.Selector:
		if o = c.constantOfType(x); o != nil && !c.pkg.SameModule(o.Pkg) {
			return nil
		}
	}
	if o == nil || o.Kind != ConstObj {
		return nil
	}
	return o
}

// constantIn returns the constant of another module, or of a type, that x names, if it is one.
func (c *checker) constantIn(x *syntax.Selector) *Object {
	if o := c.constantOfType(x); o != nil {
		return o
	}
	id, ok := x.X.(*syntax.Ident)
	if !ok || c.variable(id) != nil {
		return nil
	}
	m, _ := c.env.module(Plain(id.Name))
	if m == nil || c.at(m.Key) == nil {
		return nil
	}
	if o := c.at(m.Key).Lookup(Plain(x.Sel.Name)); o != nil && o.Kind == ConstObj {
		return o
	}
	return nil
}

// madeOf returns what the variable or the constant o is declared with.
func (c *checker) madeOf(o *Object) syntax.Expr {
	if o.Kind == ConstObj {
		if spec, ok := o.Node.(*syntax.ConstSpec); ok {
			return spec.Value
		}
		return nil
	}
	return c.initializer(o)
}

// beginning returns what the fields, the methods and the elements that x names are of.
func beginning(x syntax.Expr) syntax.Expr {
	for {
		switch y := x.(type) {
		case *syntax.Selector:
			x = y.X
		case *syntax.Index:
			x = y.X
		case *syntax.Call:
			sel, ok := y.Fn.(*syntax.Selector)
			if !ok {
				return x
			}
			x = sel.X
		default:
			return x
		}
	}
}

// decidable reports what a condition of a `$if` compares that V never knows while it compiles, x or a part of it.
func (c *checker) decidable(x syntax.Expr) bool {
	switch y := x.(type) {
	case *syntax.Paren:
		return c.decidable(y.X)
	case *syntax.Unary:
		return y.Op != syntax.Not || c.decidable(y.X)
	case *syntax.Binary:
		switch y.Op {
		case syntax.AndAnd, syntax.OrOr:
			return c.decidable(y.X) && c.decidable(y.Y)
		case syntax.KwIs, syntax.NotIs:
			if of, ok := bare(y.X).(*syntax.Builtin); ok && of.Kind == syntax.KwTypeOf && len(of.Args) == 1 {
				defer c.evenSeveral()()
				c.rule(of, Error, "comptime", "a `$if` asks for the type of a value with its name alone, as in `$if "+c.typeAs(of.Args[0])+" is "+c.text(y.Y)+"`")
				return false
			}
			return true
		case syntax.Eq, syntax.Ne, syntax.Lt, syntax.Gt, syntax.Le, syntax.Ge, syntax.KwIn, syntax.NotIn:
			in := y.Op == syntax.KwIn || y.Op == syntax.NotIn
			is := ""
			switch y.Op {
			case syntax.Ne:
				is = "!is "
			case syntax.Eq:
				is = "is "
			}
			return c.knownNow(y.X, in, is, y.Y) && (isA[*syntax.ArrayLit](y.Y) || c.knownNow(y.Y, false, "", nil))
		}
	case *syntax.Call:
		return c.knownNow(x, false, "", nil)
	case *syntax.Ident:
		how := ""
		if slices.Contains(c.tparams, y.Name) {
			how = y.Name
		} else if kind := c.dataOf(y); kind == "FieldData" || kind == "VariantData" {
			how = y.Name + ".typ"
		} else if kind == "" {
			return true
		}
		c.noCondition(x, how)
		return false
	case *syntax.Selector:
		of, ok := y.X.(*syntax.Ident)
		if name := y.Sel.Name; ok && (name == "typ" || name == "unaliased_typ" || name == "return_type") && c.dataOf(of) != "" {
			c.noCondition(x, c.text(x))
			return false
		}
		if y.Sel.Name != "" && (ok && slices.Contains(c.tparams, of.Name) || c.lacksOfType(y)) {
			c.noCondition(x, "")
			return false
		}
		if o := c.constantOfType(y); o != nil && c.typeQuietly(y) == Bool {
			return c.knownNow(x, false, "", nil)
		}
	}
	return true
}

// lacksOfType reports whether x names something after a type that does not have it.
func (c *checker) lacksOfType(x *syntax.Selector) bool {
	o := c.typeAt(x.X)
	if o == nil {
		return false
	}
	_, f := c.static(named(o, nil), x.Sel.Name, false)
	return f == absent
}

// noCondition reports x, the whole condition of a `$if`, which is no `bool`. how is what can be asked for a type, if there is that.
func (c *checker) noCondition(x syntax.Expr, how string) {
	defer c.evenSeveral()()
	if how != "" {
		how = ": ask for a type, as in `$if " + how + " is int`"
	}
	c.rule(x, Error, "comptime", "`"+c.text(x)+"` is not true or false"+how)
}

// knownNow reports x, which is compared with y, unless V may know it while it compiles. in tells that it is the left side of an
// `in`, and is how to ask for a type instead, if that is what it is compared with.
func (c *checker) knownNow(x syntax.Expr, in bool, is string, y syntax.Expr) bool {
	x = bare(x)
	no := func(hint string) bool {
		if hint == "" {
			hint = "use an `if` without the `$`"
		}
		defer c.evenSeveral()()
		c.rule(x, Error, "comptime", "V does not know this while it compiles: "+hint)
		return false
	}
	ask := func(of string) string { // `T.name == 'int'`
		if s, ok := bare(y).(*syntax.StringLit); ok && y != nil && is != "" && len(s.Parts) == 0 && c.textOf(s) != "" {
			return "ask for the type, as in `$if " + of + " " + is + c.textOf(s) + "`"
		}
		return ""
	}
	worked := false // the number of a value of an enum is for something else than a comparison
	syntax.Walk(x, func(n syntax.Node) bool {
		if s, ok := n.(*syntax.Selector); ok && n != syntax.Node(x) && s.Sel.Name == "value" {
			if id, ok := s.X.(*syntax.Ident); ok && c.dataOf(id) == "EnumData" {
				worked = true
			}
		}
		return !worked
	})
	if worked {
		return no("")
	}
	switch z := x.(type) {
	case *syntax.Builtin:
		if z.Kind == syntax.KwSizeOf && len(z.Args) == 1 {
			of, ok := z.Args[0].(*syntax.Ident)
			return ok && slices.Contains(c.tparams, of.Name) || no("") // V knows that of many types then
		}
	case *syntax.Ident:
		if slices.Contains(c.tparams, z.Name) && is != "" {
			return no("ask for the type, as in `$if " + z.Name + " " + is + c.text(y) + "`")
		}
	case *syntax.ComptimeSelector:
		return no("")
	case *syntax.Binary:
		if id, ok := beginning(z.X).(*syntax.Ident); ok && z.Op == syntax.Plus && c.dataOf(id) != "" {
			return no("")
		}
	}
	root := beginning(x)
	if o := c.variable(root); o != nil && o.Kind == ParamObj && len(c.tparams) > 0 && !in {
		return no("")
	}
	sel, ok := firstOf(x)
	if !ok {
		return true
	}
	if !slices.Contains(typeParts, sel.Sel.Name) && sel.Sel.Name != "" {
		of, named := sel.X.(*syntax.Ident)
		if _, ok := c.asType(sel.X); ok && !(named && slices.Contains(c.tparams, of.Name)) { // V takes it, and never finds what it is
			return no("")
		}
	}
	switch of := sel.X.(type) {
	case *syntax.Builtin:
		if of.Kind == syntax.KwTypeOf && sel.Sel.Name == "name" && len(of.Args) == 1 {
			if sel == x {
				return no(ask(c.typeAs(of.Args[0])))
			}
			return no("")
		}
	case *syntax.Ident:
		name := sel.Sel.Name
		if slices.Contains(c.tparams, of.Name) && name != "" {
			switch {
			case sel != x:
				return no("")
			case in && slices.Contains(typeParts, name) && (name != "name" || isA[*syntax.ArrayLit](bare(y))), name == "indirections":
				return true
			case name == "name":
				return no(ask(of.Name))
			}
			return no("")
		}
		switch kind := c.dataOf(of); {
		case kind == "":
		case name == "attrs" && (kind == "FieldData" || kind == "EnumData"), name == "value" && y != nil && isA[*syntax.EnumVal](bare(y)):
			return no("")
		case name == "typ" && sel != x && c.text(x) == c.text(sel)+".name":
			return no(ask(c.text(sel)))
		case name == "name" && !c.computes(x, sel):
			return no("")
		}
	}
	return true
}

// dataOf returns the name of the type of x if it is what a `$for` gives, such as FieldData, and nothing if it is not.
func (c *checker) dataOf(x *syntax.Ident) string {
	n, ok := c.under(c.typeQuietly(x)).(*Named)
	if !ok || n.Pkg != c.w.Builtin.Key || c.variable(x) == nil {
		return ""
	}
	return n.Name
}

// computes reports whether V computes x, something of the text that of is, while it compiles.
func (c *checker) computes(x syntax.Expr, of *syntax.Selector) bool {
	for x != syntax.Expr(of) {
		switch y := x.(type) {
		case *syntax.Call:
			sel, ok := y.Fn.(*syntax.Selector)
			if !ok || !slices.Contains(nowMethods, sel.Sel.Name) {
				return false
			}
			x = sel.X
		case *syntax.Selector:
			if y.Sel.Name != "len" && y.Sel.Name != "" {
				return false
			}
			x = y.X
		default:
			return false
		}
	}
	return true
}

// evenSeveral lets what is wrong for any of the types that severally speaks of be reported, until the function it
// returns is called.
func (c *checker) evenSeveral() (done func()) {
	old := c.onlyNames
	c.onlyNames = 0
	return func() { c.onlyNames = old }
}

// typeAs returns what the condition of a `$if` calls the type of x.
func (c *checker) typeAs(x syntax.Expr) string {
	if s, ok := x.(*syntax.ComptimeSelector); ok {
		if name, ok := s.Name.(*syntax.Selector); ok && name.Sel.Name == "name" {
			return c.text(name.X) + ".typ"
		}
	}
	return c.text(x)
}

// firstOf returns the field that is next to what x begins with.
func firstOf(x syntax.Expr) (*syntax.Selector, bool) {
	var last *syntax.Selector
	for {
		switch y := x.(type) {
		case *syntax.Selector:
			last, x = y, y.X
		case *syntax.Index:
			x = y.X
		case *syntax.Call:
			x = y.Fn
		default:
			return last, last != nil
		}
	}
}

// unstable reports x, the variable o, if it can change.
func (c *checker) unstable(x syntax.Expr, o *Object) bool {
	if !o.Mut || o.Magic {
		return false
	}
	c.rule(x, Error, "comptime", "`"+o.Name+"` is `mut`, so its value is not known while the program is compiled")
	return true
}

// initializer returns what the variable o of this function was declared with, if it is the only one there.
func (c *checker) initializer(o *Object) (init syntax.Expr) {
	b, ok := o.Node.(*syntax.Binding)
	if !ok || c.fn == nil {
		return nil
	}
	for _, s := range c.fn.body {
		syntax.Walk(s, func(n syntax.Node) bool {
			if d, ok := n.(*syntax.DefineStmt); ok && len(d.Vars) == 1 && d.Vars[0] == b && len(d.Rhs) == 1 {
				init = d.Rhs[0]
			}
			return init == nil
		})
	}
	return init
}

// nowMethods are the methods of strings that V can call while it compiles.
var nowMethods = strings.Fields(`starts_with ends_with contains count all_before all_after all_before_last all_after_last
	trim trim_left trim_right trim_space trim_string_left trim_string_right replace to_lower to_upper reverse`)

// scalar is a kind of values that V computes while it compiles.
type scalar uint8

const (
	unfit    scalar = iota // it does not compute it
	either                 // it does, or that is not known
	aLiteral               // it only compares it
	aText
	aCount
	aTruth
)

// isFixed reports whether V may know the value of x, with which a variable or a constant is declared, while it compiles.
func (c *checker) isFixed(x syntax.Expr) bool { return c.scalarOf(x, 0) != unfit }

func (c *checker) scalarOf(x syntax.Expr, depth int) scalar {
	if depth > 20 {
		return either
	}
	is := func(x syntax.Expr, want scalar) bool {
		got := c.scalarOf(x, depth+1)
		return got == either || got == want
	}
	when := func(ok bool, s scalar) scalar {
		if ok {
			return s
		}
		return unfit
	}
	switch x := bare(x).(type) {
	case *syntax.Lit:
		switch x.Kind {
		case syntax.Number:
			return cmp.Or(when(c.literal(x) == FloatLit, aLiteral), aCount)
		case syntax.Rune:
			return aLiteral
		case syntax.KwTrue, syntax.KwFalse:
			return aTruth
		}
	case *syntax.StringLit:
		return when(len(x.Parts) == 0, aText)
	case *syntax.Unary:
		return when(x.Op == syntax.Not && is(x.X, aTruth), aTruth)
	case *syntax.Binary:
		switch x.Op {
		case syntax.Plus:
			return when(is(x.X, aText) && is(x.Y, aText), aText)
		case syntax.Eq, syntax.Ne, syntax.Lt, syntax.Gt, syntax.Le, syntax.Ge:
			a := c.scalarOf(x.X, depth+1)
			return when(a != unfit && (is(x.Y, a) || a == either && c.scalarOf(x.Y, depth+1) != unfit), aTruth)
		case syntax.AndAnd, syntax.OrOr:
			return when(is(x.X, aTruth) && is(x.Y, aTruth), aTruth)
		case syntax.KwIn, syntax.NotIn:
			if list, ok := x.Y.(*syntax.ArrayLit); ok {
				return when(is(x.X, aText) && !slices.ContainsFunc(list.Elems, func(e syntax.Expr) bool { return !is(e, aText) }), aTruth)
			}
			return when(is(x.X, aText) && is(x.Y, aText), aTruth)
		}
	case *syntax.Call:
		sel, ok := x.Fn.(*syntax.Selector)
		if !ok || !slices.Contains(nowMethods, sel.Sel.Name) || !is(sel.X, aText) || slices.ContainsFunc(x.Args, func(a *syntax.Arg) bool { return !is(a.X, aText) }) {
			return unfit
		}
		switch sel.Sel.Name {
		case "starts_with", "ends_with", "contains":
			return aTruth
		case "count":
			return aCount
		}
		return aText
	case *syntax.Index: // of a text, and only a part of it that has where it begins
		if len(x.Args) != 1 || x.Gated {
			return unfit
		}
		r, ok := x.Args[0].(*syntax.Range)
		return when(ok && r.Lo != nil && is(x.X, aText) && is(r.Lo, aCount) && (r.Hi == nil || is(r.Hi, aCount)), aText)
	case *syntax.Selector:
		if x.Sel.Name == "len" {
			return when(is(x.X, aText), aCount)
		}
		if o := c.constantIn(x); o != nil {
			value := c.madeOf(o)
			if value == nil || isA[*syntax.Ident](value) || isA[*syntax.Selector](value) {
				return either
			}
			return c.scalarOf(value, depth+1)
		}
		o := c.variable(beginning(x))
		return when(o != nil && o.Kind == VarObj && c.initializer(o) == nil, either) // what a `$for` goes through
	case *syntax.If:
		return when(x.Comptime, either)
	case *syntax.Match:
		return when(x.Comptime, either)
	case *syntax.ComptimeCall:
		return either
	case *syntax.Ident:
		o := c.variable(x)
		if o == nil {
			o = c.lookupQuiet(Plain(x.Name))
		}
		switch {
		case o == nil && x.Name == cStandard:
			return aText
		case o == nil:
			return either
		}
		init := c.madeOf(o)
		switch {
		case o.Kind == ParamObj || o.Mut || init == syntax.Expr(x):
			return unfit
		case init == nil:
			return either
		}
		return c.scalarOf(init, depth+1)
	}
	return unfit
}

// isGenericType reports whether x is the name of a type with what its parameters are, as Gen[int].
func isGenericType(x syntax.Expr) bool {
	i, ok := x.(*syntax.Index)
	if !ok {
		return false
	}
	name, ok := i.X.(*syntax.Ident)
	if sel, of := i.X.(*syntax.Selector); of {
		name, ok = sel.Sel, true
	}
	return ok && name != nil && name.Name != "" && isCapital(name.Name[0])
}

// decidesNow checks what x, a `$match`, asks and what its branches are for.
func (c *checker) decidesNow(x *syntax.Match) {
	if c.silent() || c.given != nil || c.raw != nil {
		return
	}
	if x.Mut {
		c.rule(x.Subject, Error, "comptime", "a `$match` is decided while the program is compiled: leave the `mut` out")
		return
	}
	kind := func(e syntax.Expr) string {
		switch e := e.(type) {
		case *syntax.Lit, *syntax.StringLit:
			return "a value"
		case *syntax.Ident:
			if isCapital(e.Name[0]) || basics[e.Name] != nil {
				return "a type"
			}
		case *syntax.ArrayType, *syntax.MapType, *syntax.PrefixType, *syntax.FnType, *syntax.ComptimeType:
			return "a type"
		}
		return ""
	}
	first := ""
	if id, ok := x.Subject.(*syntax.Ident); ok && slices.Contains(c.tparams, id.Name) || kind(x.Subject) == "a type" {
		first = "a type"
	}
	known := false
	if id, ok := x.Subject.(*syntax.Ident); ok {
		o := c.variable(id)
		if o == nil {
			if o = c.lookupQuiet(Plain(id.Name)); o != nil && o.Kind == ConstObj && first == "" {
				first = "a value"
			}
		}
		known = o != nil && (o.Kind == ConstObj || o.Kind == VarObj)
	}
	for _, b := range x.Branches {
		for _, e := range b.Conds {
			if isGenericType(e) { // Gen[int]
				continue
			}
			switch y := e.(type) {
			case *syntax.Range:
				c.rule(e, Error, "comptime", "a `$match` does not look for what is in a range: write all the values, with a comma between them")
				continue
			case *syntax.Binary, *syntax.Paren, *syntax.Index, *syntax.Call:
				c.rule(e, Error, "comptime", "a `$match` only looks for what is written there as it is, or for a constant: write what `"+c.text(e)+"` gives")
				continue
			case *syntax.Unary:
				if y.Op != syntax.Minus {
					c.rule(e, Error, "comptime", "a `$match` only looks for what is written there as it is, or for a constant: write what `"+c.text(e)+"` gives")
				}
				continue
			}
			what := kind(e)
			if what == "a value" && known && c.neverAlike(x.Subject, e) {
				continue
			}
			c.sameDigits(e, x.Subject, e)
			if first == "" {
				first = what
			}
			if id, ok := e.(*syntax.Ident); ok && isCapital(id.Name[0]) {
				c.asksType(id)
			}
			if what != "" && what != first {
				c.rule(e, Error, "comptime", "this is "+what+", and the `$match` is for "+first)
			} else if what == "a value" && c.neverNow(x.Subject) {
				return
			}
		}
	}
	o := c.variable(x.Subject)
	if first == "a value" && o == nil {
		if id, ok := x.Subject.(*syntax.Ident); !c.unfixed(x.Subject, aMatch) && ok && c.lookupQuiet(Plain(id.Name)) == nil && basics[id.Name] == nil && id.Name[0] != '@' && !slices.Contains(c.tparams, id.Name) {
			c.rule(id, Error, "comptime", "`"+id.Name+"` is a flag: ask for it with `$if "+id.Name+"`")
		}
		return
	}
	if o == nil || c.unstable(x.Subject, o) || first != "a value" {
		return
	}
	init := c.initializer(o)
	if o.Kind == ParamObj && len(c.tparams) == 0 || init != nil && !c.isFixed(init) {
		c.rule(x.Subject, Error, "comptime", "the value of `"+o.Name+"` is not known while the program is compiled: use a constant, or `match` without the `$`")
		return
	}
	if l, ok := init.(*syntax.Lit); ok && l.Kind == syntax.Number {
		for _, b := range x.Branches {
			for _, e := range b.Conds {
				if isA[*syntax.StringLit](e) {
					c.rule(e, Error, "mismatch", "`"+o.Name+"` is a number, and this is a string")
				}
			}
		}
	}
}

// neverNow reports x, which a `$match` compares with values, if V only knows its type while it compiles.
func (c *checker) neverNow(x syntax.Expr) bool {
	sel, ok := x.(*syntax.Selector)
	if !ok {
		o := c.variable(x)
		if o == nil || o.Kind != ParamObj || len(c.tparams) == 0 {
			return false
		}
	} else if id, ok := sel.X.(*syntax.Ident); !ok || c.variable(id) != nil || !slices.Contains(c.tparams, id.Name) && basics[id.Name] == nil {
		return false
	}
	defer c.evenSeveral()()
	c.rule(x, Error, "comptime", "V does not know the value of this while it compiles: ask for the type, as in `$match T { int { ... } }`, or use a `match` without the `$`")
	return true
}

// inFor looks at what is in the body of the `$for` s, which is not read as the rest because it is for
// several types.
func (c *checker) inFor(s *syntax.ForIn) {
	c.stuck(s.Body, "` is not for a `$for`, which is no loop once the program is compiled")
	if len(s.Vars) != 1 {
		return
	}
	v := s.Vars[0]
	if v.Mut {
		c.rule(v, Error, "comptime", "the variable of a `$for` cannot change: leave the `mut` out")
	}
	defined := []string{v.Name.Name}
	var fields []string // the variables that are each of them
	for _, in := range s.Body.Stmts {
		if d, ok := in.(*syntax.DefineStmt); ok {
			if len(d.Vars) == 1 && len(d.Rhs) == 1 && isA[*syntax.ComptimeSelector](d.Rhs[0]) && d.Vars[0].Name != nil && len(c.tparams) == 0 && c.unlikeFields(s.X) {
				fields = append(fields, d.Vars[0].Name.Name)
			}
			for _, b := range d.Vars {
				if b.Name == nil || b.Name.Name == "_" {
					continue
				}
				if b.Name.Name == v.Name.Name || len(c.tparams) > 0 && slices.Contains(defined, b.Name.Name) {
					c.rule(b.Name, Error, "redefined", "`"+b.Name.Name+"` is already defined")
				}
				defined = append(defined, b.Name.Name)
			}
		}
	}
	ofIt := func(x syntax.Expr) bool {
		sel, ok := x.(*syntax.Selector)
		if !ok {
			return false
		}
		id, ok := sel.X.(*syntax.Ident)
		return ok && id.Name == v.Name.Name
	}
	isType := func(x syntax.Expr) bool { // what V only knows while it compiles
		sel, _ := x.(*syntax.Selector)
		return ofIt(x) && (sel.Sel.Name == "typ" || sel.Sel.Name == "return_type" || sel.Sel.Name == "unaliased_typ") ||
			len(c.tparams) > 0 && isA[*syntax.Ident](x) && path(x) == v.Name.Name
	}
	var conds []syntax.Expr // those of the `$if`
	var chosen []*syntax.If
	syntax.Walk(s.Body, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Binary:
			asks := n.Op == syntax.KwIs || n.Op == syntax.NotIs
			if list, ok := n.Y.(*syntax.ArrayLit); ok && (n.Op == syntax.KwIn || n.Op == syntax.NotIn) {
				asks = slices.ContainsFunc(list.Elems, c.namesType)
			}
			switch in := func(x syntax.Node) bool { return x.Pos() <= n.Pos() && n.End() <= x.End() }; {
			case !asks || slices.ContainsFunc(conds, func(x syntax.Expr) bool { return in(x) }):
			case isType(n.X):
				c.rule(n, Error, "comptime", "only a `$if` asks which type `"+c.text(n.X)+"` is, as in `$if "+c.text(n)+" { ... }`")
			case isA[*syntax.Ident](n.X) && slices.Contains(fields, path(n.X)) && !slices.ContainsFunc(chosen, func(x *syntax.If) bool { return in(x) }):
				c.rule(n, Error, "comptime", "`"+path(n.X)+"` is of the type of each field: ask for it in a `$if`, as in `$if "+v.Name.Name+".typ "+n.Op.String()+" "+c.text(n.Y)+" { ... }`")
			}
		case *syntax.If:
			if n.Comptime {
				chosen = append(chosen, n)
			}
			for _, b := range n.Branches {
				if n.Comptime && b.Cond != nil {
					conds = append(conds, b.Cond)
				}
				if y, ok := b.Cond.(*syntax.Binary); ok && n.Comptime && (y.Op == syntax.KwIs || y.Op == syntax.NotIs) && ofIt(y.X) {
					c.asksWhole(y.Y)
				}
			}
		case *syntax.Match:
			if !n.Comptime && isType(n.Subject) && !(ofIt(n.Subject) && n.Subject.(*syntax.Selector).Sel.Name == "typ") && slices.ContainsFunc(n.Branches, func(b *syntax.MatchBranch) bool { return slices.ContainsFunc(b.Conds, c.namesType) }) {
				c.rule(n.Subject, Error, "comptime", "only a `$match` asks which type `"+c.text(n.Subject)+"` is")
			}
			if n.Comptime && ofIt(n.Subject) {
				for _, b := range n.Branches {
					for _, e := range b.Conds {
						c.asksWhole(e)
					}
				}
			}
		case *syntax.ComptimeSelector:
			id, ok := n.Name.(*syntax.Ident)
			if c.unit.File.Src[n.Name.Pos()-1] != '(' {
				if of, over := s.X.(*syntax.Selector); ok && id.Name == v.Name.Name && over && of.Sel.Name == "fields" {
					c.rule(n.Name, Error, "comptime", "the name of a field comes between parentheses: write `$("+id.Name+".name)`")
				}
				break
			}
			if e, ok := n.Name.(*syntax.EnumVal); ok && len(c.tparams) > 0 && e.Name.Name != "" {
				c.rule(e, Error, "comptime", "the name of a field comes from the `$for`: write `$("+v.Name.Name+".name)`")
			}
			if ok && id.Name == v.Name.Name {
				if of, ok := s.X.(*syntax.Selector); ok && of.Sel != nil && of.Sel.Name == "methods" { // it is the method
					break
				}
				c.rule(id, Error, "comptime", "the name of a field is a text: write `$("+id.Name+".name)`")
			} else if ok && c.variable(id) != nil || isA[*syntax.StringLit](n.Name) {
				c.rule(n.Name, Error, "comptime", "the name of a field comes from the `$for`: write `$("+v.Name.Name+".name)`")
			}
		}
		return true
	})
}

// unlikeFields reports whether x is the fields of a struct and the type of one of them is surely not the kind that holds another.
func (c *checker) unlikeFields(x syntax.Expr) bool {
	sel, ok := x.(*syntax.Selector)
	if !ok || sel.Sel.Name != "fields" {
		return false
	}
	id, ok := sel.X.(*syntax.Ident)
	if !ok {
		return false
	}
	o := c.lookupQuiet(Plain(id.Name))
	return o != nil && o.Kind == StructObj && !o.Unsure && slices.ContainsFunc(c.w.info(o).fields, func(f *Object) bool {
		return isA[*Basic](c.under(f.Type))
	})
}

// namesType reports whether x is a type.
func (c *checker) namesType(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Ident:
		o := c.lookupQuiet(Plain(x.Name))
		return basicType(x.Name) != nil || o != nil && o.Kind.IsType()
	case *syntax.ArrayType, *syntax.MapType, *syntax.ChanType, *syntax.FnType, *syntax.PrefixType:
		return true
	}
	return false
}

// oneField is one of the fields or the methods that a `$for` goes through, whose variable is called name.
type oneField struct {
	name string
	of   *Object
	t    Type
	vars []string // those that have it
}

// inFields looks at what the body of the `$for` s does with each field or method of t, once the types in it
// are known.
func (c *checker) inFields(s *syntax.ForIn, t Type) {
	sel, ok := s.X.(*syntax.Selector)
	n, isStruct := c.under(t).(*Named)
	if !ok || !isStruct || c.silent() || n.foreign() {
		return
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != StructObj && (o.Kind != SumObj || sel.Sel.Name != "variants") || o.Unsure {
		return
	}
	defer func(old oneField, names int) { c.field, c.onlyNames = old, names }(c.field, c.onlyNames)
	c.onlyNames = 0
	args, told := typeArgs(o.TypeParams(), n.Args), map[syntax.Node]Type{}
	switch sel.Sel.Name {
	case "fields":
		for _, f := range c.w.info(o).fields {
			c.field = oneField{s.Vars[0].Name.Name, f, subst(f.Type, args), nil}
			c.inField(s.Body, n, told)
		}
	case "methods":
		o.Pkg.methodsOf(o.receiver(), func(m *Object) {
			c.field = oneField{s.Vars[0].Name.Name, m, nil, nil}
			c.inField(s.Body, n, told)
		})
	case "variants":
		for _, v := range c.w.info(o).variants {
			c.field = oneField{s.Vars[0].Name.Name, o, subst(v, args), nil}
			c.inVariant(s.Body, told)
		}
	}
}

// inVariant does it for c.field, one of the types of a sum type: it looks at what the body asks of it.
func (c *checker) inVariant(body *syntax.Block, told map[syntax.Node]Type) {
	syntax.Walk(body, func(n syntax.Node) bool {
		x, ok := n.(*syntax.If)
		if !ok || !x.Comptime {
			return true
		}
		for _, b := range x.Branches {
			if b.Cond == nil || c.comparesOdd(b.Cond, func(n, at syntax.Node, code, msg string) {
				if _, again := told[n]; !again {
					told[n] = nil
					c.errorf(at, code, msg)
				}
			}) {
				break
			}
			if truth := c.holdsFor(b.Cond); truth != project.No {
				break
			}
		}
		return false
	})
}

// inField does it for c.field, of the struct in. told has the type
// of the last one that each thing was for, nil if it has been reported.
func (c *checker) inField(body *syntax.Block, in *Named, told map[syntax.Node]Type) {
	isIt := func(x syntax.Expr) *syntax.ComptimeSelector {
		sel, ok := x.(*syntax.ComptimeSelector)
		if !ok || path(sel.Name) != c.field.name+".name" {
			return nil
		}
		return sel
	}
	var alone syntax.Expr // what it gives is not for anything
	hasIt := func(x syntax.Expr) bool {
		x = bare(x)
		id, ok := x.(*syntax.Ident)
		return isIt(x) != nil || ok && slices.Contains(c.field.vars, id.Name)
	}
	bad := func(n, at syntax.Node, code, msg string) {
		if _, again := told[n]; !again {
			told[n] = nil
			if !slices.ContainsFunc(c.info.diags, func(d Diag) bool { return d.Severity == Error && d.Span.Pos() == at.Pos() }) {
				c.errorf(at, code, msg)
			}
		}
	}
	var called []syntax.Expr
	syntax.Walk(body, func(n syntax.Node) bool {
		if c.field.of.Kind != MethodObj {
			c.withField(n, hasIt, bad, &called)
		}
		switch n := n.(type) {
		case *syntax.ExprStmt:
			alone = n.X
		case *syntax.DefineStmt:
			if len(n.Vars) == 1 && len(n.Rhs) == 1 && n.Vars[0].Name != nil && isIt(n.Rhs[0]) != nil {
				c.field.vars = append(c.field.vars, n.Vars[0].Name.Name)
			}
		case *syntax.FnLit, *syntax.Match:
			m, ok := n.(*syntax.Match)
			return ok && !m.Comptime
		case *syntax.ForIn:
			return !n.Comptime
		case *syntax.If:
			if !n.Comptime && (c.field.of.Kind != MethodObj || !slices.ContainsFunc(n.Branches, func(b *syntax.IfBranch) bool {
				return b.Cond != nil && hasWord(c.text(b.Cond), c.field.name)
			})) { // what is asked of a method tells which, as in a `$if`
				return true
			}
			for _, b := range n.Branches {
				if n.Comptime && b.Cond != nil && c.comparesOdd(b.Cond, bad) {
					break
				}
				truth := c.holdsFor(b.Cond)
				if truth == project.Yes {
					c.inField(b.Body, in, told)
				}
				if truth != project.No {
					break
				}
			}
			return false
		case *syntax.ComptimeCall:
			if _, again := told[n]; !again && n.Name.Name == "compile_error" && len(c.tparams) == 0 && len(n.Args) > 0 {
				if s, ok := n.Args[0].(*syntax.StringLit); ok && len(s.Parts) == 0 && c.textOf(s) != "" {
					told[n] = nil
					c.errorf(n, refused, c.textOf(s))
				}
			}
		case *syntax.Call:
			if c.field.of.Kind == MethodObj {
				c.callsEach(n, in, told, syntax.Expr(n) != alone)
			}
		case *syntax.AssignStmt:
			if len(n.Lhs) == 1 && len(n.Rhs) == 1 && path(n.Lhs[0]) == "_" {
				alone = n.Rhs[0]
			}
			if len(n.Lhs) != len(n.Rhs) || c.field.of.Kind == MethodObj {
				break
			}
			for i, l := range n.Lhs {
				sel, x := isIt(l), n.Rhs[i]
				before, again := told[x]
				if sel == nil || again && before == nil {
					continue
				}
				if to, ok := c.under(deref(c.info.typeOf(sel.X))).(*Named); !ok || !identical(to, in) {
					continue
				}
				to, t := c.field.t, c.info.typeOf(x)
				if !known(t) || !known(to) {
					continue
				}
				told[x] = to
				if c.given != nil && t == IntLit {
					so := c.told()
					if c.inRange(x, to, toConvert); c.failed(so) {
						told[x] = nil
						continue
					}
				}
				if n.Op != syntax.Assign && isOption(c.under(to)) {
					told[x] = nil
					c.errorf(x, "field-type", "the field `"+c.field.of.Name+"` is a `"+c.fmt(to)+"`, and `"+n.Op.String()+"` does not take an option: ask for its type before, as in `$if "+c.field.name+".typ is int`")
				} else if again && c.always(x) && !identical(before, to) && !(c.given != nil && c.numeric(before) && c.numeric(to)) {
					told[x] = nil
					msg := "this is for fields of several types, as `" + c.fmt(before) + "` and `" + c.fmt(to) + "`, and V takes it only for one: ask first, as in `$if " + c.field.name + ".typ is " + c.fmt(to) + "`"
					if c.given != nil {
						c.errorf(x, "field-type", msg)
					} else {
						c.rule(x, Error, "field-type", msg)
					}
				} else if !c.assignable(to, t) && !(c.enumOf(to) != nil && isNumber(c.under(t)) && !isFloat(c.under(t))) {
					told[x] = nil
					c.errorf(x, "field-type", "the field `"+c.field.of.Name+"` is a `"+c.fmt(to)+"`, not `"+c.fmt(settle(t))+"`: ask for its type before, as in `$if "+c.field.name+".typ is "+c.fmt(settle(t))+"`")
				}
			}
		case *syntax.ComptimeSelector:
			if _, again := told[n]; again || isIt(n) == nil || c.field.of.Kind == MethodObj {
				break
			}
			if t := c.info.typeOf(n.X); known(t) {
				if _, f := c.find(t, c.field.of.Name, false); f == absent {
					told[n] = nil
					c.errorf(n, "no-member", "`"+c.fmt(t)+"` has no field `"+c.field.of.Name+"`, which is one of `"+c.fmt(in)+"`")
				}
			}
		}
		return true
	})
}

// numeric reports whether t is a number for C, or an option of one: V gives the same number to fields of all such types in the
// functions that it makes from generic ones.
func (c *checker) numeric(t Type) bool {
	t, _ = unwrap(c.under(t))
	return isNumber(c.under(t)) || c.enumOf(t) != nil
}

// withField looks at what n does with a value of c.field, which hasIt tells. bad reports it once. called has what is called.
func (c *checker) withField(n syntax.Node, hasIt func(syntax.Expr) bool, bad func(n, at syntax.Node, code, msg string), called *[]syntax.Expr) {
	t, name := c.field.t, c.field.of.Name
	u := c.under(t)
	if !known(t) {
		return
	}
	whole := isA[*Basic](u) && u != Voidptr && u != Nil || isA[*Array](u) || isA[*Map](u) || c.isStruct(t) // and not one of several types
	is := "the field `" + name + "` is a `" + c.fmt(t) + "`"
	ask := ": ask for its type before, as in `$if " + c.field.name + ".typ is "
	switch n := n.(type) {
	case *syntax.Call:
		*called = append(*called, n.Fn)
	case *syntax.Selector:
		if !whole || !hasIt(n.X) || n.Sel.Name == "" {
			return
		}
		call := slices.Contains(*called, syntax.Expr(n))
		if m, f := c.find(t, Plain(n.Sel.Name), call); f == absent && !c.memberElsewhere(t, Plain(n.Sel.Name)) {
			bad(n, n.Sel, "no-member", is+", which has no `"+n.Sel.Name+"`"+ask+"...`")
		} else if f == present && m.Method && !call {
			bad(n, n.Sel, "no-member", "`"+n.Sel.Name+"` is a method: call it, as in `"+n.Sel.Name+"()`")
		}
	case *syntax.Binary:
		switch x, y := hasIt(n.X), hasIt(n.Y); {
		case x != y && isOption(u) && slices.Contains([]syntax.Kind{syntax.Plus, syntax.Minus, syntax.Star, syntax.Slash, syntax.Percent}, n.Op):
			bad(n, n, "field-type", is+", and `"+n.Op.String()+"` does not take an option: say first what there is without a value, as in `("+c.text(n.X)+" or { 0 })`")
		case x && whole && (n.Op == syntax.KwIs || n.Op == syntax.NotIs):
			bad(n, n, "comptime", is+", and not one of several types"+ask+c.text(n.Y)+"`")
		case x != y && n.Op != syntax.KwIn && n.Op != syntax.NotIn && n.Op != syntax.AndAnd && n.Op != syntax.OrOr:
			with := n.Y
			if y {
				with = n.X
			}
			if w := c.info.typeOf(with); known(w) && (u == String && isNumber(c.under(w)) || isNumber(u) && c.under(w) == String) {
				bad(n, n, "field-type", is+", and `"+n.Op.String()+"` does not take a `"+c.fmt(settle(w))+"` with it"+ask+c.fmt(settle(w))+"`")
			}
		}
	case *syntax.AsExpr:
		if whole && hasIt(n.X) {
			bad(n, n, "comptime", is+", and not one of several types: there is nothing to cast")
		}
	case *syntax.Match:
		if !n.Comptime && whole && hasIt(n.Subject) && slices.ContainsFunc(n.Branches, func(b *syntax.MatchBranch) bool { return slices.ContainsFunc(b.Conds, c.namesType) }) {
			bad(n, n.Subject, "comptime", is+", and not one of several types: only a `$match` asks which one it is")
		}
	case *syntax.Postfix:
		if (n.Op == syntax.Inc || n.Op == syntax.Dec) && whole && !isNumber(u) && hasIt(n.X) {
			bad(n, n, "field-type", is+", and only numbers have a `"+n.Op.String()+"`"+ask+"$int`")
		}
	}
}

// callsEach reports the call x if it is for all the methods of the struct in, and c.field is one that does not
// take what it gives. used tells that something is done with what it returns.
func (c *checker) callsEach(x *syntax.Call, in *Named, told map[syntax.Node]Type, used bool) {
	sel, ok := x.Fn.(*syntax.ComptimeSelector)
	fn, _ := c.w.typeOf(c.field.of, nil).(*Fn)
	if _, again := told[x]; !ok || again || fn == nil || path(sel.Name) != c.field.name || len(c.field.of.TypeParams()) > 0 {
		return
	}
	n, ok := c.under(deref(c.info.typeOf(sel.X))).(*Named)
	if !ok || !identical(n, in) || slices.ContainsFunc(x.Args, func(a *syntax.Arg) bool {
		return a.Name != nil || a.Spread || !known(c.info.typeOf(a.X))
	}) {
		return
	}
	want, got := len(fn.Params), len(x.Args)
	least := want
	for least > 0 && isOption(c.under(fn.Params[least-1].Type)) { // V puts a `none` in the options that are not given
		least--
	}
	if !fn.Variadic && (got > want || got < least) {
		told[x] = nil
		c.errorf(x, "count", "this calls all the methods, and `"+c.field.of.Name+"` expects "+count(want, "argument")+", not "+strconv.Itoa(got))
		return
	}
	if used && fn.Ret == Void {
		told[x] = nil
		c.rule(x, Error, "no-value", "this calls all the methods, and `"+c.field.of.Name+"` returns nothing: ask first, as in `$if "+c.field.name+".return_type is string`")
	}
	for i, a := range x.Args {
		if p := &fn.Params[min(i, want-1)]; c.unlikeEach(a, p, i+1) {
			told[x] = nil
		}
	}
}

// unlikeEach reports the argument a, the one at pos of a call to all the methods, if the one that c.field is takes
// for p something else. V lets what it has no way to convert through, and then the C that it writes is wrong.
func (c *checker) unlikeEach(a *syntax.Arg, p *Param, pos int) bool {
	at, name := c.info.typeOf(a.X), c.field.of.Name
	if ptr, ok := p.Type.(*Pointer); ok && p.Mut && known(ptr) {
		if !a.Mut || isA[*syntax.Unary](bare(a.X)) {
			c.needsMut(a.X, at, name, p)
			return true
		}
		if c.withoutSlot(a, ptr, at, c.field.of) {
			return true
		}
		if isAddress(c.under(at)) || c.shape(at) == 0 || c.assignable(ptr.Elem, at) {
			return false
		}
		c.misfit(a.X, p.Type, at, name, p, pos)
		return true
	}
	if l, ok := c.under(at).(*Array); ok && c.under(l.Elem) == String && !isA[*syntax.ArrayLit](bare(a.X)) && !c.assignable(p.Type, at) {
		c.rule(a, Error, "mismatch", "`"+name+"` expects `"+c.fmt(p.Type)+"`: to give each element as an argument, write `..."+c.text(a.X)+"`")
		return true
	}
	if pos == 1 && a.Mut && c.embeds(at, p.Type, true, map[*Object]bool{}) { // V gives what it embeds, as the context of veb
		return false
	}
	to, from := c.shape(p.Type), c.shape(at)
	if ptr, ok := p.Type.(*Pointer); ok && c.isStruct(ptr.Elem) && from != 0 && !c.isStruct(at) { // V gives the address of anything
		c.misfit(a.X, p.Type, at, name, p, pos)
		return true
	}
	if _, points := c.under(at).(*Pointer); points && c.under(p.Type) == String && at != Type(Nil) && known(at) && !c.assignable(p.Type, at) {
		c.misfit(a.X, p.Type, at, name, p, pos)
		return true
	}
	if to == 0 || from == 0 || to == from && (!a.Mut || c.assignable(p.Type, at)) || c.assignable(p.Type, at) {
		return false
	}
	c.misfit(a.X, p.Type, at, name, p, pos)
	return true
}

// shape tells apart the types that C does not convert into each other: numbers, strings, structs and lists. It is 0 for
// any other.
func (c *checker) shape(t Type) int {
	switch u := c.under(t).(type) {
	case *Basic:
		switch {
		case u == String:
			return 1
		case isNumber(u) || u == Bool:
			return 2
		}
	case *Named:
		if o := c.w.decl(c.pkg, u); o != nil && o.Kind == StructObj && o.Lang == "" {
			return 3
		}
	case *Array:
		return 4
	case *Map:
		return 5
	}
	return 0
}

// always reports whether x is the same for all the fields: a literal, or a variable with one that never changes.
func (c *checker) always(x syntax.Expr) bool {
	if o := c.variable(x); o != nil && !o.Mut && o.Kind == VarObj {
		x = c.initializer(o)
	}
	return isA[*syntax.Lit](x) || isA[*syntax.StringLit](x)
}

// holdsFor tells whether the condition x of a `$if` is true for c.field.
func (c *checker) holdsFor(x syntax.Expr) project.Truth {
	if y, ok := x.(*syntax.Binary); ok && (y.Op == syntax.AndAnd || y.Op == syntax.OrOr) {
		a, b, ends := c.holdsFor(y.X), c.holdsFor(y.Y), project.No
		if y.Op == syntax.OrOr {
			ends = project.Yes
		}
		switch {
		case a == ends || b == ends:
			return ends
		case a == b:
			return a
		}
		return project.Maybe
	}
	if y, ok := x.(*syntax.Unary); ok && y.Op == syntax.Not {
		switch c.holdsFor(y.X) {
		case project.Yes:
			return project.No
		case project.No:
			return project.Yes
		}
		return project.Maybe
	}
	if p, ok := x.(*syntax.Paren); ok {
		return c.holdsFor(p.X)
	}
	if path(x) == c.field.name+".is_option" && known(c.field.t) {
		if isOption(c.under(c.field.t)) {
			return project.Yes
		}
		return project.No
	}
	if y, ok := x.(*syntax.Binary); ok && (y.Op == syntax.Eq || y.Op == syntax.Ne) && path(y.X) == c.field.name+".name" {
		s, ok := y.Y.(*syntax.StringLit)
		if !ok || len(s.Parts) > 0 {
			return project.Maybe
		}
		if (strings.Trim(c.text(s), "'\"") == c.field.of.Name) == (y.Op == syntax.Eq) {
			return project.Yes
		}
		return project.No
	}
	return c.holds(x)
}

// comparesOdd reports what the condition x asks of the type of c.field with `==` or `!=`, if V cannot tell while it compiles, or
// says that no field has that type: it compares how the types are written, and reads none that has a `[` or a `(`.
func (c *checker) comparesOdd(x syntax.Expr, bad func(n, at syntax.Node, code, msg string)) bool {
	if u, ok := bare(x).(*syntax.Unary); ok {
		return u.Op == syntax.Not && c.comparesOdd(u.X, bad)
	}
	y, ok := bare(x).(*syntax.Binary)
	if !ok {
		return false
	}
	is, never := " is ", "true"
	switch y.Op {
	case syntax.AndAnd, syntax.OrOr:
		ends := project.No
		if y.Op == syntax.OrOr {
			ends = project.Yes
		}
		return c.comparesOdd(y.X, bad) || c.holdsFor(y.X) != ends && c.comparesOdd(y.Y, bad)
	case syntax.Ne:
		is, never = " !is ", "false"
	case syntax.Eq:
	default:
		return false
	}
	part, with := y.X, y.Y
	swapped := c.asksPart(with) && !c.asksPart(part)
	if swapped {
		part, with = with, part
	}
	if isA[*syntax.Lit](with) { // the number of a type
		return false
	}
	id, named := beginning(part).(*syntax.Ident)
	if !named || id.Name != c.field.name || !c.asksPart(part) && (part != syntax.Expr(id) || !c.namesType(with)) {
		return false
	}
	t, what := c.field.t, "the field `"+c.field.of.Name+"` is a"
	switch c.field.of.Kind {
	case MethodObj:
		t, what = c.w.Signature(c.field.of).Ret, "`"+c.field.of.Name+"` returns a"
	case SumObj:
		what = "one of the types is"
	}
	if !known(t) {
		return false
	}
	sel, _ := part.(*syntax.Selector)
	if sel != nil && sel.Sel.Name == "unaliased_typ" && isA[*syntax.Ident](sel.X) {
		t = c.under(t)
	}
	how := ": ask for the type, as in `$if " + c.text(part) + is + c.text(with) + "`"
	other := c.text(with)
	if strings.ContainsAny(other, "[(?") {
		if (swapped || len(c.tparams) > 0 || c.given != nil) && strings.HasSuffix(other, ").idx") { // a number, once the types are known
			return false
		}
		bad(y, y, "comptime", "V does not compare types written like `"+other+"`"+how)
		return true
	}
	if strings.ContainsAny(c.fmt(t), "[(") {
		bad(y, y, "comptime", "V does not know this while it compiles, as "+what+" `"+c.fmt(t)+"`"+how)
		return true
	}
	if c.field.of.Kind != MethodObj && c.field.of.Kind != SumObj && sel != nil && strings.Contains(c.text(part), ".typ") && c.namesType(with) {
		bad(y, y, "comptime", "this is never "+never+", as V does not compare `"+c.text(part)+"` with the name of a type"+how)
		return true
	}
	return false
}

// reflected checks the name in `x.$(name)`, which says what field it is. called tells that it is
// called, as a method.
func (c *checker) reflected(x *syntax.ComptimeSelector, called bool) {
	if id, ok := x.Name.(*syntax.Ident); ok && called && id.Name != "" && id.Name != "method" && !c.silent() && c.unit.File.Src[id.Pos()-1] == '$' {
		if o, _ := c.local(Plain(id.Name)); o == nil {
			c.errorf(id, "undefined", "undefined name `"+id.Name+"`: after `$` goes the variable of the `$for` that goes through the methods")
		}
		return
	}
	if called {
		text := false
		switch n := x.Name.(type) {
		case *syntax.Ident:
			o, _ := c.local(Plain(n.Name))
			if o == nil {
				o = c.lookupQuiet(Plain(n.Name))
			}
			text = c.unit.File.Src[n.Pos()-1] == '(' && o != nil && !o.Magic && (o.Kind == VarObj || o.Kind == ParamObj || o.Kind == ConstObj) && c.under(c.typeQuietly(n)) == String
		case *syntax.StringLit, *syntax.Binary:
			text = true
		}
		if text {
			c.rule(x.Name, Error, "comptime", "the name of a method comes from a `$for`, as in `x.$method()`, and never from a text")
			return
		}
	}
	if called || c.silent() || c.unrolled > 0 { // inFor tells there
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

// givesType reports whether o is a function that returns a `type`.
func givesType(o *Object) bool {
	if o == nil || o.Kind != FnObj {
		return false
	}
	d, ok := o.Node.(*syntax.FnDecl)
	return ok && d.Comptime && isA[*syntax.BadExpr](d.Ret)
}

// onlyForTypes reports x, a function that returns a type, where the program uses it while it runs.
func (c *checker) onlyForTypes(x *syntax.Ident) {
	if x != c.callee {
		c.rule(x, Error, "comptime", "`"+x.Name+"` returns a type: it is called while the program is compiled, and is no value")
	} else if !c.making {
		c.rule(x, Error, "comptime", "`"+x.Name+"` returns a type, and is only called where one goes, as in `type Foo = $comptime("+x.Name+"())`")
	}
}

// made says what an expression in a function that returns a type is.
type made uint8

const (
	unclearMade made = iota
	aValue
	aType
	aBuilder // what $struct() gives, to add the fields to
)

// makesType checks the body of d, a function that returns a type, which is not read as the others: its
// variables have types too.
func (c *checker) makesType(d *syntax.FnDecl) {
	if d.Body == nil || c.silent() || c.given != nil || c.raw != nil || !isA[*syntax.BadExpr](d.Ret) {
		return
	}
	c.missingReturn(d.Name, d.Body, Voidptr, false)
	has := map[string]made{}
	for _, p := range d.Params {
		if p.Name != nil {
			has[p.Name.Name] = aValue
		}
	}
	for _, id := range d.TypeParams {
		has[id.Name] = aType
	}
	fixed := map[string]bool{}
	syntax.Walk(d.Body, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.FnLit:
			return false
		case *syntax.ForIn:
			for _, v := range n.Vars {
				has[v.Name.Name] = unclearMade
			}
		case *syntax.DefineStmt:
			for i, v := range n.Vars {
				if v.Name == nil {
					continue
				}
				what := unclearMade
				if len(n.Rhs) == len(n.Vars) {
					what = c.makes(n.Rhs[i], has, nil)
				}
				has[v.Name.Name], fixed[v.Name.Name] = what, !v.Mut
			}
		case *syntax.Return:
			switch {
			case len(n.Results) == 0:
				c.rule(n, Error, "return", "`"+d.Name.Name+"` returns a type")
			case len(n.Results) > 1:
				c.rule(n.Results[1], Error, "count", "expected 1 type, got "+strconv.Itoa(len(n.Results)))
			default:
				c.makes(n.Results[0], has, func(x syntax.Expr) {
					c.rule(x, Error, "mismatch", "`"+d.Name.Name+"` returns a type: the name of one, `struct { ... }`, or what `typeof` or `$struct()` give")
				})
			}
		case *syntax.Call:
			sel, ok := n.Fn.(*syntax.Selector)
			if !ok {
				break
			}
			id, ok := sel.X.(*syntax.Ident)
			if !ok || has[id.Name] != aBuilder {
				break
			}
			switch {
			case sel.Sel.Name != "add_field":
				c.rule(sel.Sel, Error, "undefined", "what `$struct()` gives only has `add_field('name', Type)`, not `"+sel.Sel.Name+"`")
			case fixed[id.Name]:
				c.rule(id, Error, "immutable", "`"+id.Name+"` is immutable: declare it with `mut` to add fields to it")
			case len(n.Args) != 2:
				c.rule(n, Error, "count", "`add_field` needs the name of the field and its type, as in `add_field('id', int)`")
			default:
				if l, ok := n.Args[0].X.(*syntax.Lit); ok {
					c.rule(l, Error, "mismatch", "the name of the field is a `string`")
				}
				c.makes(n.Args[1].X, has, func(x syntax.Expr) {
					c.rule(x, Error, "mismatch", "expected the name of the type of the field")
				})
			}
		case *syntax.ComptimeCall:
			if n.Name.Name == "struct" && (len(n.Args) > 0 || !strings.HasSuffix(c.source(n), ")")) {
				c.rule(n, Error, "count", "it is `$struct()`, with nothing between the parentheses: `add_field('name', Type)` adds each field to what it gives")
			}
		}
		return true
	})
}

// makes tells what x is in a function that returns a type, whose variables are those in has. It calls wrong, if it
// is not nil, with what is surely not a type where V wants one.
func (c *checker) makes(x syntax.Expr, has map[string]made, wrong func(syntax.Expr)) made {
	fail := func(what made) made {
		if wrong != nil {
			wrong(x)
		}
		return what
	}
	last := func(b *syntax.Block) made {
		if n := len(b.Stmts); n > 0 {
			if s, ok := b.Stmts[n-1].(*syntax.ExprStmt); ok {
				return c.makes(s.X, has, wrong)
			}
		}
		return unclearMade
	}
	switch y := x.(type) {
	case *syntax.Paren:
		return c.makes(y.X, has, wrong)
	case *syntax.Lit, *syntax.StringLit, *syntax.ArrayLit, *syntax.MapLit, *syntax.Binary, *syntax.StructLit:
		return fail(aValue)
	case *syntax.ArrayType, *syntax.MapType, *syntax.ChanType, *syntax.FnType:
		return fail(unclearMade)
	case *syntax.Unary:
		if y.Op == syntax.Amp {
			return fail(unclearMade)
		}
		return fail(aValue)
	case *syntax.StructType:
		return aType
	case *syntax.Builtin:
		if y.Kind == syntax.KwTypeOf {
			return aType
		}
		return fail(aValue)
	case *syntax.ComptimeCall:
		if y.Name.Name == "struct" {
			return aBuilder
		}
	case *syntax.If:
		what := unclearMade
		for _, b := range y.Branches {
			what = last(b.Body)
		}
		return what
	case *syntax.Match:
		what := unclearMade
		for _, b := range y.Branches {
			what = last(b.Body)
		}
		return what
	case *syntax.Ident:
		if what, ok := has[y.Name]; ok {
			if what == aValue {
				return fail(aValue)
			}
			return what
		}
		o := c.lookupQuiet(Plain(y.Name))
		switch {
		case IsBasic(y.Name) || o != nil && o.Kind.IsType():
			return aType
		case o != nil:
			return fail(aValue)
		case wrong != nil && y.Name != "":
			c.errorf(y, "undefined", "undefined name `"+y.Name+"`")
		}
	case *syntax.Call:
		if id, ok := y.Fn.(*syntax.Ident); ok {
			if o := c.lookupQuiet(Plain(id.Name)); givesType(o) {
				return aType
			} else if o != nil && o.Kind == FnObj || IsBasic(id.Name) {
				return fail(aValue)
			}
		}
	}
	return unclearMade
}

// hollowTypes reports the types of d, a function of C, that say nothing of what they hold. V does not
// look for the others.
func (c *checker) hollowTypes(d *syntax.FnDecl) {
	var look func(x syntax.Expr)
	why := ": what a function of C takes has its type after the name, as in `a int`"
	look = func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.Ident:
			switch {
			case ofNothing(x):
				c.typ(x)
			case foreign(x.Name):
				c.rule(x, Error, "unknown-type", "write which type of `"+x.Name+"` this is, as in `"+x.Name+".name_t`")
			case x.Name != "" && !isCapital(x.Name[0]) && x.Name[0] != '@' && basicType(x.Name) == nil && !slices.Contains([]string{"any", "void", "thread", "chan", "type"}, x.Name) && c.pkg.Lookup(Plain(x.Name)) == nil && !c.imported(x.Name):
				c.rule(x, Error, "unknown-type", "unknown type `"+x.Name+"`"+why)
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
	why = ""
	look(d.Ret)
}

// ofNothing reports whether x is the name of a list or a map without what it holds.
func ofNothing(x syntax.Expr) bool {
	id, ok := x.(*syntax.Ident)
	return ok && (id.Name == "map" || id.Name == "array")
}
