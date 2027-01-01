package sema

import (
	"fmt"
	"maps"
	"slices"
	"strings"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file reads the generic functions of a file with the types that the file itself calls them
// with. A function without constraints lets any type in, and what one of them lacks is only wrong
// where the function is called with it.

// request is a call of a generic function that tells what all its type parameters are.
type request struct {
	of *Object
	as map[string]Type
	at syntax.Span
}

// instance is a generic function read with some types.
type instance struct {
	once  sync.Once
	diags []Diag
	asks  []request // what it calls in turn
}

// instances are those of the functions of a file that have been read.
type instances struct {
	sync.Mutex
	of map[instanceKey]*instance
}

type instanceKey struct {
	d  *syntax.FnDecl
	as string
}

// refused is the code of what a `$compile_error` says.
const refused = "compile-time"

// maxRequests is how many instances are read in a file, for functions that call themselves with
// other types each time.
const maxRequests = 200

// maxParts is how many parts the types of one can have: they can also double each time.
const maxParts = 100

// argsOf returns where to put the type arguments of a call of o if it is one to read as an
// instance, or else nil. fixed are the arguments of the type that has the method o.
func (c *checker) argsOf(o *Object, given map[string]Type, fixed []Type) map[string]Type {
	if o == nil || o.Kind != FnObj && o.Kind != MethodObj || c.raw != nil || len(c.tparams) > 0 || o.Unsure || c.silent() ||
		o.Unit != c.info.in.Unit && o.Unit != c.info.in.base {
		return nil
	}
	d, ok := o.Node.(*syntax.FnDecl)
	if !ok || d.Static != nil || d.Lang != "" || d.Comptime || len(d.TypeParams) == 0 && len(receiverIdents(d)) == 0 {
		return nil
	}
	as := make(map[string]Type, len(d.TypeParams)+len(fixed))
	maps.Copy(as, given)
	if len(fixed) > 0 {
		of := c.w.envOf(o).fnEnv(d)
		for i, x := range receiverArgs(d) {
			if i < len(fixed) {
				unify(of.typ(x), fixed[i], as)
			}
		}
	}
	return as
}

// request records x, a call of o with as for its type parameters, if all are known.
func (c *checker) request(x *syntax.Call, o *Object, as map[string]Type) {
	parts := 0
	for _, id := range ParamsOf(o.Node.(*syntax.FnDecl)) {
		t := settle(as[id.Name])
		if has(t, func(Type) bool { parts++; return parts > maxParts }) || !known(t) {
			return
		}
		as[id.Name] = t
	}
	c.info.asks = append(c.info.asks, request{o, as, syntax.Span{P: int32(x.Pos()), E: int32(x.End())}})
}

// fullNames tells apart the types of modules with the same name, and those of functions.
type fullNames struct{}

func (fullNames) Module(n *Named) string {
	if n.local != nil {
		return fmt.Sprintf("%p", n.local)
	}
	return n.Pkg + n.Mod
}

// instance returns the function d of the file read with as for its type parameters.
func (in *Info) instance(d *syntax.FnDecl, as map[string]Type) *instance {
	var key strings.Builder
	for _, id := range ParamsOf(d) {
		key.WriteString(Spell(as[id.Name], fullNames{}))
		key.WriteByte(0)
	}
	k := instanceKey{d, key.String()}
	in.read.Lock()
	i := in.read.of[k]
	if i == nil {
		if in.read.of == nil || len(in.read.of) > 8*maxRequests { // a type of a function is another one after each edit
			in.read.of = map[instanceKey]*instance{}
		}
		i = &instance{}
		in.read.of[k] = i
	}
	in.read.Unlock()
	i.once.Do(func() {
		p := &part{in: in, span: syntax.Span{P: int32(d.Pos()), E: int32(d.End())}, stmts: []syntax.Stmt{d}}
		c := &checker{info: p, scope: in.scope, mute: in.mute}
		c.env = &env{w: in.World, pkg: in.Pkg, unit: in.Unit, c: c}
		c.fn = &fnInfo{name: "main", ret: Void, main: true, body: p.stmts}
		if !c.admits(d, as) {
			return
		}
		diags, asks := c.readAs(d, as)
		i.asks = asks
		for _, g := range diags {
			if c.certain(d, g) {
				i.diags = append(i.diags, g)
			}
		}
	})
	return i
}

// admits reports whether the constraints of d let as in. If they do not, that is what is wrong.
func (c *checker) admits(d *syntax.FnDecl, as map[string]Type) bool {
	of := c.receiverLimits(d)
	if o := c.fnObject(d); o != nil {
		limits := c.w.limits(o)
		for i, p := range o.TypeParams() {
			if i < len(limits) && limits[i] != nil {
				if of == nil {
					of = map[string]*limit{}
				}
				of[p] = limits[i]
			}
		}
	}
	for p, l := range of {
		if l = l.with(as); l.endless || !c.accepts(l, as[p]) {
			return false
		}
	}
	return true
}

// called calls f with what is wrong in the generic functions of the file with the types that it
// calls them with. again are those of its functions that have been written again.
func (in *Info) called(again []*Info, f func(*Unit, Diag)) {
	type caller struct {
		at   int32
		asks []request
		in   *Info
	}
	var callers []caller
	for _, p := range in.summed().asks {
		if in.replaced(p, again) == nil {
			callers = append(callers, caller{p.span.P, p.asks, in})
		}
	}
	for _, a := range again {
		callers = append(callers, caller{int32(a.was.Pos()), a.parts[0].get().asks, a})
	}
	slices.SortStableFunc(callers, func(a, b caller) int { return int(a.at - b.at) }) // the first tells the types
	type ask struct {
		request
		in   *Info  // where it is
		when string // and with what types
	}
	var todo []ask
	add := func(asks []request, in *Info, when string) {
		for _, r := range asks {
			todo = append(todo, ask{r, in, when})
		}
	}
	for _, c := range callers {
		add(c.asks, c.in, "")
	}
	if len(todo) == 0 {
		return
	}
	seen := map[*instance]bool{}
	type place struct {
		in *Info
		at syntax.Span
	}
	said := map[place]bool{}
	faulty := map[*syntax.FnDecl]map[syntax.Span]bool{}
	for ; len(todo) > 0 && len(seen) < maxRequests; todo = todo[1:] {
		of, d := in, todo[0].of.Node.(*syntax.FnDecl)
		for _, a := range again {
			if a.was == d {
				of, d = a, a.Unit.File.Decls[0].(*syntax.FnDecl)
			}
		}
		if d.Body == nil || len(ParamsOf(d)) != len(todo[0].as) {
			continue
		}
		i := of.instance(d, todo[0].as)
		for _, g := range i.diags {
			if at := (place{todo[0].in, todo[0].at}); g.Code == refused && !said[at] { // the function says what is wrong with the call
				said[at] = true
				g.Span, g.Msg = at.at, g.Msg+todo[0].when
				f(at.in.Unit, g)
			}
		}
		if seen[i] {
			continue
		}
		seen[i] = true
		var with []string
		for _, id := range ParamsOf(d) {
			with = append(with, "`"+id.Name+"` is `"+Format(todo[0].as[id.Name], in.Pkg)+"`")
		}
		when := ", when " + strings.Join(with, " and ")
		add(i.asks, of, when)
		if len(i.diags) == 0 {
			continue
		}
		places := statementsIn(d.Body)
		wrong := faulty[d]
		if wrong == nil { // where something is wrong whatever the types are
			wrong = map[syntax.Span]bool{}
			if p := of.part(d); p != nil {
				for _, g := range p.diags {
					if g.Severity == Error {
						wrong[places.around(g.Span)] = true
					}
				}
			}
			faulty[d] = wrong
		}
		for _, g := range i.diags {
			if at := (place{of, g.Span}); g.Code != refused && !wrong[places.around(g.Span)] && !said[at] {
				said[at] = true
				g.Msg += when
				f(of.Unit, g)
			}
		}
	}
}

// certain reports whether g, which is wrong in d with some types, is something that V tells of too.
// It leaves out what comes from something else than names, fields and literals, whose types it does
// not know well there.
func (c *checker) certain(d *syntax.FnDecl, g Diag) bool {
	if g.Code != "guard" && g.Code != "immutable" {
		return true
	}
	var at syntax.Node
	param := false // it is in a `T{}`
	is := func(n syntax.Node) bool { return int32(n.Pos()) == g.Span.P && int32(n.End()) == g.Span.E }
	syntax.Walk(d.Body, func(n syntax.Node) bool {
		if at != nil {
			return false
		}
		switch n := n.(type) {
		case *syntax.StructLit:
			if slices.ContainsFunc(n.Fields, func(f *syntax.Arg) bool { return is(f.X) }) {
				id, ok := n.Type.(*syntax.Ident)
				param = ok && slices.ContainsFunc(ParamsOf(d), func(p *syntax.Ident) bool { return p.Name == id.Name })
			}
		case *syntax.Arg:
			return true
		case *syntax.MatchBranch:
			return !slices.ContainsFunc(n.Conds, func(x syntax.Expr) bool { return is(x) }) // nor these
		case *syntax.AssignStmt:
			if n.Op != syntax.Assign && len(n.Rhs) == 1 && is(n.Rhs[0]) {
				at = n
				return false
			}
		}
		if is(n) {
			at = n
		}
		return at == nil && int32(n.Pos()) <= g.Span.P && g.Span.E <= int32(n.End())
	})
	plain := func(xs ...syntax.Expr) bool {
		return !slices.ContainsFunc(xs, func(x syntax.Expr) bool { return !isPlain(x) || !declaredPlainly(d.Body, x, 0) })
	}
	switch g.Code {
	case "no-member", "mismatch", "operand":
		if strings.Contains(g.Msg, "`voidptr`") || strings.Contains(g.Msg, "expected `&") { // V lets these
			return false
		}
	}
	switch g.Code {
	case "no-member", "field-type", refused:
		return true
	case "constraint", "required":
		return true
	case "count":
		return strings.HasPrefix(g.Msg, "this calls all") || strings.Contains(g.Msg, " field, got ") || strings.Contains(g.Msg, " fields, got ")
	case "guard":
		x, ok := at.(syntax.Expr)
		return ok && plain(x) && !tested(d.Body, x)
	case "index":
		x, ok := at.(*syntax.Index)
		return ok && plain(x.X) && !tested(d.Body, x.X)
	case "mismatch", "operand":
		if strings.HasPrefix(g.Msg, "field `") { // V compares only these
			return param
		}
		switch x := at.(type) {
		case *syntax.Binary:
			switch x.Op {
			case syntax.AndAnd, syntax.OrOr, syntax.Amp, syntax.Pipe, syntax.Caret, syntax.Shl, syntax.Shr, syntax.UShr:
				return false
			}
			if strings.Contains(g.Msg, "`chan ") || strings.Contains(g.Msg, "`thread") { // no operator takes them
				return true
			}
			return plain(x.X, x.Y) && !tested(d.Body, x.X) && !tested(d.Body, x.Y)
		case *syntax.Unary:
			return x.Op != syntax.Star && x.Op != syntax.Amp && plain(x.X) && !tested(d.Body, x.X)
		case *syntax.AssignStmt:
			if strings.Contains(g.Msg, "`bool` and `bool`") { // V lets this
				return false
			}
			return plain(x.Lhs...) && plain(x.Rhs...)
		case *syntax.Ident, *syntax.Selector:
			return plain(x.(syntax.Expr)) && !tested(d.Body, x.(syntax.Expr))
		}
	}
	return false
}

// isPlain reports whether x is a name, a literal or a field of one.
func isPlain(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Ident, *syntax.Lit, *syntax.StringLit:
		return true
	case *syntax.Selector:
		return isPlain(x.X)
	case *syntax.Paren:
		return isPlain(x.X)
	case *syntax.Unary:
		return isPlain(x.X)
	}
	return false
}

// rootOf returns the name that a plain expression begins with, "" if none.
func rootOf(x syntax.Expr) string {
	switch x := x.(type) {
	case *syntax.Ident:
		return x.Name
	case *syntax.Selector:
		return rootOf(x.X)
	case *syntax.Paren:
		return rootOf(x.X)
	case *syntax.Unary:
		return rootOf(x.X)
	}
	return ""
}

// declaredPlainly reports whether the variable that x begins with takes its type from something
// plain, if b declares it.
func declaredPlainly(b *syntax.Block, x syntax.Expr, depth int) bool {
	name := rootOf(x)
	if name == "" {
		return true
	}
	if depth > 8 {
		return false
	}
	plain := true
	named := func(v *syntax.Binding) bool { return v.Name != nil && v.Name.Name == name }
	syntax.Walk(b, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.DefineStmt:
			if slices.ContainsFunc(n.Vars, named) {
				plain = plain && len(n.Vars) == 1 && len(n.Rhs) == 1 && isPlain(n.Rhs[0]) && declaredPlainly(b, n.Rhs[0], depth+1)
			}
		case *syntax.ForIn:
			if slices.ContainsFunc(n.Vars, named) {
				plain = plain && !n.Comptime && isPlain(n.X) && declaredPlainly(b, n.X, depth+1)
			}
		case *syntax.Guard:
			if slices.ContainsFunc(n.Vars, named) {
				plain = false
			}
		}
		return plain
	})
	return plain
}

// tested reports whether b asks somewhere what the variable that x begins with is.
func tested(b *syntax.Block, x syntax.Expr) bool {
	name, found := rootOf(x), false
	if name == "" {
		return false
	}
	syntax.Walk(b, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Binary:
			found = found || (n.Op == syntax.KwIs || n.Op == syntax.NotIs) && rootOf(n.X) == name
		case *syntax.Match:
			found = found || rootOf(n.Subject) == name
		}
		return !found
	})
	return found
}
