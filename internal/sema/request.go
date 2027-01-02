package sema

import (
	"fmt"
	"maps"
	"path/filepath"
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
	if o == nil || o.Kind != FnObj && o.Kind != MethodObj || c.raw != nil || len(c.tparams) > 0 || o.Unsure || c.silent() {
		return nil
	}
	d, ok := o.Node.(*syntax.FnDecl)
	if !ok || d.Static != nil || d.Lang != "" || d.Comptime || len(d.TypeParams) == 0 && len(receiverIdents(d)) == 0 {
		return nil
	}
	if !c.isHere(o) && (c.given != nil || d.Body == nil || !c.isLibrary(o)) { // one of them can call this one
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

// isHere reports whether o is declared in the file being read.
func (c *checker) isHere(o *Object) bool {
	return c.info != nil && (o.Unit == c.info.in.Unit || o.Unit == c.info.in.base)
}

// isLibrary reports whether o is of the library of V and not of the module being read. Nobody writes there while the rest is open.
func (c *checker) isLibrary(o *Object) bool {
	lib := filepath.Dir(c.w.Builtin.Dir)
	return c.w.Builtin.Dir != "" && o.Pkg != nil && o.Pkg.Dir != c.pkg.Dir && strings.HasPrefix(o.Pkg.Dir, lib+string(filepath.Separator))
}

// worksWith reports x, a call of the function o of the library, if that has something wrong with the types as. V says it where
// the function is.
func (c *checker) worksWith(x *syntax.Call, o *Object, as map[string]Type) {
	d := o.Node.(*syntax.FnDecl)
	if o.Pkg.Name == "os" && receiverOf(o) == "File" && c.asBytes(x, o.Name, as["T"]) {
		return
	}
	o.Unit.File.FillIn(syntax.Span{P: int32(d.Pos()), E: int32(d.End())})
	in, ok := c.w.library.Load(o.Unit)
	if !ok {
		in, _ = c.w.library.LoadOrStore(o.Unit, c.w.Check(o.Pkg, o.Unit))
	}
	all := in.(*Info).instance(d, as).diags
	if len(all) == 0 {
		return
	}
	if i := slices.IndexFunc(all, func(g Diag) bool { return g.Code == refused }); i >= 0 {
		c.errorf(x, refused, all[i].Msg)
		return
	}
	var with []string
	for _, id := range ParamsOf(d) {
		with = append(with, "`"+id.Name+"` is `"+c.fmt(as[id.Name])+"`")
	}
	c.errorf(x.Fn, "generic-call", "`"+c.text(x.Fn)+"` does not work when "+strings.Join(with, " and ")+": "+all[0].Msg)
}

// asBytes reports x, a call of the method name of a file that reads or writes the bytes of a value, if one of type t has an
// address in it, which is of no use in a file.
func (c *checker) asBytes(x *syntax.Call, name string, t Type) bool {
	if verb, what, _ := strings.Cut(name, "_"); verb != "read" && verb != "write" || !strings.HasPrefix(what, "raw") && !strings.HasPrefix(what, "struct") {
		return false
	}
	t = deref(t)
	if strings.Contains(name, "struct") && c.structOf(t) == nil {
		c.errorf(x, "generic-call", "`"+name+"` takes a struct, not a `"+c.fmt(t)+"`")
		return true
	}
	where, of := c.addressIn(t, nil)
	switch {
	case of == nil:
		return false
	case where == "":
		c.errorf(x, "generic-call", "`"+name+"` takes the bytes of the value as they are, and a `"+c.fmt(of)+"` has its own somewhere else")
	default:
		c.errorf(x, "generic-call", "`"+name+"` takes the bytes of the value as they are, and the field `"+where+"` of `"+c.fmt(t)+"`, a `"+c.fmt(of)+"`, has its own somewhere else")
	}
	return true
}

// addressIn returns the field of a value of type t that is or has an address, and the type of it. The field is empty if it is
// the value itself. seen are the structs that are being looked at.
func (c *checker) addressIn(t Type, seen []*Object) (field string, of Type) {
	u := c.under(t)
	for range maxLevels {
		inner, wrapped := unwrap(u)
		if !wrapped {
			break
		}
		u = c.under(inner)
	}
	switch u := u.(type) {
	case *Pointer, *Array, *Map, *Chan, *Fn, *Tuple:
		return "", t
	case *Basic:
		if u == String || u == Nil || u == None || isAddress(u) {
			return "", t
		}
	case *Fixed:
		if _, of := c.addressIn(u.Elem, seen); of != nil {
			return "", t
		}
	case *Named:
		o := c.w.decl(c.pkg, u)
		switch {
		case o == nil || slices.Contains(seen, o):
		case o.Kind == InterfaceObj || o.Kind == SumObj:
			return "", t
		case o.Kind == StructObj:
			seen = append(seen, o)
			args := typeArgs(o.TypeParams(), u.Args)
			in := c.w.info(o)
			for _, f := range in.fields {
				if inner, of := c.addressIn(subst(f.Type, args), seen); of != nil {
					return strings.TrimSuffix(f.Name+"."+inner, "."), of
				}
			}
			for _, e := range in.embeds {
				if inner, of := c.addressIn(subst(e, args), seen); of != nil {
					return inner, of
				}
			}
		}
	}
	return "", nil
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
	if !c.isHere(o) {
		c.worksWith(x, o, as)
		return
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

// certain reports whether g, which is wrong in d with some types, keeps the program from compiling.
// V looks at less in the instance of a generic function, and what it lets by there fails in the C that
// it writes, but for some things that work.
func (c *checker) certain(d *syntax.FnDecl, g Diag) bool {
	switch g.Code {
	case "private", "propagate", "format", "undefined", "redefined", "key", "immutable", "condition", "or":
		return false
	case "unhandled": // a variable can keep what is not unwrapped
		return !kept(d.Body, g.Span)
	case "count":
		return !strings.HasSuffix(g.Msg, "()` needs a value") // int(), which gives 0
	case "cast":
		return !strings.Contains(g.Msg, " cannot be cast to `bool`: compare it") && !strings.Contains(g.Msg, " inside `unsafe {}`")
	case "mismatch", "argument", "operand":
		if between, added := ofNumbers(g.Msg); added || between && !isPlain(valueAt(d.Body, g.Span)) || worksInC(g.Msg) { // C converts them
			return false
		}
		if want, got, ok := strings.Cut(g.Msg, ", not `"); ok && strings.HasSuffix(want, " expected `&"+got) { // it takes its address
			return false
		}
		if strings.Contains(g.Msg, "`bool` and `bool`") && assigns(d.Body, g.Span) {
			return false
		}
		return !strings.Contains(g.Msg, "`voidptr`") && (!strings.Contains(g.Msg, "`bool` and `bool`") || len(g.Msg) > 2 && strings.Contains("+-*/%", g.Msg[1:2]))
	case "guard":
		at := valueAt(d.Body, g.Span)
		return at != nil && isPlain(at) && declaredPlainly(d.Body, at, 0) && !tested(d.Body, at)
	}
	return g.Severity == Error
}

// kept reports whether what is at sp is all that a variable is declared with, be it by a branch.
func kept(b *syntax.Block, sp syntax.Span) (is bool) {
	var gives func(x syntax.Expr) bool
	last := func(b *syntax.Block) bool {
		if b == nil || len(b.Stmts) == 0 {
			return false
		}
		if all := severalOf(b); len(all) > 0 {
			return slices.ContainsFunc(all, gives)
		}
		x, ok := b.Stmts[len(b.Stmts)-1].(*syntax.ExprStmt)
		return ok && gives(x.X)
	}
	gives = func(x syntax.Expr) bool {
		if x == nil || int32(x.Pos()) > sp.P || sp.E > int32(x.End()) {
			return false
		}
		switch x := x.(type) {
		case *syntax.If:
			return slices.ContainsFunc(x.Branches, func(b *syntax.IfBranch) bool { return last(b.Body) })
		case *syntax.Match:
			return slices.ContainsFunc(x.Branches, func(b *syntax.MatchBranch) bool { return last(b.Body) })
		case *syntax.Paren:
			return gives(x.X)
		}
		return int32(x.Pos()) == sp.P && int32(x.End()) == sp.E
	}
	syntax.Walk(b, func(n syntax.Node) bool {
		if d, ok := n.(*syntax.DefineStmt); ok {
			is = is || slices.ContainsFunc(d.Rhs, gives)
		}
		return !is && int32(n.Pos()) <= sp.P && sp.E <= int32(n.End())
	})
	return is
}

// assigns reports whether the statement at sp is one as `a += b`.
func assigns(b *syntax.Block, sp syntax.Span) (is bool) {
	syntax.Walk(b, func(n syntax.Node) bool {
		if _, ok := n.(*syntax.AssignStmt); ok {
			is = is || int32(n.Pos()) <= sp.P && sp.E <= int32(n.End())
		}
		return !is && int32(n.Pos()) <= sp.P && sp.E <= int32(n.End())
	})
	return is
}

// worksInC reports whether msg is of an operator that C has for numbers or for `bool`, which are numbers there.
// V looks at it in no instance, and gives the number that `*` is asked to follow.
func worksInC(msg string) bool {
	op, rest, _ := strings.Cut(strings.TrimPrefix(msg, "`"), "`")
	given, ok := strings.CutPrefix(rest, " needs a `bool`, not `")
	if ok = ok && (op == "&&" || op == "||"); !ok {
		if given, ok = strings.CutPrefix(rest, " needs a pointer, not `"); !ok {
			return strings.HasPrefix(rest, " cannot be applied to `bool`: only ")
		}
	}
	b := basics[strings.TrimSuffix(given, "`")]
	return b != nil && isNumber(b)
}

// valueAt returns the value of b that is written in sp, nil if there is none.
func valueAt(b *syntax.Block, sp syntax.Span) (at syntax.Expr) {
	syntax.Walk(b, func(n syntax.Node) bool {
		if x, ok := n.(syntax.Expr); ok && at == nil && int32(n.Pos()) == sp.P && int32(n.End()) == sp.E {
			at = x
		}
		return at == nil && int32(n.Pos()) <= sp.P && sp.E <= int32(n.End())
	})
	return at
}

// ofNumbers reports whether msg is of a number that is given for one of another type, and whether it is that of a list.
func ofNumbers(msg string) (between, added bool) {
	of := ""
	number := func(s string) bool {
		_, s, _ = strings.Cut(s, "`")
		s, _, _ = strings.Cut(s, "`")
		s = strings.TrimPrefix(s, "[]")
		if name, arg, ok := strings.Cut(s, "["); ok && name != "" && (of == "" || of == name) { // Vec[f32] for Vec[f64]
			of, s = name, strings.TrimSuffix(arg, "]")
		} else if of != "" {
			return false
		}
		b := basics[s]
		return b != nil && isNumber(b)
	}
	if rest, ok := strings.CutPrefix(msg, "cannot append "); ok {
		_, list, _ := strings.Cut(rest, " to ")
		return false, number(rest) && number(list)
	}
	into := strings.HasPrefix(msg, "element: ")
	after, holds := strings.CutPrefix(msg, "this array holds ")
	if !holds {
		_, after, _ = strings.Cut(msg, "expect")
	}
	want, got, ok := strings.Cut(after, ", not ")
	between = ok && number(want) && number(got)
	return between, between && (into || holds)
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
