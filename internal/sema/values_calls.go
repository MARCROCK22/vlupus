package sema

import (
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// inserts looks at the value of `list.insert(i, value)` and `list.prepend(value)`, once its type is
// known: an element, or more of them in a list. recv is the type of the list.
func (c *checker) inserts(x *syntax.Call, name string, recv Type) {
	n := map[string]int{"insert": 2, "prepend": 1}[name]
	arr, ok := c.base(recv).(*Array)
	if !ok || len(x.Args) != n || c.info == nil || c.silent() || !known(arr.Elem) || x.Args[n-1].Name != nil {
		return
	}
	value := x.Args[n-1].X
	t := c.info.typeOf(value)
	if t == nil || !known(t) || t == Void || isTypeless(value) && elemOf(c.under(t)) == nil {
		return
	}
	if _, wrapped := unwrap(t); wrapped && !isOption(c.under(arr.Elem)) {
		c.mistake(value, "unhandled", "`"+c.fmt(t)+"` must be unwrapped first, for example with `or { ... }`")
		return
	}
	if c.furtherAway(value, arr.Elem, t, anywhere) {
		return
	}
	call, _ := value.(*syntax.Call)
	switch {
	case c.misreads(arr.Elem, t, call == nil || !c.isTypeExpr(call.Fn)): // V converts a variable, and not `u7(1)`
	case c.assignable(arr.Elem, t):
		if !c.strays(arr.Elem, t) || isTypeless(value) {
			return
		}
	case c.assignable(recv, t) && !c.strays(recv, t):
		return
	}
	c.mistake(value, "mismatch", "cannot "+name+" `"+c.fmt(settle(t))+"` to `"+c.fmt(recv)+"`")
}

// callback looks at arg, of type at, which the method called name of a list takes to look at each
// of its elements, of type elem: a function, or an expression with `it`.
func (c *checker) callback(name string, arg syntax.Expr, at, elem Type) {
	if l, ok := arg.(*syntax.Lambda); ok && (name == "sort" || name == "sorted") && len(l.Params) != 2 {
		c.mistake(arg, "count", "`"+name+"` gives two elements to its function, which takes "+strconv.Itoa(len(l.Params)))
	}
	if strings.HasPrefix(name, "sort") || !known(elem) {
		return
	}
	f, ok := c.base(at).(*Fn)
	if l, isLambda := arg.(*syntax.Lambda); isLambda {
		if n := len(l.Params); n != 1 {
			c.mistake(arg, "count", "`"+name+"` gives one value to its function, which takes "+strconv.Itoa(n))
			return
		}
		if !ok || name != "map" {
			return
		}
		_, wrapped := unwrap(f.Ret)
		_, several := f.Ret.(*Tuple)
		switch {
		case f.Ret == Void:
			c.mistake(arg, "no-value", "this gives nothing for `map` to put in the list")
		case wrapped:
			c.mistake(l.Body, "unhandled", "`map` cannot unwrap this: do it here, with `or { ... }`")
		case several:
			c.mistake(l.Body, "mismatch", "`map` needs one value for each element, not several")
		}
		return
	}
	if !ok || !isFunction(arg) {
		if ok && name != "map" && isA[*syntax.Call](bare(arg)) {
			if id := readsIt(arg); id != nil {
				c.mistake(id, "misplaced", "what gives the function for `"+name+"` is called once, before there is an `it`")
			}
			return
		}
		c.perElement(name, arg, at)
		return
	}
	if len(f.Params) != 1 {
		c.mistake(arg, "count", "`"+name+"` gives one value to its function, which takes "+strconv.Itoa(len(f.Params)))
		return
	}
	if p := f.Params[0].Type; known(p) && (!c.assignable(elem, p) || c.strays(elem, p) || isPointer(p) && !isPointer(c.under(elem)) && p != Voidptr) {
		c.mistake(arg, "mismatch", "`"+name+"` gives `"+c.fmt(elem)+"` to its function, which takes `"+c.fmt(p)+"`")
		return
	}
	_, wrapped := unwrap(f.Ret)
	_, several := f.Ret.(*Tuple)
	switch {
	case f.Ret == Void:
		c.mistake(arg, "no-value", "`"+name+"` needs a function that gives a value")
	case wrapped && c.given != nil: // V does not look at it in generic code
	case wrapped:
		c.mistake(arg, "unhandled", "`"+name+"` cannot unwrap what its function gives: do it there, as in `"+name+"(f(it) or { ... })`")
	case name == "count" && known(f.Ret) && c.under(f.Ret) != Bool:
		c.mistake(arg, "condition", "`count` needs a `bool` for each element, not `"+c.fmt(f.Ret)+"`")
	case several:
		c.mistake(arg, "mismatch", "`"+name+"` needs a function that gives one value, not several")
	}
}

// readsIt returns an `it` of x that is not of a list inside of it.
func readsIt(x syntax.Expr) (found *syntax.Ident) {
	var look func(n syntax.Node) bool
	look = func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.FnLit, *syntax.Lambda:
			return false
		case *syntax.Call:
			if sel, ok := n.Fn.(*syntax.Selector); ok && slices.Contains([]string{"all", "any", "count", "filter", "map"}, sel.Sel.Name) {
				syntax.Walk(sel.X, look)
				return false
			}
		case *syntax.Selector:
			syntax.Walk(n.X, look)
			return false
		case *syntax.Ident:
			if n.Name == "it" && found == nil {
				found = n
			}
		}
		return found == nil
	}
	syntax.Walk(x, look)
	return found
}

// printsChar reports the call x of o, of V, if it prints a `char`, for which there is no text.
func (c *checker) printsChar(x *syntax.Call, o *Object) {
	if o == nil || o.Pkg != c.w.Builtin || len(x.Args) != 1 || c.info == nil || !slices.Contains([]string{"print", "println", "eprint", "eprintln"}, o.Name) {
		return
	}
	a := x.Args[0].X
	if c.info.typeOf(a) == Char {
		c.mistake(a, "argument", noChar(o.Name, c.text(a)))
	} else if copied := c.copyOfSeveral(a); copied != nil && copied.ofField {
		c.untold(a)
	} else {
		c.callsNothing(a, c.info.typeOf(a), nil)
	}
}

// noChar tells that what does not take x, a `char`.
func noChar(what, x string) string {
	return "`" + what + "` does not take a `char`: convert it, as in `u8(" + x + ")`"
}

// perElement looks at an expression, of type at, that is done with every element of a list.
func (c *checker) perElement(name string, arg syntax.Expr, at Type) {
	what := "a `bool`"
	switch name {
	case "map":
		what = "a value"
	case "filter", "any", "all", "count":
	default:
		return
	}
	if at == Void {
		c.mistake(arg, "no-value", "`"+name+"` needs "+what+" for each element, and this gives nothing")
		return
	}
	if name == "map" {
		return
	}
	if _, wrapped := unwrap(at); wrapped {
		c.mistake(arg, "unhandled", "`"+name+"` needs a `bool` for each element, not `"+c.fmt(at)+"`: unwrap it with `or { ... }`")
		return
	}
	switch arg.(type) {
	case *syntax.Lit, *syntax.StringLit:
		if name == "count" {
			c.mistake(arg, "condition", "`count` needs a condition for each element, such as `it > 2`")
		}
		return
	}
	if f, ok := c.under(at).(*Fn); ok && known(f.Ret) && c.under(f.Ret) == Bool { // an `if` that chooses a function
		return
	}
	if n := c.natureOf(arg, at); known(at) && !c.isStruct(at) && (n > aString || n == unclear && c.plain() && (isAddress(c.under(at)) || at == Nil)) {
		c.mistake(arg, "condition", "`"+name+"` needs a `bool` for each element, not `"+c.fmt(settle(at))+"`")
	}
}

// throughTwo reports the method x of a t, if it is one that V does not reach: of a map through two references, or what
// takes references to the elements of an array with a fixed size that is in no variable.
func (c *checker) throughTwo(x *syntax.Selector, t Type) {
	switch name := x.Sel.Name; name {
	case "clone", "move":
		if p, ok := c.under(t).(*Pointer); ok && isPointer(c.under(p.Elem)) && isA[*Map](c.base(deref(c.under(p.Elem)))) {
			c.rule(x, Error, "mismatch", "V does not find the map of `"+c.text(x.X)+"`, which is a `"+c.fmt(t)+"`: write `(*"+c.text(x.X)+")."+name+"()`")
		}
	case "pointers":
		if _, ok := c.under(t).(*Fixed); ok && c.info != nil && !c.hasPlace(x.X) {
			c.rule(x, Error, "address", "`pointers` needs an array that is in a variable, and this is only a value")
		}
	}
}

// otherReceiver reports x, which calls the method m of a value of type recv, if that is for other types of the same name, as
// `fn (b Box[[]T]) first()` for a `Box[int]`, or for more or fewer pointers: V only follows one.
func (c *checker) otherReceiver(x *syntax.Selector, recv Type, m *Member) {
	if m == nil || !m.Method || m.Obj == nil || len(c.tparams) > 0 || !known(recv) || !c.ruled() {
		return
	}
	d, ok := m.Obj.Node.(*syntax.FnDecl)
	if !ok || d.Receiver == nil {
		return
	}
	want := c.w.envOf(m.Obj).fnEnv(d).typ(d.Receiver.Type)
	n, ok := deref(want).(*Named)
	if !ok {
		return
	}
	for i, a := range n.Args {
		if i < len(m.args) && known(m.args[i]) && likeness(a, m.args[i]) < 0 {
			has := *n
			has.Args = m.args
			c.rule(x.Sel, Error, "no-member", "`"+c.fmt(&has)+"` has no method `"+m.Name+"`: it is for `"+c.fmt(n)+"`")
			return
		}
	}
	of, ok := deref(recv).(*Named)
	if !ok || of.Name != n.Name || of.Pkg != n.Pkg || isA[*syntax.Selector](x.X) || isA[*syntax.Index](x.X) || c.isReference(x.X) || c.isHeld(x.X) {
		return
	}
	depth := func(t Type) (k int) {
		for p, ok := t.(*Pointer); ok; p, ok = p.Elem.(*Pointer) {
			k++
		}
		return
	}
	switch takes, is := depth(want), depth(recv); {
	case takes > 1 && is < takes:
		c.rule(x, Error, "mismatch", "`"+m.Name+"` is a method of `"+c.fmt(want)+"`, and `"+c.text(x.X)+"` is a `"+c.fmt(recv)+"`")
	case takes < 2 && is > 1:
		c.rule(x, Error, "mismatch", "V does not find the method `"+m.Name+"` of `"+c.text(x.X)+"`, which is a `"+c.fmt(recv)+"`: write `(*"+c.text(x.X)+")."+m.Name+"()`")
	}
}

// comparator looks at the function that the method called name, `sort_with_compare` or the like,
// takes for a list of type recv, once its type is known: V gives it two references to elements.
// told is how much was reported before.
func (c *checker) comparator(call *syntax.Call, name string, recv Type, told int) {
	list, ok := c.base(recv).(*Array)
	if !ok || len(call.Args) != 1 || c.silent() || c.failed(told) || !known(list.Elem) {
		return
	}
	x, elem := call.Args[0].X, list.Elem
	f, ok := c.base(c.info.typeOf(x)).(*Fn)
	if _, isLambda := x.(*syntax.Lambda); isLambda || !ok || !isFunction(x) {
		return
	}
	var params []*syntax.Param
	here := false
	switch x := x.(type) {
	case *syntax.FnLit:
		params, here = x.Params, true
	case *syntax.Ident:
		if o := c.lookup(Plain(x.Name)); o != nil {
			if d, ok := o.Node.(*syntax.FnDecl); ok {
				params, here = d.Params, o.Unit == c.unit
			}
		}
	}
	bad := false
	for i, p := range params {
		if i == 2 || i == len(f.Params) {
			break
		}
		t := f.Params[i].Type
		if f.Params[i].Mut || !known(t) || c.nature(deref(t)) == unclear || c.nature(deref(elem)) == unclear {
			continue
		}
		if to, ok := c.under(t).(*Pointer); ok && identical(c.w.unaliased(c.pkg, to.Elem), c.w.unaliased(c.pkg, elem)) {
			continue
		}
		at := syntax.Node(x)
		if here { // as V, which reports it where the function is
			at = p
		}
		bad = true
		c.mistake(at, "mismatch", "`"+name+"` gives `&"+c.fmt(elem)+"` to its function, and this takes `"+c.fmt(t)+"`")
	}
	if !bad && !isPointer(elem) && (len(f.Params) != 2 || known(f.Ret) && !isNumber(c.under(f.Ret))) {
		c.mistake(x, "mismatch", "`"+name+"` needs a function such as `fn (a &"+c.fmt(elem)+", b &"+c.fmt(elem)+") int`, not `"+c.fmt(f)+"`")
	}
}
