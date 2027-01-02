package sema

import (
	"math"
	"strconv"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// unindexed reports x if its value, of type t, has nothing to look for between brackets.
func (c *checker) unindexed(x *syntax.Index, t Type, cut bool) {
	if c.unit.File.Translated {
		return
	}
	if p, ok := c.under(t).(*Pointer); ok && cut && c.under(p.Elem) != String && c.nature(p.Elem) != unclear {
		c.mistake(x, "index", "`"+c.fmt(t)+"` cannot be cut with `..`: a pointer does not know how much there is")
		return
	}
	switch c.natureOf(x.X, t) {
	case aMap:
		if cut {
			c.mistake(x, "index", "a map has no order: it cannot be cut with `..`")
		}
	case aStruct:
		if !c.standsAlone(t) {
			return
		}
		fallthrough
	case aSum, anInterface, anEnum, aFlag, aChan, aThread:
		c.mistake(x, "index", "`"+c.fmt(t)+"` cannot be indexed")
	}
}

// standsAlone reports whether t is a struct that embeds no other, from which it could get what it lacks.
func (c *checker) standsAlone(t Type) bool {
	n, ok := c.under(t).(*Named)
	if !ok {
		return false
	}
	o := c.w.decl(c.pkg, n)
	return o != nil && o.Kind == StructObj && len(c.w.info(o).embeds) == 0
}

// indexesOwn looks at x, whose type has a method [] that takes a key.
func (c *checker) indexesOwn(x *syntax.Index, key Type, cut bool) {
	many := false
	if l, ok := key.(*Array); ok {
		key, many = l.Elem, true
	}
	n, ok := key.(*Named)
	parts := ok && n.Name == "SliceIndex"
	switch {
	case len(x.Args) > 1 && !(many && parts):
		c.mistake(x.Args[1], "count", "this `[]` takes one index: only one with a parameter `[]SliceIndex` takes several")
	case cut && !parts:
		c.mistake(x.Args[0], "index", "this `[]` takes no `..`: it needs a parameter `SliceIndex` for that")
	}
}

// writesOwn looks at x, an element of an n, which op writes to with the methods of n.
func (c *checker) writesOwn(x *syntax.Index, n *Named, op syntax.Kind) {
	get, gets := c.ownMethod(n, "[]")
	set, sets := c.ownMethod(n, "[]=")
	switch {
	case !gets && !sets:
		return
	case !sets:
		c.rule(x, Error, "assign", "`"+c.fmt(n)+"` has no method `[]=`, which writes to its elements")
		return
	case op == syntax.Assign:
		return
	case op == syntax.Inc || op == syntax.Dec:
		c.rule(x, Error, "assign", "`"+op.String()+"` does not work with a `[]=` of a type: write `"+map[syntax.Kind]string{syntax.Inc: "+=", syntax.Dec: "-="}[op]+" 1`")
		return
	case !gets:
		c.rule(x, Error, "assign", "`"+c.fmt(n)+"` has no method `[]`, which `"+op.String()+"` reads the element with")
		return
	}
	from, ok := get.Type.(*Fn)
	to, ok2 := set.Type.(*Fn)
	if !ok || !ok2 || len(from.Params) != 1 || len(to.Params) != 2 || !known(from) || !known(to) {
		return
	}
	if a, b := from.Params[0].Type, to.Params[0].Type; !identical(c.under(a), c.under(b)) {
		c.rule(x, Error, "assign", "`"+op.String()+"` needs the same index for `[]`, which takes `"+c.fmt(a)+"`, and `[]=`, which takes `"+c.fmt(b)+"`")
	} else if a, b := from.Ret, to.Params[1].Type; !c.assignable(b, a) {
		c.rule(x, Error, "assign", "`"+op.String()+"` needs `[]` to give what `[]=` takes: it gives `"+c.fmt(a)+"`, not `"+c.fmt(b)+"`")
	}
}

// cut looks at x[a..b], where x is a list or a string of type u.
func (c *checker) cut(x *syntax.Index, r *syntax.Range, u Type) {
	told := false
	for _, end := range []syntax.Expr{r.Lo, r.Hi} {
		if end != nil {
			told = c.position(end, c.bound(end, Int), u, x.Gated, true, told)
		}
	}
	c.record(r, Int)
}

// position looks at x, of type t, which says where in a u: alone, or at an end of a..b. It tells
// whether it is after the last element of an array of a fixed size, and says so only if it
// was not told before.
func (c *checker) position(x syntax.Expr, t, u Type, gated, end, told bool) bool {
	switch b := c.under(t).(type) {
	case nil:
		return told
	case *Basic:
		if isNumber(b) && !isFloat(b) && b != Char {
			break
		}
		if c.unit.File.Translated && b != String {
			return told
		}
		c.mistake(x, "index", "an index must be an integer, not `"+c.fmt(settle(t))+"`")
		return told
	default:
		switch n := c.nature(t); {
		case n == unclear && !isPointer(b), !end && (n == anEnum || n == aFlag), c.unit.File.Translated:
		default:
			c.mistake(x, "index", "an index must be an integer, not `"+c.fmt(t)+"`")
		}
		return told
	}
	if gated || t != IntLit {
		return told
	}
	lit, minus := x, false
	if s, ok := x.(*syntax.Unary); ok && s.Op == syntax.Minus {
		lit, minus = s.X, true
	}
	l, ok := lit.(*syntax.Lit)
	if !ok || l.Kind != syntax.Number {
		return told
	}
	n, huge, ok := integerOf(l.Text)
	if !ok || huge {
		return told
	}
	if minus && n > 0 {
		switch u.(type) {
		case *Array, *Fixed, *Basic:
			c.mistake(x, "index", "an index cannot be negative: `#[]` counts from the end")
		}
		return told
	}
	f, ok := u.(*Fixed)
	if !ok || f.Len < 0 || told || n < uint64(f.Len) || end && n == uint64(f.Len) {
		return told
	}
	c.mistake(x, "index", "this array has "+count(int(f.Len), "element")+", and the first one is at 0")
	return true
}

// madeList looks at `[]T{len: n}` and `[n]T{}`, a list of type t. V does not look at the ones
// that are made with another name for their type.
func (c *checker) madeList(x *syntax.StructLit, l *syntax.ArrayType, t Type) {
	c.hashable(x.Type, t)
	if l.Len != nil {
		c.size(l.Len, 1)
	}
	for in, ok := l.Elem.(*syntax.ArrayType); ok; in, ok = in.Elem.(*syntax.ArrayType) {
		if in.Len != nil {
			c.size(in.Len, math.MinInt64)
		}
	}
	for i, f := range x.Fields {
		if f.Name == nil {
			return
		}
		switch f.Name.Name {
		case "len", "cap":
			if w, ok := writtenIn(f.X); ok && w.minus && (w.n > 0 || w.huge) && !inParens(f.X) {
				c.mistake(f.X, "mismatch", "the `"+f.Name.Name+"` of an array cannot be negative")
			} else if n, known := c.constInt(f.X); known && n < 0 { // V makes it, and it panics
				c.mistake(f.X, "mismatch", "the `"+f.Name.Name+"` of an array cannot be negative, and this is "+strconv.FormatInt(n, 10))
			}
		}
		for _, other := range x.Fields[:i] {
			if other.Name.Name == f.Name.Name {
				c.mistake(f.Name, "duplicate", "`"+f.Name.Name+"` is given twice")
				break
			}
		}
	}
}

// typedElements checks the elements of x, which are written after the type of the list, l: `[2]int[1, 2]`.
func (c *checker) typedElements(x *syntax.StructLit, l *syntax.ArrayType, t Type) {
	if len(x.Fields) != 1 || x.Fields[0].Name != nil {
		return
	}
	list, ok := x.Fields[0].X.(*syntax.ArrayLit)
	if !ok {
		return
	}
	n := len(list.Elems)
	if f, fixed := t.(*Fixed); fixed {
		if f.Len >= 0 && n > 0 && int(f.Len) != n {
			c.mistake(list, "count", "`"+c.fmt(t)+"` has "+count(int(f.Len), "element")+", and here "+are(n))
		}
		return
	}
	if l.Len == nil && n > 0 {
		c.mistake(list, "syntax", "only a list of fixed size has its type before its elements: write `"+c.text(list)+"`")
	}
}

// are says how many there are.
func are(n int) string {
	if n == 1 {
		return "there is 1"
	}
	return "there are " + strconv.Itoa(n)
}

// inParens reports whether x is in parentheses, or what is after its sign.
func inParens(x syntax.Expr) bool {
	if s, ok := x.(*syntax.Unary); ok {
		x = s.X
	}
	_, ok := x.(*syntax.Paren)
	return ok
}

// size looks at how many elements an array of a fixed size has, which are least or more. V only wants to
// know of those inside of others that it is constant.
func (c *checker) size(x syntax.Expr, least int64) {
	why := ""
	switch y := x.(type) {
	case *syntax.ComptimeCall:
		if y.Name.Name == "d" && len(y.Args) < 2 {
			c.rule(x, Error, "comptime", "`$d` needs a name and the value to use without it, as in `$d('size', 4)`")
			return
		}
	case *syntax.Builtin:
		if c.source(y)[0] == '$' {
			c.rule(x, Error, "size", "the size of an array has no `$` before `"+y.Kind.String()+"`")
			return
		}
	case *syntax.Ident:
		if c.unknownName(y) {
			why = "`" + y.Name + "` does not exist"
		} else if c.nature(c.typeQuietly(y)) == anEnum {
			why = "convert it, as in `int(" + y.Name + ")`"
		}
	case *syntax.Selector:
		if c.nature(c.typeQuietly(y)) == anEnum {
			why = "convert it, as in `int(" + c.source(y) + ")`"
		} else {
			why = c.noSizeOf(y)
		}
	}
	if why == "" {
		if n, ok := c.constInt(x); ok {
			if n < least && least > 0 {
				c.mistake(x, "size", "an array of a fixed size has one element at least, not "+strconv.FormatInt(n, 10))
			} else if n < least {
				c.mistake(x, "size", "an array cannot have "+strconv.FormatInt(n, 10)+" elements")
			}
			return
		}
		if why = c.varies(x); why == "" {
			return
		}
	}
	c.mistake(x, "size", "the size of the array must be a constant integer: "+why)
}

// hasBuiltin reports whether x asks for a `sizeof` or the like.
func hasBuiltin(x syntax.Expr) (found bool) {
	syntax.Walk(x, func(n syntax.Node) bool {
		found = found || isA[*syntax.Builtin](n)
		return !found
	})
	return found
}

// unknownName reports whether nothing is called as x.
func (c *checker) unknownName(x *syntax.Ident) bool {
	name := Plain(x.Name)
	o, _ := c.local(name)
	return o == nil && c.lookup(name) == nil && !IsBasic(name)
}

// varies tells why V does not know x, a number that could not be computed, while it compiles.
// It returns nothing if that is not certain.
func (c *checker) varies(x syntax.Expr) (why string) {
	switch y := x.(type) {
	case *syntax.Builtin:
		return ""
	case *syntax.ComptimeCall:
		if y.Name.Name == "env" {
			return "only `$d()` can give it while the program is compiled"
		}
	case *syntax.Ident, *syntax.Selector:
		if o := c.constantNamed(y); o != nil {
			spec, _ := o.Node.(*syntax.ConstSpec)
			if spec == nil {
				return ""
			}
			if call, ok := spec.Value.(*syntax.Call); ok && !isCast(call) {
				if f, ok := call.Fn.(*syntax.Ident); ok && !IsBasic(f.Name) && c.lookup(f.Name) != nil && c.lookup(f.Name).Kind == FnObj {
					return "a function gives `" + o.Full() + "`"
				}
			}
		}
	}
	if sel, ok := x.(*syntax.Selector); ok && sel.Sel.Name == "len" {
		if o := c.constantNamed(sel.X); o != nil && isList(c.base(c.typeQuietly(sel.X))) {
			return "V does not count the elements of `" + o.Full() + "` for this"
		}
	}
	unsure := false
	syntax.Walk(x, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.ComptimeCall, *syntax.ComptimeSelector:
			unsure = true
		case *syntax.Builtin:
			why = "`sizeof` can only be alone"
			return false
		case *syntax.If:
			unsure = unsure || n.Comptime
		case *syntax.Ident:
			if o, _ := c.local(Plain(n.Name)); o != nil && !unsure {
				why = "`" + n.Name + "` is a variable"
			}
		case *syntax.Call:
			if !isCast(n) && c.numberType(n.Fn) == nil {
				why = "a function gives it"
				return false
			}
		}
		return !unsure
	})
	if unsure {
		return ""
	}
	if t := c.under(c.typeQuietly(x)); why == "" && t != nil && (!isNumber(t) || isFloat(t)) && c.nature(t) != unclear {
		why = "this is a `" + c.fmt(settle(t)) + "`"
	}
	if l, ok := x.(*syntax.Lit); ok && why == "" && l.Kind != syntax.Number {
		why = "write a number"
	}
	return why
}

// typeless reports x if it is a `[]` where nothing tells what it holds, or a `.name` where nothing
// tells the enum that it is of.
func (c *checker) typeless(x syntax.Expr) {
	c.holdsWhat(x)
	c.whichEnum(x)
}

// holdsWhat reports x if it is a `[]` where nothing tells what it holds.
func (c *checker) holdsWhat(x syntax.Expr) {
	if l, ok := bare(x).(*syntax.ArrayLit); ok && len(l.Elems) == 0 {
		c.mistake(l, "no-type", "nothing tells what `[]` holds: write its type, as in `[]int{}`")
	}
}

// unfilled reports x, a list that is written without its `!`, where an array of a fixed size is
// expected. V takes one with as many elements, but not in an assignment.
func (c *checker) unfilled(x syntax.Expr, to Type, what string) {
	l, ok := x.(*syntax.ArrayLit)
	if !ok || l.Fixed || len(l.Elems) == 0 {
		return
	}
	to, _ = unwrap(to)
	f, ok := c.under(to).(*Fixed)
	if !ok || f.Len < 0 {
		return
	}
	for _, e := range l.Elems {
		switch e := e.(type) {
		case *syntax.Range:
			return
		case *syntax.Unary:
			if e.Op == syntax.Ellipsis {
				return
			}
		}
	}
	if n := int64(len(l.Elems)); n != f.Len {
		c.mistake(x, "mismatch", what+": expected `"+c.fmt(to)+"`, and this has "+count(int(n), "element"))
	} else if what == "assignment" {
		c.mistake(x, "mismatch", what+": expected `"+c.fmt(to)+"`, which is written with a `!` at the end: `[...]!`")
	}
}

// holdsNone reports whether a `[]` cannot take its type from u, which is expected there.
func (c *checker) holdsNone(u Type) bool {
	switch t := u.(type) {
	case *Array:
		return false
	case *Fixed:
		return t.Len > 0
	}
	return u == Voidptr || c.nature(u) != unclear
}

// alien reports whether V does not take x, of type t, into a list whose first element is of the
// type first, which nothing else tells. It answers no when it cannot tell.
func (c *checker) alien(x syntax.Expr, first, t Type) bool {
	return c.alienDepth(x, first, t, 0)
}

func (c *checker) alienDepth(x syntax.Expr, first, t Type, depth int) bool {
	if first == nil || t == nil || identical(first, t) || depth > maxLevels {
		return false
	}
	a, b := c.nature(first), c.natureOf(x, t)
	switch {
	case a == unclear || b == unclear:
		return false
	case a == aSum:
		return b == anInterface
	case b == aSum || b == anInterface:
		return true
	case a == anInterface:
		return false
	case a == aNumber && b == aNumber:
		_, own := first.(*Named)
		return c.tooWide(first, t) || isFloat(c.under(first)) && c.isWord(t) || !isFloat(c.under(first)) && isFloat(c.under(t)) && (own || c.isWord(first))
	case a == aChar || b == aChar:
		return a != b && c.under(t) != U8 && t != IntLit
	case b == aFlag:
		return a != b || c.differ(x, x, first, t)
	case a == aList && b == aList:
		if f, ok := c.under(first).(*Fixed); ok {
			_, both := c.under(t).(*Fixed)
			if l, ok := bare(x).(*syntax.ArrayLit); ok && !l.Fixed && int64(len(l.Elems)) != f.Len || !ok && !both {
				return true
			}
		}
		return c.alienInside(x, elemOf(c.under(first)), elemOf(c.under(t)), depth+1)
	case a == aMap && b == aMap:
		m, n := c.under(first).(*Map), c.under(t).(*Map)
		return !isWrittenList(x) && known(m) && known(n) && !identical(c.w.unaliased(c.pkg, m), c.w.unaliased(c.pkg, n))
	}
	return c.differ(x, x, first, t)
}

// lone reports whether one of t and u is a struct and the other a reference to one: V does not
// put both in a list.
func (c *checker) lone(t, u Type) bool {
	if isPointer(t) == isPointer(u) {
		return false
	}
	if isPointer(t) {
		t, u = u, t
	}
	return c.isStruct(t) && c.isStruct(deref(u))
}

// alienInside is alien for what the lists hold: only one that is written there may hold other
// numbers.
func (c *checker) alienInside(x syntax.Expr, first, t Type, depth int) bool {
	first = settle(first)
	if a, b := c.nature(first), c.nature(t); (a == aNumber || a == aFlag) && (b == aNumber || b == aFlag) && !isWrittenList(x) {
		return c.under(first) != c.under(t)
	}
	return c.alienDepth(x, first, t, depth)
}

func isNone(x syntax.Expr) bool {
	l, ok := x.(*syntax.Lit)
	return ok && l.Kind == syntax.KwNone
}

// byOwn looks at a, of type t, which is the index of an element that a method [] or []= finds
// by a key.
func (c *checker) byOwn(a syntax.Expr, key, t Type) {
	if _, cut := a.(*syntax.Range); cut || key == nil || !known(key) {
		return
	}
	parts := key
	if l, ok := key.(*Array); ok {
		parts = l.Elem
	}
	n, ok := parts.(*Named)
	part := ok && n.Name == "SliceIndex" // integers, of any type
	k, _ := c.under(key).(*Basic)
	whole := part || k != nil && isNumber(k) && !isFloat(k)
	b, basic := c.under(t).(*Basic)
	if _, wrapped := unwrap(t); wrapped {
		c.unhandled(a, t)
	} else if c.uncalled(a, t) {
		return
	} else if whole && (basic && !isNumber(b) || !basic && c.notIndex(t)) {
		c.mistake(a, "index", "an index must be an integer, not `"+c.fmt(settle(t))+"`")
	} else if !part {
		c.assign(a, key, t, "index")
	}
}
