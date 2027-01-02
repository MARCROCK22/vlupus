package sema

import (
	"slices"
	"strconv"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// entries looks at what is written in a map, before its types are known.
func (c *checker) entries(x *syntax.MapLit) {
	if len(x.Keys) == 0 {
		return
	}
	none := true
	for _, v := range x.Vals {
		if none = isNone(v); !none {
			break
		}
	}
	if none {
		c.mistake(x.Vals[0], "no-type", "`none` does not tell what the map holds: write its type, as in `?int(none)`")
	}
	switch x.Keys[0].(type) {
	case *syntax.Lit, *syntax.StringLit:
	default:
		return
	}
	if len(x.Keys) == 1 {
		return
	}
	seen := make(map[string]bool, len(x.Keys))
	for _, k := range x.Keys {
		key := ""
		switch k := k.(type) {
		case *syntax.StringLit:
			if k.Prefix != 0 || len(k.Parts) > 0 {
				continue
			}
			if key = c.source(k); len(key) < 2 {
				continue // one that is being written
			}
			key = key[1 : len(key)-1]
		case *syntax.Lit:
			if k.Kind != syntax.Number {
				continue
			}
			key = k.Text
			if n, huge, ok := integerOf(key); ok && !huge {
				key = strconv.FormatUint(n, 10)
			} else if f, err := strconv.ParseFloat(key, 64); err == nil && !ok {
				key = strconv.FormatFloat(f, 'e', -1, 64)
			}
		default:
			continue
		}
		if seen[key] {
			c.mistake(k, "duplicate", "the key `"+c.source(k)+"` is twice in this map")
		}
		seen[key] = true
	}
}

// slot looks at x, of type from, which is a key or a value of a map where one of type to goes, and
// tells whether V takes it. V does not convert what is written in a map.
func (c *checker) slot(x syntax.Expr, to, from Type, what string) {
	if what == "value" && (c.turnsInto(x, to, from, what) || c.unsafelyTurns(x, to, from, what)) {
		return
	}
	p, far := from.(*Pointer)
	bad := far && identical(p.Elem, to) && known(to) && !isAddress(c.under(to)) && c.interfaceOf(to) == nil && c.plainlyOrUnsafe()
	if l, ok := x.(*syntax.Lit); ok {
		bad = bad || l.Kind == syntax.Rune && from == Rune && isNumber(c.under(to)) && c.under(to) != Rune ||
			what == "value" && from == FloatLit && l.Kind == syntax.Number && c.under(to) == F32
	}
	if !bad && what == "value" && isOption(to) && from != nil && from != None && known(to) {
		_, wrapped := unwrap(from)
		_, inside := x.(*syntax.Paren)
		bad = !wrapped && !inside && c.assignable(to, from)
	}
	if !bad {
		c.assign(x, to, from, what)
	} else if !c.unit.File.Translated {
		c.mistake(x, "mismatch", what+": expected `"+c.fmt(to)+"`, not `"+c.fmt(settle(from))+"`")
	}
}

// cannotMix reports whether the keys or the values of the map x, which are of type u, cannot be in
// one that has them of type t.
func (c *checker) cannotMix(x syntax.Expr, t, u Type) bool {
	if identical(c.under(t), c.under(u)) {
		return false
	}
	a, b := c.nature(t), c.nature(u)
	return isOption(t) != isOption(u) || c.elemsDiffer(x, x, t, u) ||
		a != unclear && b != unclear && (a == aSum || a == anInterface || b == aSum || b == anInterface)
}

// follows reports whether the list x, of type t, can be in a map after first, of type is: one that
// is written there, as `[1]`, lets the others be of anything that its elements convert to.
func (c *checker) follows(first, x syntax.Expr, is, t Type) bool {
	if _, ok := first.(*syntax.ArrayLit); !ok {
		return false
	}
	a, b := elemOf(c.under(is)), elemOf(c.under(t))
	if a == nil || b == nil {
		return false
	}
	_, written := x.(*syntax.ArrayLit)
	return c.assignable(b, a) || written && isNumber(a) && isNumber(b)
}

// hashable reports the map in t whose key V cannot look for: a struct, a list or a map. at is
// what t is written in.
func (c *checker) hashable(at syntax.Node, t Type) {
	if m, ok := c.under(t).(*Map); ok {
		if r, ok := c.under(m.Val).(*Result); ok {
			c.mistake(at, "invalid", "a map cannot hold results: use `?"+c.fmt(r.Elem)+"`")
			return
		}
	}
	if key := c.keyless(t, nil, 0); key != nil {
		if n, o := c.declOf(key); o != nil && len(n.Args) == 0 && len(o.TypeParams()) > 0 { // what it lacks is told already
			return
		}
		c.mistake(at, "key", "`"+c.fmt(key)+"` cannot be the key of a map: only numbers, strings, enums and the like can")
	}
}

// keyless returns the key of the first map in t that V does not have. in holds the structs that
// t is in: those with arguments can have a map of any of them.
func (c *checker) keyless(t Type, in []*Object, depth int) Type {
	if depth > 8 { // as `type A = []A`
		return nil
	}
	switch u := c.under(t).(type) {
	case *Map:
		if key := c.badKey(u.Key); key != nil {
			return key
		}
		return c.keyless(u.Val, in, depth+1)
	case *Array:
		return c.keyless(u.Elem, in, depth+1)
	case *Fixed:
		return c.keyless(u.Elem, in, depth+1)
	case *Option:
		return c.keyless(u.Elem, in, depth+1)
	case *Named:
		if len(u.Args) == 0 {
			return nil
		}
		o := c.w.decl(c.pkg, u)
		if o == nil || o.Kind != StructObj || slices.Contains(in, o) {
			return nil
		}
		args := typeArgs(o.TypeParams(), u.Args)
		for _, f := range c.w.info(o).fields {
			if key := c.keyless(subst(f.Type, args), append(in, o), depth+1); key != nil {
				return key
			}
		}
	}
	return nil
}

func (c *checker) badKey(t Type) Type {
	switch u := c.under(t).(type) {
	case *Array, *Map:
		return t
	case *Fixed:
		if _, nested := c.under(u.Elem).(*Fixed); !nested {
			return c.badKey(u.Elem)
		}
	case *Named:
		if c.nature(u) == aStruct {
			return t
		}
	}
	return nil
}

// looksUp reports x, which takes a value out of the map m and does not say what to do if there is
// none, where V wants to know: a reference would be to nothing.
func (c *checker) looksUp(x *syntax.Index, m *Map) {
	why := ""
	switch {
	case c.strict():
		why = "this file is `@[strict_map_index]`, and the key may be missing"
	case c.unsafe > 0:
		return
	case c.nature(m.Val) == aFn && isA[*syntax.Paren](c.callee) && bare(c.callee) == syntax.Expr(x): // V lets `(m[key])()` fail when it runs
		return
	case c.nature(m.Val) == aSum, c.nature(m.Val) == aFn:
		why = "there is no `" + c.fmt(m.Val) + "` for a key that is missing"
	case c.points(m.Val, 0):
		why = "a value for a key that is missing would point to nothing"
	default:
		return
	}
	c.mistake(x, "key", why+": say what to do then, as in `m[key] or { ... }`")
}

// oldMap reports `map{}`, which only a few modules of V can still write.
func (c *checker) oldMap(x syntax.Expr) {
	switch c.unit.Module {
	case "builtin", "os", "strconv", "sync":
	default:
		c.errorf(x, "invalid", "write the type of the map, as in `map[string]int{}`")
	}
}

// without reports x if it is a `{}` where nothing tells what the map holds.
func (c *checker) without(x syntax.Expr) {
	if m, ok := x.(*syntax.MapLit); ok && len(m.Keys)+len(m.Spread) == 0 {
		c.mistake(m, "no-type", "nothing tells what `{}` holds: write its type, as in `map[string]int{}`")
	}
}

// noMap reports the `{}` x where a value of type t, which is no map, has to be.
func (c *checker) noMap(x *syntax.MapLit, t Type) {
	if len(x.Keys)+len(x.Spread) > 0 || t == nil || !known(t) || !c.ruled() {
		return
	}
	use := ""
	switch u := c.base(t).(type) {
	case *Map, *TypeParam:
		return
	case *Array:
		use = ": use `[]`"
	case *Basic:
		if isRawPointer(u) || u == Nil || u == None || u == Void {
			return
		}
	case *Named:
		o := c.w.decl(c.pkg, u)
		if o == nil || o.Unsure || o.Kind == InterfaceObj {
			return
		}
		switch {
		case o.Kind == SumObj:
			if slices.ContainsFunc(c.w.info(o).variants, func(v Type) bool { return isA[*Map](c.under(v)) }) {
				return
			}
		case u.Name == inlineStruct:
			use = ": use `struct{}`"
		case o.Kind != StructObj:
		case isA[*Pointer](c.under(t)):
			use = ": use `&" + c.fmt(u) + "{}`"
		default:
			use = ": use `" + c.fmt(u) + "{}`"
		}
	}
	what := "`" + c.fmt(t) + "`"
	if use == ": use `struct{}`" {
		what = "a struct"
	}
	c.rule(x, Error, "mismatch", "`{}` is an empty map, and this has to be "+what+use)
}

// emptyAs reports the `{}` x that is converted to a t, if that is no map: V takes it for a map of texts to numbers.
func (c *checker) emptyAs(x *syntax.MapLit, t Type) {
	t, _ = unwrap(t)
	if len(x.Keys)+len(x.Spread) > 0 || !known(t) || !c.plainlyOrUnsafe() {
		return
	}
	own := &Map{String, Int}
	n, o := c.declOf(c.under(t))
	switch {
	case isA[*Map](c.under(pointed(c.under(t)))):
		c.rule(x, Error, "cast", "a map is a value, and `"+c.fmt(t)+"` a reference: keep the map in a variable, and write `&` before its name")
	case o != nil && !o.Unsure && o.Kind == SumObj && !c.listsType(n, own, map[*Object]bool{}):
		c.rule(x, Error, "cast", "`{}` is a `map[string]int` here, which is not a variant of `"+c.fmt(t)+"`: write the type of the map, as in `map[string]string{}`")
	case o != nil && !o.Unsure && o.Kind == InterfaceObj:
		if why := c.notIface(n, o, t, own); why != "" {
			c.rule(x, Error, "cast", why)
		}
	case isRawPointer(c.base(t)):
		c.rule(x, Error, "cast", "`{}` is an empty map, which cannot be cast to `"+c.fmt(t)+"`")
	default:
		c.noMap(x, t)
	}
}

// strict reports whether every look into a map of this file needs an `or`.
func (c *checker) strict() bool {
	m := c.unit.File.Module
	return m != nil && hasAttr(m.Attrs, c.unit.File.Src, "strict_map_index")
}
