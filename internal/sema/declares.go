package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of the types that the code declares: what they can hold, which cannot
// be themselves, and what the types that they are written with need.

// ruled reports whether rules about how a declaration is written say something here: the first
// time that it is read, out of what is silent.
func (c *checker) ruled() bool {
	return !c.silent() && c.given == nil && c.raw == nil && c.pkg.Name != "builtin"
}

// headed is the declaration whose types are being read, for the names in them that V does not
// take.
type headed struct {
	what  string // "function", "struct", "interface" or "type"; nothing outside of one
	name  *syntax.Ident
	own   bool // it has type parameters
	told  bool // that it lacks them
	noAny bool // it is not the type of a parameter
}

// letter reports a name of one letter that nobody declares, which V takes for a type parameter.
func (c *checker) letter(id *syntax.Ident) {
	if c.silent() {
		return
	}
	h := &c.heading
	switch {
	case h.what == "" && len(c.tparams) > 0 && c.fn != nil: // V sees it only in some places
		if slices.Contains(c.strange, id.Name) || !c.exact && c.matches(id.Name) {
			return
		}
		c.rule(id, Error, "unknown-type", "unknown type `"+id.Name+"`: this function has no type parameter with that name")
	case h.what == "" && c.fn != nil:
		c.rule(id, Error, "unknown-type", "unknown type `"+id.Name+"`: only a function that declares it, as `fn name["+id.Name+"]()`, can use it")
	case h.what == "" || h.told:
	case h.what == "function" || h.own:
		c.strange = append(c.strange, id.Name)
		c.rule(id, Error, "type-parameter", "`"+id.Name+"` is not a type parameter of this "+h.what)
	default:
		h.told = true
		c.rule(h.name, Error, "type-parameter", "`"+h.name.Name+"` uses the type parameter `"+id.Name+"`, and has to declare it: `"+h.name.Name+"["+id.Name+"]`")
	}
}

// matches reports whether a `$if` of this declaration gives a meaning to the letter name, as V in `$if T is &V`.
func (c *checker) matches(name string) (found bool) {
	in := func(x syntax.Expr) {
		if p, ok := x.(*syntax.PrefixType); ok && (p.Op == syntax.Question || p.Op == syntax.Not) {
			x = p.X // V knows none there
		}
		if isA[*syntax.Ident](x) {
			return
		}
		syntax.Walk(x, func(n syntax.Node) bool {
			id, ok := n.(*syntax.Ident)
			found = found || ok && id.Name == name
			return !found
		})
	}
	for _, s := range c.info.stmts {
		syntax.Walk(s, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.If:
				for _, b := range n.Branches {
					if n.Comptime && b.Cond != nil {
						syntax.Walk(b.Cond, func(n syntax.Node) bool {
							if y, ok := n.(*syntax.Binary); ok && (y.Op == syntax.KwIs || y.Op == syntax.NotIs) {
								in(y.Y)
							}
							return !found
						})
					}
				}
			case *syntax.Match:
				for _, b := range n.Branches {
					for _, x := range b.Conds {
						if n.Comptime {
							in(x)
						}
					}
				}
			}
			return !found
		})
	}
	return found
}

// ofLanguage reports the names that only the runtime can write as types.
func (c *checker) ofLanguage(id *syntax.Ident) {
	switch {
	case c.heading.what == "":
	case id.Name != "any":
		if c.pkg.Name != "builtin" {
			c.rule(id, Error, "unknown-type", "unknown type `"+id.Name+"`")
		}
	case c.heading.noAny:
		c.rule(id, Error, "type", "`any` cannot be here: use an interface or a sum type")
	}
}

// bareGeneric returns the type with type parameters that is in t without them. inside tells if it
// is what a list or a map holds.
func (c *checker) bareGeneric(t Type) (o *Object, inside bool) {
	for {
		switch x := t.(type) {
		case *Pointer:
			t = x.Elem
		case *Option:
			t = x.Elem
		case *Result:
			t = x.Elem
		case *Array:
			t, inside = x.Elem, true
		case *Fixed:
			t, inside = x.Elem, true
		case *Map:
			if o, _ := c.bareGeneric(x.Key); o != nil {
				return o, true
			}
			t, inside = x.Val, true
		case *Named:
			if len(x.Args) > 0 {
				return nil, false
			}
			if o := c.w.decl(c.pkg, x); o != nil && o.Lang == "" && !o.Unsure && len(o.TypeParams()) > 0 {
				return o, inside
			}
			return nil, false
		default:
			return nil, false
		}
	}
}

// needsArgs reports that the type o is written without its type parameters.
func (c *checker) needsArgs(n syntax.Node, o *Object) {
	args := strings.Join(o.TypeParams(), ", ")
	c.rule(n, Error, "type-parameter", "`"+o.Name+"` needs its type parameters: `"+o.Name+"["+args+"]`, or types in their place")
}

// fieldTypeRules reports a type that the field f of a struct cannot have.
func (c *checker) fieldTypeRules(f *syntax.Field, t Type) {
	bad := func(msg string) { c.rule(f.Type, Error, "type", msg) }
	switch c.under(t).(type) {
	case *Tuple:
		bad("a field holds one value: declare a struct for several")
	case *Result:
		bad("a field cannot hold a result: use an option, `?`")
	}
	if t == None {
		bad("`none` is not the type of a field")
	}
	if a, ok := f.Type.(*syntax.ArrayType); ok && a.Len != nil && f.Default != nil {
		if d, ok := a.Len.(*syntax.ComptimeCall); ok && d.Name.Name == "d" {
			c.rule(f.Default, Error, "size", "this cannot be here, as `-d` can give the array another size")
		}
	}
	if p, ok := f.Type.(*syntax.PrefixType); ok && p.Op == syntax.Question && p.X != nil {
		if inner := c.typeWritten(p.X); inner != nil {
			if _, named := inner.(*Named); named {
				if _, twice := c.under(inner).(*Option); twice {
					bad("`" + c.fmt(inner) + "` is an option already: write it without `?`")
				}
			}
		}
	}
	if o, inside := c.bareGeneric(t); o != nil && (o.Kind != InterfaceObj || !inside) {
		c.needsArgs(f.Type, o)
	}
}

// typeWritten is the type that x names, without noting nor reporting anything.
func (c *checker) typeWritten(x syntax.Expr) Type {
	by := *c.env
	by.c = nil
	return by.typ(x)
}

// unclear reports whether something that V forgives is inside of a field, and not between them, as
// it is when several share a line.
func (c *checker) unclear(d *syntax.StructDecl) bool {
	return slices.ContainsFunc(c.loose, func(s syntax.Span) bool {
		return slices.ContainsFunc(d.Fields, func(f *syntax.Field) bool { return f.Pos() < s.Pos() && s.End() < f.End() })
	})
}

// structRules reports a struct that would have itself inside, and what cannot be embedded.
func (c *checker) structRules(d *syntax.StructDecl, o *Object) {
	if o == nil || d.Lang != "" || !c.ruled() {
		return
	}
	in := c.w.info(o)
	told := false
	embed := 0
	for _, f := range d.Fields {
		var t Type
		if f.Name == nil {
			if t = in.embeds[embed]; embed < len(in.embeds)-1 {
				embed++
			}
			c.embedded(f, t)
		} else if i := slices.IndexFunc(in.fields, func(x *Object) bool { return x.Node == syntax.Node(f) }); i >= 0 {
			t = in.fields[i].Type
			if c.withoutFields(t) {
				c.rule(f.Type, Error, "type", "nobody knows what `"+c.fmt(t)+"` has, so a field can only be a reference to it: `&"+c.fmt(t)+"`")
			}
		}
		if t == nil || told || len(d.TypeParams) > 0 { // V says nothing of a circle with a generic struct
			continue
		}
		if opt, ok := c.under(t).(*Option); ok && o.Same(c.structOf(opt.Elem)) {
			c.rule(f.Type, Error, "recursive", "`"+o.Name+"` cannot have itself inside, not even as an option: use `?&"+o.Name+"`")
			continue
		}
		if f.Name != nil && f.Default != nil && o.Same(c.structOf(t)) {
			c.rule(f.Name, Error, "recursive", "`"+o.Name+"` cannot have itself inside: use `&"+o.Name+"`, or `[]"+o.Name+"`")
			continue
		}
		if list, ok := c.under(t).(*Array); ok && f.Default != nil && o.Same(c.structOf(list.Elem)) {
			c.rule(f.Default, Error, "recursive", "a list of `"+o.Name+"` cannot have a value here: it is empty without one")
			continue
		}
		if c.reaches(t, o, nil) {
			told = true
			c.rule(d.Name, Error, "recursive", "`"+o.Name+"` has itself inside, through `"+fieldName(f, c.unit.File.Src)+"`: use a reference, `&`, or a list")
		}
	}
}

// withoutFields reports whether t is another name for a struct of C that is declared as `@[typedef]` and has
// no fields.
func (c *checker) withoutFields(t Type) bool {
	n, ok := t.(*Named)
	if !ok || !c.isAlias(n) {
		return false
	}
	of, ok := c.under(n).(*Named)
	if !ok || of.Mod != "C" {
		return false
	}
	o := c.w.decl(c.pkg, of)
	return o != nil && o.Kind == StructObj && !o.Unsure && o.HasAttr("typedef") && len(c.w.info(o).fields) == 0 && len(c.w.info(o).embeds) == 0
}

func fieldName(f *syntax.Field, src string) string {
	if f.Name != nil {
		return f.Name.Name
	}
	return syntax.Span{P: int32(f.Type.Pos()), E: int32(f.Type.End())}.Text(src)
}

// structOf returns the struct that t is, nil if it is something else.
func (c *checker) structOf(t Type) *Object {
	if n, ok := c.under(t).(*Named); ok {
		if o := c.w.decl(c.pkg, n); o != nil && o.Kind == StructObj {
			return o
		}
	}
	return nil
}

// reaches reports whether a value of type t has one of the struct o in it. V tells it of the one
// of a circle that is declared the last.
func (c *checker) reaches(t Type, o *Object, seen []*Object) bool {
	for range maxLevels {
		f, ok := c.under(t).(*Fixed)
		if !ok {
			break
		}
		t = f.Elem
	}
	x := c.structOf(t)
	switch {
	case x == nil || x.Pkg != o.Pkg && x.local() == o.local() || slices.Contains(seen, x) || len(x.TypeParams()) > 0:
		return false // those of a module that is imported cannot name what imports it
	case x.Same(o):
		return true
	case x.Unit == o.Unit && x.Span.P > o.Span.P || x.Unit != o.Unit && x.Unit.Path > o.Unit.Path:
		return false
	}
	seen = append(seen, x)
	in := c.w.info(x)
	return slices.ContainsFunc(in.fields, func(f *Object) bool { return c.reaches(f.Type, o, seen) }) ||
		slices.ContainsFunc(in.embeds, func(t Type) bool { return c.reaches(t, o, seen) })
}

func (o *Object) local() bool { return o.near != nil }

// embedded reports what a struct cannot have embedded.
func (c *checker) embedded(f *syntax.Field, t Type) {
	const nameless = "only a struct or an interface can be here without the name of a field before it"
	n, ok := t.(*Named)
	if !ok {
		switch t.(type) { // V says nothing, and there is no way to ask for it
		case *Basic, *Array, *Fixed, *Map, *Chan, *Option, *Fn:
			if known(t) {
				c.rule(f.Type, Error, "type", nameless)
			}
		}
		return
	}
	o := c.w.decl(c.pkg, n)
	if o == nil {
		return
	}
	if (o.Kind == EnumObj || o.Kind == SumObj) && o.Lang == "" {
		c.rule(f.Type, Warning, "type", nameless)
		return
	}
	if o.Kind == StructObj && len(o.Attrs()) > 0 && o.HasAttr("attribute") {
		c.rule(f.Type, Error, "attribute", "`"+o.Name+"` is an attribute, which cannot be embedded")
		return
	}
	if o.Kind != AliasObj {
		return
	}
	u := c.under(t)
	for {
		p, ok := u.(*Pointer)
		if !ok {
			break
		}
		u = p.Elem
	}
	switch u := c.under(u).(type) {
	case nil, *Fn, *TypeParam:
	case *Named:
		if x := c.w.decl(c.pkg, u); x == nil || x.Kind == StructObj || x.Kind == InterfaceObj {
			return
		}
		c.rule(f.Type, Error, "type", "`"+c.fmt(t)+"` is not a struct, but another name for `"+c.fmt(u)+"`")
	default:
		c.rule(f.Type, Error, "type", "`"+c.fmt(t)+"` is not a struct, but another name for `"+c.fmt(u)+"`")
	}
}

// implementsRules reports the interfaces that a struct says to implement and does not.
func (c *checker) implementsRules(d *syntax.StructDecl, o *Object) {
	if o == nil || !c.ruled() {
		return
	}
	var seen []*Object
	for _, x := range d.Implements {
		n, ok := c.typeWritten(x).(*Named)
		if !ok {
			continue
		}
		in := c.w.decl(c.pkg, n)
		if in == nil {
			continue
		}
		if in.Kind != InterfaceObj {
			c.rule(x, Error, "interface", "`"+c.fmt(n)+"` is not an interface")
			continue
		}
		if len(n.Args) == 0 && len(in.TypeParams()) > 0 {
			c.needsArgs(x, in)
			continue
		}
		if slices.ContainsFunc(seen, in.Same) {
			c.rule(x, Error, "interface", "`"+in.Name+"` is already in the list")
			continue
		}
		seen = append(seen, in)
		if i, ok := in.Node.(*syntax.InterfaceDecl); ok && i.Spec && len(d.TypeParams) > 0 {
			c.rule(x, Error, "interface", "a struct with type parameters cannot implement a `spec interface`")
			continue
		}
		if !known(n) || len(d.TypeParams) > 0 {
			continue
		}
		if why := c.failing(named(o, nil), n, in); why != "" {
			c.rule(d.Name, Error, "interface", "`"+o.Name+"` does not implement `"+c.fmt(n)+"`: "+why)
		}
	}
}

// typeRules reports what is wrong with a sum type or with another name for a type, and begins to
// read its types.
func (c *checker) typeRules(d *syntax.TypeDecl, o *Object) {
	if len(d.Variants) == 0 {
		return
	}
	if d.Lang == "" {
		c.heading = headed{what: "type", name: d.Name, own: len(d.TypeParams) > 0, noAny: true}
	}
	if len(d.Variants) > 1 {
		c.sumRules(d, o)
	} else {
		c.aliasRules(d, o)
	}
}

// sumRules reports what a sum type cannot hold.
func (c *checker) sumRules(d *syntax.TypeDecl, o *Object) {
	if o == nil || !c.ruled() {
		return
	}
	list := c.w.info(o).variants
	if len(list) != len(d.Variants) {
		return
	}
	for i, t := range list {
		x := d.Variants[i]
		if t == nil {
			continue
		}
		if _, ok := t.(*Result); ok {
			c.rule(x, Error, "type", "a sum type cannot hold a result")
			continue
		}
		if known(t) && slices.ContainsFunc(list[:i], func(u Type) bool { return known(u) && identical(t, u) }) {
			c.rule(x, Error, "redefined", "`"+c.fmt(t)+"` is already one of the types of `"+o.Name+"`")
			continue
		}
		if g, inside := c.bareGeneric(t); g != nil && !inside {
			if _, direct := t.(*Named); direct && g.Kind != InterfaceObj {
				c.needsArgs(x, g)
				continue
			}
		}
		if n, ok := t.(*Named); ok && len(n.Args) > 0 {
			i := slices.IndexFunc(n.Args, func(a Type) bool {
				p, ok := a.(*TypeParam)
				return ok && !slices.ContainsFunc(d.TypeParams, func(own *syntax.Ident) bool { return own.Name == p.Name })
			})
			if i >= 0 { // it has been told
				continue
			}
		}
		c.holdsItself(x, t, o)
	}
}

// namedRules reports what the variants of the sum type o cannot hold.
func (c *checker) namedRules(o *Object) {
	if o == nil || !c.ruled() {
		return
	}
	in := c.w.info(o)
	for i, t := range in.payloads {
		call, ok := in.names[i].Node.(*syntax.Call)
		if !ok || len(call.Args) != 1 || t == nil {
			continue
		}
		if x := call.Args[0].X; isA[*Result](t) {
			c.rule(x, Error, "type", "a variant cannot hold a result: use an option, `?`")
		} else {
			c.holdsItself(x, t, o)
		}
	}
}

// holdsItself reports x, the type t that the sum type o has, if a value of it has one of o inside.
func (c *checker) holdsItself(x syntax.Expr, t Type, o *Object) {
	by, whole := c.contains(t, o, nil, nil)
	if !whole {
		return
	}
	at, msg := syntax.Node(x), "`"+o.Name+"` cannot hold itself: use `&"+o.Name+"`, or `[]"+o.Name+"`"
	if by != nil && by.Unit == c.unit {
		at = by.Span
	}
	if by != nil {
		msg = "`" + o.Name + "` has itself inside, through `" + by.Owner.Name + "." + by.Name + "`: use `&" + o.Name + "`, or `[]" + o.Name + "`"
	}
	c.rule(at, Error, "recursive", msg)
}

// contains reports whether a value of type t has one of the sum type o in it. by is the field that
// closes the circle, if it is one.
func (c *checker) contains(t Type, o, last *Object, seen []*Object) (by *Object, ok bool) {
	for range maxLevels {
		switch u := c.under(t).(type) {
		case *Fixed:
			t = u.Elem
			continue
		case *Option:
			t = u.Elem
			continue
		case *Named:
			x := c.w.decl(c.pkg, u)
			switch {
			case x == nil || x.Pkg != o.Pkg || slices.Contains(seen, x):
				return nil, false
			case x.Same(o):
				return last, true
			}
			seen = append(seen, x)
			switch in := c.w.info(x); x.Kind {
			case StructObj:
				for _, f := range in.fields {
					if by, ok := c.contains(f.Type, o, f, seen); ok {
						return by, true
					}
				}
				for _, e := range in.embeds {
					if by, ok := c.contains(e, o, last, seen); ok {
						return by, true
					}
				}
			case SumObj:
				for _, v := range slices.Concat(in.variants, in.payloads) {
					if by, ok := c.contains(v, o, last, seen); ok {
						return by, true
					}
				}
			}
		}
		return nil, false
	}
	return nil, false
}

// aliasRules reports a name that cannot be given to a type.
func (c *checker) aliasRules(d *syntax.TypeDecl, o *Object) {
	if o == nil || !c.ruled() {
		return
	}
	list := c.w.info(o).variants
	if len(list) != 1 || len(d.Variants) != 1 {
		return
	}
	x, t := d.Variants[0], list[0]
	c.env.notInside(x)
	switch t := t.(type) {
	case *Result:
		c.rule(x, Error, "type", "a result cannot have a name of its own: write `!` where it is used")
		return
	case *Basic:
		if t == None {
			c.rule(x, Error, "type", "`none` is a value, not a type")
		}
		return
	case *Array, *Fixed, *Map:
		if where := holdsAt(t, func(u Type) bool { return c.isOf(u, o) }); where != "" {
			c.rule(d.Name, Error, "recursive", "`"+o.Name+"` cannot have itself in "+where)
		}
		return
	case *Named:
		if g, _ := c.bareGeneric(t); g != nil && g.Kind != InterfaceObj && g.Kind != SumObj {
			c.needsArgs(x, g)
			return
		}
		if _, option := x.(*syntax.PrefixType); option {
			return
		}
		for i, u := 0, Type(t); i < maxLevels; i++ {
			n, ok := u.(*Named)
			if !ok {
				return
			}
			y := c.w.decl(c.pkg, n)
			if y == nil || y.Kind != AliasObj || y.Unsure {
				return
			}
			if y.Same(o) {
				c.rule(d.Name, Error, "recursive", "`"+o.Name+"` is another name for itself, through `"+c.fmt(t)+"`")
				return
			}
			v := c.w.info(y).variants
			if len(v) != 1 {
				return
			}
			if _, isFn := v[0].(*Fn); isFn && i == 0 {
				c.rule(x, Error, "type", "`"+c.fmt(t)+"` is already another name for a function type: write the function type itself")
				return
			}
			u = v[0]
		}
	}
}

func (c *checker) isOf(t Type, o *Object) bool {
	n, ok := t.(*Named)
	return ok && n.Name == o.Name && o.Same(c.w.decl(c.pkg, n))
}

// holdsAt says where in the list or map t is what f tells, nothing if it is not there.
func holdsAt(t Type, f func(Type) bool) string {
	switch t := t.(type) {
	case *Array:
		if has(t.Elem, f) {
			return "its elements"
		}
	case *Fixed:
		if has(t.Elem, f) {
			return "its elements"
		}
	case *Map:
		if has(t.Key, f) {
			return "its keys"
		}
		if _, isFn := t.Val.(*Fn); !isFn && has(t.Val, f) {
			return "its values"
		}
	}
	return ""
}

// interfaceRules reports the members of an interface that do not go together, and one that embeds
// itself.
func (c *checker) interfaceRules(d *syntax.InterfaceDecl, o *Object) {
	if o == nil || !c.ruled() {
		return
	}
	in := c.w.info(o)
	for _, m := range d.Methods {
		name := Plain(m.Name.Name)
		if slices.ContainsFunc(in.fields, func(f *Object) bool {
			_, isFn := c.under(f.Type).(*Fn)
			return isFn && f.Name == name
		}) {
			c.rule(m.Name, Error, "redefined", "there is already a field `"+name+"` that can be called")
		}
	}
	for _, m := range d.Methods {
		for _, p := range m.Params {
			if p.Name != nil {
				c.notReserved(p.Name)
			}
		}
	}
	for i, f := range d.Fields {
		if i < len(in.fields) && f.Type != nil && c.isOf(c.under(in.fields[i].Type), o) {
			c.rule(f.Type, Error, "recursive", "`"+o.Name+"` cannot have itself inside, as no value could be the first: use `?"+c.fmt(in.fields[i].Type)+"`")
		}
	}
	if len(d.Embeds) == 0 {
		return
	}
	for i, x := range d.Embeds {
		if i < len(in.embeds) && c.embedsIn(in.embeds[i], o, nil) {
			c.rule(x, Error, "recursive", "`"+o.Name+"` cannot have itself inside")
			return
		}
	}
	if len(d.TypeParams) == 0 {
		c.sameMembers(d, o)
	}
}

// embedsIn reports whether the interface t has o in it, looking only at those that V has read before.
func (c *checker) embedsIn(t Type, o *Object, seen []*Object) bool {
	n, x := c.iface(t)
	switch {
	case n == nil || x.Pkg != o.Pkg || slices.Contains(seen, x):
		return false
	case x.Same(o):
		return true
	case x.Unit == o.Unit && x.Span.P > o.Span.P || x.Unit != o.Unit && x.Unit.Path > o.Unit.Path:
		return false
	}
	seen = append(seen, x)
	return slices.ContainsFunc(c.w.info(x).embeds, func(t Type) bool { return c.embedsIn(t, o, seen) })
}

// sameMembers reports a method that an interface has twice, through those that it embeds, in two
// ways.
func (c *checker) sameMembers(d *syntax.InterfaceDecl, o *Object) {
	have := map[string]*Object{}
	var seen []*Object
	var walk func(x *Object) bool
	walk = func(x *Object) bool {
		if slices.Contains(seen, x) || len(x.TypeParams()) > 0 {
			return true
		}
		seen = append(seen, x)
		in := c.w.info(x)
		for _, m := range in.methods {
			old := have[m.Name]
			if old == nil {
				have[m.Name] = m
				continue
			}
			if a, b := c.w.Signature(old), c.w.Signature(m); a != nil && b != nil && !c.sameCall(a, b) {
				c.rule(d.Name, Error, "redefined", "`"+o.Name+"` gets two methods `"+m.Name+"` that are not alike: from `"+old.Owner.Name+"` and from `"+m.Owner.Name+"`")
				return false
			}
		}
		for _, t := range in.embeds {
			if _, y := c.iface(t); y != nil && !walk(y) {
				return false
			}
		}
		return true
	}
	walk(o)
}

// sameCall reports whether two functions take and give the same, or it is not known.
func (c *checker) sameCall(a, b *Fn) bool {
	if len(a.Params) != len(b.Params) || a.Variadic != b.Variadic {
		return false
	}
	same := func(a, b Type) bool {
		a, b = c.under(a), c.under(b)
		return !known(a) || !known(b) || identical(a, b)
	}
	for i := range a.Params {
		if a.Params[i].Mut != b.Params[i].Mut || a.Params[i].Kind != b.Params[i].Kind || !same(a.Params[i].Type, b.Params[i].Type) {
			return false
		}
	}
	return same(a.Ret, b.Ret)
}

// failing says why a type t does not implement the interface n, declared by o. It says nothing if it
// does, or if something is not known.
func (c *checker) failing(t Type, n *Named, o *Object) string {
	given := t
	if t = deref(t); !known(t) || !known(n) {
		return ""
	}
	spec := false
	if d, ok := o.Node.(*syntax.InterfaceDecl); ok && d.Spec {
		if why := c.notDeclared(t, o); why != "" {
			return why
		}
		spec = true
	}
	p := &proof{env: c.env, bound: map[string]Type{}, open: []comparison{{o, t}}}
	_, from := p.iface(t)
	demands := p.demands(n, o)
	if len(demands) > 0 && !c.unit.File.Translated {
		first := "field `" + demands[0].Name + "`"
		if demands[0].Method {
			first = "method `" + demands[0].Name + "`"
		}
		switch u := t.(type) {
		case *Basic:
			switch {
			case u == Char, u == Charptr:
				if demands[0].Name != "hex" {
					return "it has no " + first
				}
			case u == Nil && given != t, u == Voidptr && (given != t || c.lending):
			case u == Nil:
				return "only a reference, as `&" + c.fmt(n) + "`, can be `nil`"
			case u == Voidptr:
				return "nobody knows what it points to"
			}
		case *Array, *Map: // the methods that V declares for them do not count, and their fields do
			if i := slices.IndexFunc(demands, func(m Member) bool { return m.Method }); i >= 0 {
				return "for an interface, it has no method `" + demands[i].Name + "`"
			}
		case *Fixed, *Chan:
			return "for an interface, it has no " + first
		}
	}
	if t == Nil {
		return ""
	}
	for _, want := range demands {
		got, ok := p.gives(t, want.Name, want.Method, map[*Object]bool{})
		if !ok {
			if f, _ := want.Type.(*Fn); from == nil && want.Name == "str" && f != nil && len(f.Params) == 0 && f.Ret == String && p.printable(t) {
				continue
			}
			m, f := c.find(t, want.Name, want.Method)
			if f == unsure {
				continue
			}
			if f == present && !want.Method && (isContainer(c.under(t)) || c.under(t) == String) {
				if w, g := p.settled(want.Type, m.Type); known(w) && known(g) && !p.interchangeable(w, g) {
					return "its field `" + want.Name + "` should be a `" + c.fmt(want.Type) + "`"
				}
				continue
			}
			if want.Method {
				return "it has no method `" + want.Name + "`"
			}
			return "it has no field `" + want.Name + "`"
		}
		if !known(want.Type) || !known(got.Type) {
			continue
		}
		if want.Method {
			w, _ := want.Type.(*Fn)
			g, _ := got.Type.(*Fn)
			if !p.signature(w, g) || spec && !identical(w, g) {
				return "its method `" + want.Name + "` should be `" + c.fmt(w) + "`"
			}
			if d, ok := got.Obj.Node.(*syntax.FnDecl); ok && spec && d.Receiver != nil && (d.Receiver.Mut || !isA[*syntax.Ident](d.Receiver.Type)) {
				return "its method `" + want.Name + "` needs a receiver that is a value, neither a reference nor `mut`, because it has contracts"
			}
			if d, ok := got.Obj.Node.(*syntax.FnDecl); ok && from == nil && d.Receiver != nil && d.Receiver.Kind == syntax.KwShared {
				return "its method `" + want.Name + "` has a `shared` receiver, which no interface asks for"
			}
			if got.Mut && !want.Mut && from == nil && !c.lending {
				return "its method `" + want.Name + "` needs a `mut` receiver: declare it after `mut:` in the interface"
			}
			if d, ok := got.Obj.Node.(*syntax.FnDecl); ok && len(d.Attrs) > 0 && hasAttr(d.Attrs, got.Obj.Unit.File.Src, "unsafe") && from == nil {
				if d, ok := want.Obj.Node.(*syntax.FnDecl); ok && !hasAttr(d.Attrs, want.Obj.Unit.File.Src, "unsafe") {
					return "its method `" + want.Name + "` is `@[unsafe]`, and that of the interface is not"
				}
			}
		} else if want.Mut && !got.Mut && from == nil {
			return "its field `" + want.Name + "` has to be `mut`"
		} else if w, g := p.settled(want.Type, got.Type); !p.interchangeable(w, g) {
			return "its field `" + want.Name + "` should be a `" + c.fmt(want.Type) + "`"
		}
	}
	return ""
}

func isContainer(t Type) bool {
	_, isMap := t.(*Map)
	return isMap || isList(t)
}

// whyNot is what a report of a value of type from, where one of type to is expected, adds when to is an
// interface: what is missing.
func (c *checker) whyNot(to, from Type) string {
	if in, wrapped := unwrap(to); wrapped && in != nil && isVoid(in) {
		if _, both := unwrap(from); both && !isVoid(from) {
			return ": call it first, and `return` after it"
		}
	}
	if to == String && c.isIError(from) {
		return ": its text is `.msg()`"
	}
	if p, ok := c.under(from).(*Pointer); ok && isCount(c.under(to)) && isCount(c.under(p.Elem)) {
		return ": follow it with `*`, and convert what it points to"
	}
	n, o := c.iface(deref(to))
	if o == nil {
		return ""
	}
	if _, other := c.iface(deref(from)); other != nil {
		return ""
	}
	if why := c.failing(from, n, o); why != "" {
		return ": " + why
	}
	return ""
}
