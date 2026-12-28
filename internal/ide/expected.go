package ide

import (
	"cmp"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// What comes before anything else, in this order.
const (
	toSet     = -9 + iota // the fields that a literal or the options of a call can set
	toWrite               // what a value of the expected type looks like
	toLack                // none
	ofLocal               // a variable that has that type, or a member of what is before the dot
	ofField               // a field of a parameter
	ofName                // a constant, or a function that returns it
	ofModule              // those of the module that declares the type
	oneOfMany             // the types that a sum type or an interface can hold, when they are many
)

// hope is what is known of the value that is expected at a place.
type hope struct {
	typ       sema.Type // nil if it can be anything
	asked     bool      // it is a condition
	changed   bool      // the function changes it, so it needs a variable
	others    []string  // what makes no sense there: x = x
	qualifier string    // what is written before the name: `mod.`
}

// expecting finds out what is expected of the name at the place.
func (c *completer) expecting() {
	in, off, path := c.in, c.off, c.path
	if c.prefix == "" && (c.start == 0 || c.src[c.start-1] != '.') {
		if n := len(path); n > 0 && strings.TrimSpace(c.src[strings.LastIndexByte(c.src[:off], '\n')+1:off]) == "" {
			if _, ok := path[n-1].(*syntax.Block); ok { // a statement begins
				return
			}
		}
		if !c.inBody() { // to read the rest again takes longer
			return
		}
		// Nothing is written: a letter there tells it.
		at := c.here(syntax.Span{P: int32(off), E: int32(off)})
		edited := c.s.WithEdited(c.file.Edited(at.Pos(), at.End(), "a"), c.file.Version)
		v, there := near(edited, c.file.Path, at.Pos()+1)
		if v == nil {
			return
		}
		in, off, path = v.in, there, v.in.Unit.File.PathTo(there)
	}
	if c.hope.typ = in.Expected(off); c.hope.typ == nil {
		return
	}
	other := func(x syntax.Expr) {
		if x.End() < off {
			c.hope.others = append(c.hope.others, in.Unit.File.Src[x.Pos():x.End()])
		}
	}
	for i, n := range slices.Backward(path) {
		switch n := n.(type) {
		case *syntax.Ident, *syntax.Selector, *syntax.Paren:
			continue
		case *syntax.Arg:
			c.hope.changed = n.Mut
		case *syntax.MutExpr:
			c.hope.changed = true
		case *syntax.Binary:
			c.hope.asked = n.Op == syntax.AndAnd || n.Op == syntax.OrOr
			other(n.X)
		case *syntax.Unary:
			c.hope.asked = n.Op == syntax.Not
		case *syntax.If, *syntax.IfBranch, *syntax.For, *syntax.Assert:
			c.hope.asked = i > 0
		case *syntax.AssignStmt:
			for _, x := range n.Lhs {
				other(x)
			}
		}
		return
	}
}

var (
	truth  = fixed(KindKeyword, "", "false", "true")
	absent = fixed(KindKeyword, "", "none")
)

// fitting offers what a value of the expected type looks like, and the names that have it. The
// locals have been offered already.
func (c *completer) fitting() {
	h := &c.hope
	if h.typ == nil {
		return
	}
	if next := c.src[c.off:]; !h.changed && (next == "" || !isWord(next[0]) && !strings.ContainsRune("({[.", rune(next[0]))) {
		c.write(h.typ)
	}
	if h.qualifier != "" {
		return
	}
	want := h.typ
	if r, ok := want.(*sema.Result); ok {
		want = r.Elem
	}
	key, ok := sema.KeyOf(want)
	if name := sema.NameOf(want); ok && name != "" && !h.changed {
		c.offer(c.having(c.in.Pkg, want, key, ""), ofName, func(o *sema.Object) bool { return !c.reserved(o) && (len(c.path) == 0 || o.Node != c.path[0]) })
		if p := c.home(want); p != nil && !p.SameModule(c.in.Pkg) {
			for _, im := range c.in.Unit.Imports {
				if im.Name != "_" && c.in.World.Package(c.in.World.Resolve(c.in.Unit, im.Path)) == p {
					c.offer(c.having(p, want, key, im.Name+"."), ofModule, public)
				}
			}
		}
	}
}

// home returns the package that declares a type, nil if none does.
func (c *completer) home(t sema.Type) *sema.Package {
	if o := c.in.World.DeclOf(c.in.Pkg, t); o != nil && o.Pkg != c.in.World.Builtin {
		return o.Pkg
	}
	return nil
}

// fits reports whether the variable o, of type t, can be given at the place.
func (h *hope) fits(c *completer, o *sema.Object, t sema.Type) bool {
	return h.typ != nil && !o.Kind.IsType() && !slices.Contains(h.others, o.Name) && c.in.World.Fits(c.in.Pkg, h.typ, t)
}

// fields offers those of the parameter o, of type t, that have the expected type.
func (c *completer) fields(o *sema.Object, t sema.Type) {
	if _, ok := c.in.World.Under(c.in.Pkg, sema.Strip(t)).(*sema.Named); !ok {
		return
	}
	for _, m := range c.in.World.Fields(c.in.Pkg, t) {
		label := o.Name + "." + m.Name
		if m.Obj == nil || m.Obj.Kind != sema.FieldObj || slices.Contains(c.hope.others, label) || !c.in.Unit.Sees(c.in.World, c.in.Pkg, t, m.Obj) {
			continue
		}
		if score, ok := c.either(m.Name, label); ok && c.in.World.Fits(c.in.Pkg, c.hope.typ, m.Type) {
			it := &Item{Label: label, Insert: o.Spelled() + "." + m.Obj.Spelled(), Kind: KindField, obj: m.Obj}
			c.typed(it, m.Type)
			if it.Snippet == "" {
				c.loose = append(c.loose, loose{Choice{Item: it}, ofField, score})
			}
		}
	}
}

// either scores a name that can also be found by all of what comes with it.
func (q *query) either(name, whole string) (score int, ok bool) {
	score, ok = q.fits(name, strings.ToLower(name))
	if other, also := q.fits(whole, strings.ToLower(whole)); also && (!ok || other < score) {
		return other, true
	}
	return score, ok
}

// memberFits offers first what has the expected type after a dot.
func (c *completer) memberFits() {
	if c.expecting(); c.hope.typ == nil {
		return
	}
	c.front()
	for _, n := range slices.Backward(c.path) {
		if s, ok := n.(*syntax.Selector); ok {
			if id, ok := s.X.(*syntax.Ident); ok {
				c.hope.qualifier = id.Name + "."
				c.fitting()
			}
			return
		} else if _, ok := n.(*syntax.Ident); !ok {
			return
		}
	}
}

// front offers first the members among those that are offered which have the expected type.
func (c *completer) front() {
	name := sema.NameOf(c.hope.typ)
	for _, s := range slices.Clone(c.sources) {
		c.offer(s.shelf, ofLocal, func(o *sema.Object) bool {
			return o != nil && (s.keep == nil || s.keep(o)) && (o.Kind == sema.FieldObj || about(o, name)) && c.gives(o, c.hope.typ)
		}, s.edits...)
	}
}

// gives reports whether o, which is not a type, has type t, or returns it.
func (m maker) gives(o *sema.Object, t sema.Type) bool {
	of := m.world.TypeOf(o)
	switch o.Kind {
	case sema.FnObj, sema.MethodObj:
		f, ok := of.(*sema.Fn)
		return ok && f != nil && m.world.Fits(m.from, t, f.Ret)
	case sema.ConstObj, sema.GlobalObj, sema.FieldObj:
		return m.world.Fits(m.from, t, of)
	}
	return false
}

// about reports whether the declaration of o may be about the type called name, without
// finding out which types it has.
func about(o *sema.Object, name string) bool {
	in := func(x syntax.Expr) bool {
		return x != nil && strings.Contains(o.Unit.File.Src[x.Pos():x.End()], name)
	}
	value := func(typ, x syntax.Expr) bool {
		if typ != nil {
			return in(typ)
		}
		switch x := x.(type) {
		case *syntax.StringLit:
			return name == "string"
		case *syntax.Lit:
			return name != "string"
		case *syntax.StructLit:
			return in(x.Type)
		}
		return x != nil
	}
	if o.Unit == nil {
		return false
	}
	switch d := o.Node.(type) {
	case *syntax.FnDecl:
		return in(d.Ret)
	case *syntax.ConstSpec:
		return value(d.Type, d.Value)
	case *syntax.GlobalSpec:
		return value(d.Type, d.Value)
	}
	return false
}

// having returns the shelf of the constants of p that have type t, and of the functions that
// return it, also those of the type itself. word is what a file writes before their names.
func (m maker) having(p *sema.Package, t sema.Type, key, word string) *shelf {
	type havingKey struct {
		p               *sema.Package
		from, typ, word string
	}
	return m.world.Keep(havingKey{p, m.from.Key, key, word}, func() any {
		name := sema.NameOf(t)
		var objs []*sema.Object
		add := func(o *sema.Object) {
			if about(o, name) && m.gives(o, t) {
				objs = append(objs, o)
			}
		}
		p.Names(add)
		plain := len(objs)
		p.Statics(name, add)
		static := map[*sema.Object]bool{}
		for _, o := range objs[plain:] {
			static[o] = true
		}
		l := listObjects(objs)
		words := make([]string, len(objs))
		for i, o := range l.objs {
			if words[i] = word; static[o] {
				words[i] += name + "."
			}
			if words[i] != "" { // it can be found by what comes before too
				l.lower[i] = strings.ToLower(words[i] + o.Name)
				l.sets[i] = characters(l.lower[i])
			}
		}
		return newShelf(l, func(i int) *Item {
			it := m.object(l.objs[i], nil)
			if words[i] == "" {
				return it
			}
			it.Insert = words[i] + cmp.Or(it.Insert, it.Label)
			if it.Snippet != "" {
				it.Snippet = words[i] + it.Snippet
			}
			it.Label = words[i] + it.Label
			return it
		})
	}).(*shelf)
}

// form offers a text that writes a value, which label shows. It can be found by name too.
func (c *completer) form(kind ItemKind, label, name, detail string, rank int, write func(*pen, *draft) bool) {
	q := c.hope.qualifier
	if !strings.HasPrefix(label, q) {
		return
	}
	score, ok := c.either(name, label[len(q):])
	if !ok {
		return
	}
	d, p := &draft{}, c.pen(c.off)
	if !write(p, d) || p.stuck {
		return
	}
	it := &Item{Label: label[len(q):], Kind: kind, Detail: detail}
	d.into(it)
	it.Insert, it.Snippet = strings.TrimPrefix(it.Insert, q), strings.TrimPrefix(it.Snippet, q)
	c.loose = append(c.loose, loose{Choice{Item: it, Edits: p.edits()}, rank, score})
}

// text writes something with the cursor where the ¦ is.
func text(s string) func(*pen, *draft) bool {
	return func(_ *pen, d *draft) bool {
		before, after, _ := strings.Cut(s, "¦")
		d.add(before)
		d.stop("")
		d.add(after)
		return true
	}
}

// write offers what a value of type t looks like.
func (c *completer) write(t sema.Type) {
	w, pkg := c.in.World, c.in.Pkg
	switch u := w.Under(pkg, t).(type) {
	case *sema.Result:
		c.write(u.Elem)
	case *sema.Option:
		if c.hope.qualifier == "" {
			c.offer(absent, toLack, nil)
		}
		if _, alias := u.Elem.(*sema.Named); alias { // as in pen.value
			if _, ref := w.Under(pkg, u.Elem).(*sema.Pointer); ref {
				return
			}
		}
		c.write(u.Elem)
	case *sema.Basic:
		if u == sema.Bool && !c.hope.asked && c.hope.qualifier == "" {
			c.offer(truth, toWrite, nil)
		}
	case *sema.Pointer:
		if c.literal(u.Elem, "&", toWrite); !c.hope.asked {
			c.form(KindKeyword, null, "nil", c.fmt(t), toWrite, func(_ *pen, d *draft) bool { d.add(null); return true })
		}
	case *sema.Array:
		c.form(KindVariable, "[]", "[]", c.fmt(u), toWrite, text("[¦]"))
		c.empty(u, toWrite)
	case *sema.Map:
		c.form(KindVariable, "{}", "{}", c.fmt(u), toWrite, text("{¦}"))
		c.empty(u, toWrite)
	case *sema.Fixed:
		c.empty(t, toWrite)
	case *sema.Chan, *sema.TypeParam:
		c.empty(u, toWrite)
	case *sema.Fn:
		c.form(KindFunction, "fn {}", "fn", c.fmt(u), toWrite, func(p *pen, d *draft) bool { return p.function(d, u) })
	case *sema.Named:
		o := w.DeclOf(pkg, u)
		if o == nil {
			return
		}
		switch o.Kind {
		case sema.StructObj:
			c.literal(t, "", toWrite)
		case sema.EnumObj:
			if c.hope.qualifier == "" {
				c.offer(c.short(o), toWrite, nil)
			}
		case sema.SumObj:
			c.holding(w.Variants(o))
		case sema.InterfaceObj:
			if o.Name == "IError" && o.Pkg == w.Builtin {
				c.form(KindFunction, "error('')", "error", "IError", toWrite, text("error('¦')"))
			} else {
				c.holding(c.implementers(o))
			}
		}
	}
}

// many is how many types something can hold before they are no hint of what to write.
const many = 8

// holding offers what values look like of the types that a sum type or an interface can hold.
func (c *completer) holding(types []sema.Type) {
	rank := toWrite
	if len(types) > many {
		rank = oneOfMany
	}
	for _, t := range types {
		switch u := c.in.World.Under(c.in.Pkg, t).(type) {
		case *sema.Named:
			c.literal(t, "", rank)
		case *sema.Pointer:
			c.literal(u.Elem, "&", rank)
		case *sema.Array, *sema.Map:
			c.empty(t, rank)
		}
	}
}

// literal offers one of the struct t, with something before it.
func (c *completer) literal(t sema.Type, before string, rank int) {
	name := sema.NameOf(t)
	if _, ok := c.either(name, name); !ok && c.hope.qualifier != "" { // it takes longer to know more
		return
	}
	if o := c.in.World.DeclOf(c.in.Pkg, c.in.World.Under(c.in.Pkg, t)); o == nil || o.Kind != sema.StructObj {
		return
	}
	if typ := c.pen(c.off).typ(t); typ != "" {
		c.form(KindStruct, before+typ+"{}", name, "struct", rank, func(p *pen, d *draft) bool {
			d.add(before)
			return p.literal(d, t, 0)
		})
	}
}

// empty offers a value of type t without anything in it.
func (c *completer) empty(t sema.Type, rank int) {
	if typ := c.pen(c.off).typ(t); typ != "" {
		c.form(KindVariable, typ+"{}", sema.NameOf(t), "", rank, func(p *pen, d *draft) bool {
			d.add(p.typ(t) + "{")
			d.stop("")
			d.add("}")
			return true
		})
	}
}

// short returns the shelf of the values of an enum, as they are written where it is expected.
func (m maker) short(enum *sema.Object) *shelf {
	type shortKey struct{ enum *sema.Object }
	return m.world.Keep(shortKey{enum}, func() any {
		var objs []*sema.Object
		for _, o := range m.world.MembersOf(enum) {
			if o.Kind == sema.EnumValueObj {
				objs = append(objs, o)
			}
		}
		return newShelf(listObjects(objs), func(i int) *Item {
			return &Item{Label: "." + objs[i].Spelled(), Kind: KindEnumMember, Detail: enum.Name, obj: objs[i]}
		})
	}).(*shelf)
}

// implementers lists the structs of the package that implement an interface.
func (m maker) implementers(iface *sema.Object) []sema.Type {
	type implementersKey struct {
		from  *sema.Package
		iface *sema.Object
	}
	return m.world.Keep(implementersKey{m.from, iface}, func() any {
		var out []sema.Type
		if len(m.world.MembersOf(iface)) == 0 { // anything does
			return out
		}
		m.from.Types(func(o *sema.Object) {
			if o.Kind == sema.StructObj && o.Lang == "" && len(o.TypeParams()) == 0 && m.world.Implements(m.from, o, iface) {
				out = append(out, m.world.TypeOf(o))
			}
		})
		return out
	}).([]sema.Type)
}

// function writes one of type f, with names for its parameters and an empty value to return.
func (p *pen) function(d *draft, f *sema.Fn) bool {
	f = f.Shown()
	d.add("fn (")
	var names []string
	for i := range f.Params {
		x := &f.Params[i]
		typ := p.typ(x.Type)
		if typ == "" {
			return false
		}
		if i > 0 {
			d.add(", ")
		}
		name := x.Name
		if name == "" {
			name = called(x.Type)
		}
		for n, base := 2, name; slices.Contains(names, name) || syntax.Reserved(name) ||
			slices.ContainsFunc(p.in.Unit.Imports, func(im sema.Import) bool { return im.Name == name }); n++ {
			name = base + strconv.Itoa(n)
		}
		names = append(names, name)
		if f.Variadic && i == len(f.Params)-1 {
			typ = "..." + typ
		}
		d.add(x.Changes() + name + " " + typ)
	}
	d.add(") ")
	ret := f.Ret
	if ret == nil {
		return false
	}
	if ret != sema.Void {
		typ := p.typ(ret)
		if typ == "" {
			return false
		}
		d.add(typ + " ")
		if r, ok := ret.(*sema.Result); ok {
			ret = r.Elem
		}
	}
	if o, ok := ret.(*sema.Option); ok && o.Elem == sema.Void {
		ret = sema.Void
	}
	if ret == sema.Void {
		d.add("{ ")
		d.stop("")
		d.add(" }")
		return true
	}
	values := []sema.Type{ret}
	if t, ok := ret.(*sema.Tuple); ok {
		values = t.Elems
	}
	d.add("{ return ")
	for i, t := range values {
		value := p.zero(t, 0)
		if value == "" {
			return false
		}
		if i > 0 {
			d.add(", ")
		}
		d.stop(value)
	}
	d.add(" }")
	return true
}

// called returns a name for a parameter of type t.
func called(t sema.Type) string {
	name := sema.NameOf(t)
	switch t := sema.Strip(t).(type) {
	case *sema.Basic:
		switch t {
		case sema.String:
			return "s"
		case sema.Bool:
			return "ok"
		case sema.Voidptr:
			return "ptr"
		}
		return "n"
	case *sema.Named:
		switch name {
		case "Context":
			return "ctx"
		case "IError":
			return "err"
		}
		return snake(name)
	case *sema.Array, *sema.Fixed:
		return "list"
	case *sema.Map:
		return "items"
	}
	return "arg"
}

// snake writes the name of a type as V wants those of variables: http_request for HTTPRequest.
func snake(name string) string {
	upper := func(i int) bool { return i >= 0 && i < len(name) && name[i] >= 'A' && name[i] <= 'Z' }
	var b strings.Builder
	for i := range len(name) {
		if upper(i) && i > 0 && name[i-1] != '_' && (!upper(i-1) || i+1 < len(name) && !upper(i+1)) {
			b.WriteByte('_')
		}
		if upper(i) {
			b.WriteByte(name[i] | 0x20)
		} else {
			b.WriteByte(name[i])
		}
	}
	if len(name) == 1 {
		return b.String()
	}
	return strings.TrimLeft(b.String(), "_")
}
