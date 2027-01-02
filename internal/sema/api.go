package sema

import (
	"path/filepath"
	"slices"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file holds what editor features ask about a checked program.

// SameModule reports whether code in p sees the private names of q. A test can lie
// next to a module without being part of it.
func (p *Package) SameModule(q *Package) bool {
	return p.Dir == q.Dir && (p.Name == q.Name || p.every || q.every)
}

// shares reports whether the code of u, which is of pkg, and o are of one module. A package for every platform
// also has the files of the folder that are of another one.
func (u *Unit) shares(pkg *Package, o *Object) bool {
	return pkg.SameModule(o.Pkg) && (o.Unit == nil || pkg.Name == o.Pkg.Name || u.Module == o.Unit.Module)
}

// Sees reports whether the code of a file can use o, a member of the values of type t.
func (u *Unit) Sees(w *World, pkg *Package, t Type, o *Object) bool {
	if o.Pub || o.Lang != "" || o.Pkg == nil || u.shares(pkg, o) {
		return true
	}
	if o.Kind != FieldObj {
		return !o.Unsure && project.IsTest(filepath.Base(u.Path)) || // tests see everything but private fields
			o.Kind == MethodObj && w.promotes(pkg, t)
	}
	if o.Owner != nil && (o.Owner.Kind != StructObj || o.Owner.Lang != "") {
		return true
	}
	n, ok := deref(t).(*Named) // a type of this module opens what it is made of
	if !ok {
		return false
	}
	d := w.decl(pkg, n)
	return d == nil || pkg.SameModule(d.Pkg)
}

// Sets reports whether the code of a file can give o, a member of the struct t, in a literal. V does
// not take there the private fields that it lets read through an alias, nor those of the structs
// of C that builtin declares.
func (u *Unit) Sets(w *World, pkg *Package, t Type, o *Object) bool {
	if o.Kind == FieldObj && !o.Pub && o.Pkg != nil && !u.shares(pkg, o) &&
		(o.Owner == nil || o.Owner.Kind == StructObj && (o.Owner.Lang == "" || o.Pkg == w.Builtin)) {
		return false
	}
	return u.Sees(w, pkg, t, o)
}

// Core returns the type that t is made of: Foo for &Foo, ?Foo, []Foo and map[string]Foo.
func Core(t Type) Type {
	for range 20 {
		switch x := t.(type) {
		case *Pointer:
			t = x.Elem
		case *Option:
			t = x.Elem
		case *Result:
			t = x.Elem
		case *Array:
			t = x.Elem
		case *Fixed:
			t = x.Elem
		case *Map:
			t = x.Val
		case *Chan:
			t = x.Elem
		case *Thread:
			t = x.Elem
		default:
			return t
		}
	}
	return nil
}

// DeclOf returns the declaration of the type that t is made of.
func (w *World) DeclOf(pkg *Package, t Type) *Object {
	switch x := Core(t).(type) {
	case *Named:
		return w.decl(pkg, x)
	case *Basic:
		if o := w.Builtin.names[x.Name]; o != nil && o.Kind.IsType() { // string
			return o
		}
	}
	return nil
}

// Named returns the type that x names in a file, nil if it is not known.
func (w *World) Named(pkg *Package, unit *Unit, x syntax.Expr) Type {
	return (&env{w: w, pkg: pkg, unit: unit}).typ(x)
}

// Fields lists the fields that a literal of type t can set, with embedded structs as one
// field each.
func (w *World) Fields(pkg *Package, t Type) []Member {
	var n *Named
	text := w.Builtin.names["string"]
	if inner, ok := unwrap(t); ok { // ?Foo{ a: 1 }
		t = inner
	}
	switch t := deref(w.Under(pkg, t)).(type) {
	case *Named:
		n = t
	case *Array:
		return []Member{{Name: "len", Type: Int}, {Name: "cap", Type: Int}, {Name: "init", Type: t.Elem}}
	case *Fixed:
		return []Member{{Name: "init", Type: t.Elem}}
	case *Chan:
		return []Member{{Name: "cap", Type: Int}}
	case *Basic:
		if t != String || text == nil {
			return nil
		}
		n = named(text, nil)
	default:
		return nil
	}
	o := w.decl(pkg, n)
	if o == nil || o.Kind != StructObj {
		return nil
	}
	var out []Member
	in := w.info(o)
	args := typeArgs(o.TypeParams(), shownArgs(o.TypeParams(), n.Args))
	for _, f := range in.fields {
		out = append(out, Member{Obj: f, Name: f.Name, Type: subst(f.Type, args)})
	}
	for _, em := range in.embeds {
		em = subst(em, args)
		if en, ok := deref(em).(*Named); ok && en.Name != inlineStruct && !(en.Pkg == n.Pkg && en.Name == n.Name) {
			out = append(out, Member{Obj: w.decl(pkg, en), Name: en.Name, Type: em})
		}
	}
	return out
}

// Shown returns the type of a variable where it is declared, as V tells it: what
// `for mut x in list` declares is a reference to the element.
func (w *World) Shown(pkg *Package, u *Use) Type {
	t := settle(u.Type)
	if u.Obj.ref {
		switch w.Under(pkg, t).(type) {
		case nil, *Pointer, *Option:
		default:
			return &Pointer{t}
		}
	}
	return t
}

// OptionsOf returns the struct that a call to f takes as `name: value` arguments when they
// follow pos others, nil if there is none: the next parameter, or the last one.
func (w *World) OptionsOf(pkg *Package, f *Fn, pos int) Type {
	if f == nil {
		return nil
	}
	if n := w.options(pkg, f.Shown(), pos); n != nil {
		return n
	}
	return nil
}

func (w *World) options(pkg *Package, f *Fn, pos int) *Named {
	for _, i := range []int{pos, len(f.Params) - 1} {
		if i < 0 || i >= len(f.Params) {
			continue
		}
		t := w.Under(pkg, f.Params[i].Type)
		if inner, ok := unwrap(t); ok {
			t = inner
		}
		if n, ok := w.Under(pkg, deref(t)).(*Named); ok {
			if o := w.decl(pkg, n); o != nil && o.Kind == StructObj {
				return n
			}
		}
	}
	return nil
}

// Reach lists p and every module that it has because of what it imports: what each one
// declares of C can be used without an import.
func (w *World) Reach(p *Package) []*Package { return w.reach(p).pkgs }

// ForAll returns p, and what it is layered on, with what its files declare for every platform
// and flag.
func (w *World) ForAll(p *Package) []*Package { return w.hidden(p) }

// OtherMembers lists what a value of type t, or the type itself, only has for other platforms or
// flags. there returns the declaration of what one declares that is for the code, nil if none is.
func (w *World) OtherMembers(pkg *Package, unit *Unit, t Type, static bool, there func(*Object) *Object) (out []Member) {
	e := &env{w: w, pkg: pkg, unit: unit}
	have := w.Members
	if static {
		have = w.Statics
	}
	seen := map[string]bool{}
	for _, m := range have(pkg, unit, t) {
		seen[m.Name] = m.Obj == nil || there(m.Obj) != nil
	}
	add := func(m Member) {
		if !seen[m.Name] && (m.Obj == nil || there(m.Obj) != nil && unit.Sees(w, pkg, t, m.Obj)) {
			seen[m.Name] = true
			out = append(out, m)
		}
	}
	e.anywhere(t, func(h *Package, recv string) bool {
		if static {
			h.Statics(recv, func(o *Object) {
				if o = there(o); o != nil {
					t := w.typeOf(o, nil)
					add(Member{Obj: o, Name: o.Name, Method: o.Kind == FnObj, Type: t})
				}
			})
			return false
		}
		here := e.at(h.Key)
		h.methodsOf(recv, func(o *Object) {
			if here != nil {
				if own := here.method(recv, o.Name); own != nil && there(own) != nil {
					return // V does not have it for this type
				}
			}
			if o = there(o); o != nil {
				add(e.methodMember(o, nil))
			}
		})
		var own *Object // what t is here, whose members are known
		if here != nil {
			own = here.Lookup(recv)
		}
		for _, o := range append([]*Object{h.Lookup(recv)}, h.again...) {
			if o == nil || o.Name != recv || o.Kind != StructObj && o.Kind != AliasObj || there(o) != o || own != nil && own.Unit.Path == o.Unit.Path && own.Span == o.Span {
				continue
			}
			for _, f := range w.info(o).fields {
				add(Member{Obj: f, Name: f.Name, Type: f.Type})
			}
			for _, of := range w.info(o).variants {
				for _, m := range w.Members(pkg, unit, of) {
					add(m)
				}
			}
		}
		return false
	})
	return out
}

// Twice lists what the file declares that another one of its package declares too: in the file,
// that is what the name stands for.
func (w *World) Twice(p *Package, u *Unit) (out []*Object) {
	e := &env{w: w, pkg: p, unit: u}
	for ; p != nil; p = p.Base {
		for _, o := range p.again {
			if o.Unit == u && e.lookup(o.Name) == o {
				out = append(out, o)
			}
		}
	}
	return out
}

// CNames calls f for every C declaration of the package.
func (p *Package) CNames(f func(*Object)) {
	for ; p != nil; p = p.Base {
		for _, o := range p.c {
			f(o)
		}
		for _, o := range p.ctypes {
			f(o)
		}
	}
}

// InFunction reports whether off lies inside the body of a function.
func (in *Info) InFunction(off int) bool {
	for _, n := range in.Unit.File.PathTo(off) {
		if b, ok := n.(*syntax.Block); ok && b.P < int32(off) && (b.RBrace < 0 || int32(off) <= b.RBrace) {
			return true
		}
	}
	return false
}

// Strip removes every pointer, and the ? or ! around a type.
func Strip(t Type) Type {
	t = deref(t)
	if inner, ok := unwrap(t); ok {
		return deref(inner)
	}
	return t
}

// Settled gives a literal the type it has without a context: int for 1.
func Settled(t Type) Type { return settle(t) }

// Clashes reports whether the local o, if it were called name, would redefine a
// variable or be redefined by one.
func (in *Info) Clashes(o *Object, name string) bool {
	// hides tells if one variable, declared in s, would hide the other.
	hides := func(s *Scope, inner, outer *Object) bool {
		for up := s; up != nil; up = up.Parent {
			if slices.ContainsFunc(up.Vars, outer.Same) {
				return up == s || outer.Span.P < inner.Span.P
			}
			if up.fn { // a closure does not see what is around it
				return false
			}
		}
		return false
	}
	var own, others []*Scope
	for _, s := range in.Scopes() {
		for _, x := range s.Vars {
			if x.captured || x.Magic {
				continue
			}
			if x.Same(o) {
				own = append(own, s)
			} else if x.Name == name {
				others = append(others, s)
			}
		}
	}
	for _, s := range own {
		for _, t := range others {
			for _, x := range t.Vars {
				if x.Name == name && !x.captured && !x.Magic && (hides(s, o, x) || hides(t, x, o)) {
					return true
				}
			}
		}
	}
	return false
}

// MemberOf returns the field or method that name stands for in a value of type t, or that an
// interface finds there, nil if there is none or it has no declaration.
func (w *World) MemberOf(pkg *Package, t *Object, name string) *Object {
	e := &env{w: w, pkg: pkg, unit: t.Unit}
	if m, f := e.member(named(t, nil), name); f == present {
		return m.Obj
	}
	if t.Kind == AliasObj { // that of a reference has methods that only an interface finds
		m, _ := e.gives(named(t, nil), name, true, map[*Object]bool{})
		return m.Obj
	}
	return nil
}

// Embed returns the line that embeds the struct o in what t is, or in one of the structs
// that this one embeds. It is where the field called like o is declared.
func (w *World) Embed(pkg *Package, t Type, o *Object) *Object {
	return w.embed(pkg, t, o, map[*Object]bool{})
}

func (w *World) embed(pkg *Package, t Type, o *Object, done map[*Object]bool) *Object {
	n, ok := deref(w.Under(pkg, Strip(t))).(*Named)
	if !ok {
		return nil
	}
	owner := w.decl(pkg, n)
	if owner == nil || done[owner] {
		return nil
	}
	done[owner] = true
	d, ok := owner.Node.(*syntax.StructDecl)
	if !ok {
		return nil
	}
	embeds := w.info(owner).embeds
	i := 0
	for _, f := range d.Fields {
		if f.Name != nil {
			continue
		}
		if n, ok := deref(embeds[i]).(*Named); ok && o.Same(w.decl(pkg, n)) {
			at := f.Type
			if x, ok := at.(*syntax.Index); ok {
				at = x.X
			}
			if x, ok := at.(*syntax.Selector); ok {
				at = x.Sel
			}
			return &Object{Kind: FieldObj, Name: o.Name, Pkg: owner.Pkg, Unit: owner.Unit, Span: syntax.Span{P: int32(at.Pos()), E: int32(at.End())}, Node: f, Owner: owner}
		}
		i++
	}
	for _, em := range embeds {
		if f := w.embed(pkg, em, o, done); f != nil {
			return f
		}
	}
	return nil
}

// VariantsOf returns the declared types among the variants of a sum type. A named variant
// only holds a value of another type.
func (w *World) VariantsOf(pkg *Package, sum *Object) []*Object {
	var out []*Object
	for _, t := range w.info(sum).variants {
		switch t := deref(t).(type) {
		case *Named, *Basic: // string is a struct of builtin
			if o := w.DeclOf(pkg, t); o != nil {
				out = append(out, o)
			}
		}
	}
	return out
}

// Variants returns the types of a sum type, or the one that an alias stands for.
func (w *World) Variants(o *Object) []Type { return w.info(o).variants }

// MembersOf lists the fields and methods written in the declaration of an
// interface, the values in that of an enum, or the variants in that of a sum type
// which gives them names.
func (w *World) MembersOf(o *Object) []*Object {
	in := w.info(o)
	return slices.Concat(in.methods, in.fields, in.names)
}

// Twins returns the other declarations of what o declares: those that files or
// compile-time branches for other platforms have in its place.
func (w *World) Twins(o *Object) []*Object { return w.redeclared(o, true) }

// Overloads returns the methods with the name of o for other values of its type, as those of
// List[int] and List[T]. In generic code only the program that uses it tells which one it is.
func (w *World) Overloads(o *Object) []*Object {
	if o.Kind != MethodObj {
		return nil
	}
	return w.redeclared(o, false)
}

// redeclared returns what else is declared as o is, for the same receiver or for others.
func (w *World) redeclared(o *Object, same bool) []*Object {
	if o.Pkg == nil || o.Unit == nil || o.Lang != "" {
		return nil
	}
	key := o.Pkg.Dir // a file that this platform leaves out has a package of its own too
	if name := filepath.Base(o.Unit.Path); project.IsTest(name) || filepath.Ext(name) != ".v" {
		key = o.Pkg.Key
	}
	all := w.Hidden(key)
	if all == nil {
		return nil
	}
	var out []*Object
	add := func(x *Object) {
		if x != nil && (x.Kind == o.Kind || x.Kind.IsType() && o.Kind.IsType()) && x.Lang == "" && x.Name == o.Name && !x.Same(o) && x.Unit.Module == o.Unit.Module &&
			(x.Unit.Path == o.Unit.Path || !x.Unit.Program && !o.Unit.Program) &&
			!(o.Kind == EnumValueObj && x.Owner.Same(o.Owner)) { // `none` and `@none` are two values
			out = append(out, x)
		}
	}
	if o.Owner != nil {
		owners := append(w.Twins(o.Owner), o.Owner)
		for _, name := range all.alike(o.Owner.Name) {
			owners = append(owners, all.names[name])
			for _, x := range all.again {
				if x.Name == name {
					owners = append(owners, x)
				}
			}
		}
		for _, owner := range owners {
			in := w.info(owner)
			for _, m := range slices.Concat(in.fields, in.methods, in.names) {
				add(m)
			}
		}
		return out
	}
	d, _ := o.Node.(*syntax.FnDecl)
	switch {
	case d != nil && (d.Receiver != nil || d.Static != nil), o.Of() != "":
		for _, recv := range append(all.alike(receiverOf(o)), receiverOf(o)) {
			first := []*Object{all.methods[methodKey{recv, o.Name}], all.statics[methodKey{recv, o.Name}]}
			for _, x := range slices.Concat(first, all.others) {
				if x != nil && x.Name == o.Name && receiverOf(x) == recv && (filled(x) == filled(o)) == same {
					add(x)
				}
			}
		}
	default:
		add(all.names[o.Name])
		add(all.fns[o.Name])
		for _, x := range all.further(o) {
			add(x)
		}
	}
	return out
}

// further lists the declarations of what o declares that p has besides the one that counts.
func (p *Package) further(o *Object) (out []*Object) {
	list, recv := p.again, ""
	if d, ok := o.Node.(*syntax.FnDecl); ok && (d.Receiver != nil || d.Static != nil) || o.Of() != "" {
		list, recv = p.others, receiverOf(o)
	}
	for _, x := range list {
		if x.Name == o.Name && x.Lang == o.Lang && x.Kind.IsType() == o.Kind.IsType() && (recv == "" || x.Kind == o.Kind && receiverOf(x) == recv) {
			out = append(out, x)
		}
	}
	return out
}

// filled returns what the receiver of a method has in its brackets, "" if it has none.
func filled(o *Object) string {
	d, ok := o.Node.(*syntax.FnDecl)
	if !ok {
		return ""
	}
	args := receiverArgs(d)
	if len(args) == 0 {
		return ""
	}
	return o.Unit.File.Src[args[0].Pos():args[len(args)-1].End()]
}

// SameParams returns the type parameters that go with o, seen from p: that of a type and those
// of its methods, also the ones for other platforms. V does not always find a method that has
// another name for it, as when it is an operator, the value of a variable or what an interface
// asks for.
func (w *World) SameParams(p *Package, o *Object) (out []*Object) {
	name, at := "", -1
	index := func(ids []*syntax.Ident) int {
		return slices.IndexFunc(ids, func(id *syntax.Ident) bool { return id != nil && id.Span == o.Span })
	}
	for _, d := range o.Unit.decls {
		if f, ok := d.stmt.(*syntax.FnDecl); ok {
			if i := index(declaredParams(f)); i >= 0 {
				name, at = receiverName(f.Receiver.Type, o.Unit.File.Src), i
			}
		} else if id, ids := heading(d.stmt); id != nil {
			if i := index(ids); i >= 0 {
				name, at = id.Name, i
			}
		}
	}
	if at < 0 {
		return nil
	}
	add := func(u *Unit, ids []*syntax.Ident) {
		if at < len(ids) && ids[at] != nil && ids[at].Name == o.Name {
			out = append(out, &Object{Kind: TypeParamObj, Name: o.Name, Unit: u, Span: ids[at].Span, Node: ids[at]})
		}
	}
	for _, all := range w.hidden(p) {
		found := false
		for _, t := range append([]*Object{all.names[name]}, all.again...) {
			if t != nil && t.Name == name && t.Kind.IsType() {
				_, ids := heading(t.Node)
				add(t.Unit, ids)
				found = true
			}
		}
		for _, m := range slices.Concat(all.byRecv[name], all.others) {
			if receiverOf(m) == name {
				add(m.Unit, declaredParams(m.Node.(*syntax.FnDecl)))
			}
		}
		if found {
			break // the folder of a test may have another type with that name
		}
	}
	return out
}

// alike returns the types that an alias stands for in some files where it is the one called
// name in others, those for another platform. The rest of the module uses the members that
// they all have.
func (p *Package) alike(name string) (out []string) {
	target := func(o *Object) string {
		if o == nil {
			return ""
		}
		if d, ok := o.Node.(*syntax.TypeDecl); ok && len(d.Variants) == 1 {
			if id, ok := d.Variants[0].(*syntax.Ident); ok && p.names[Plain(id.Name)] != nil {
				return Plain(id.Name)
			}
		}
		return ""
	}
	targets := map[string][]string{} // by alias
	for _, o := range p.again {
		if o.Kind == AliasObj {
			if targets[o.Name] == nil {
				targets[o.Name] = []string{target(p.names[o.Name])}
			}
			targets[o.Name] = append(targets[o.Name], target(o))
		}
	}
	for _, list := range targets {
		if slices.Contains(list, name) {
			for _, x := range list {
				if x != "" && x != name && !slices.Contains(out, x) {
					out = append(out, x)
				}
			}
		}
	}
	return out
}

// Types calls f for every type the package declares by itself.
func (p *Package) Types(f func(*Object)) {
	for _, o := range p.names {
		if o.Kind.IsType() {
			f(o)
		}
	}
}

// Receivers returns the types that have a method called name written in u.
func (p *Package) Receivers(u *Unit, name string) (types []*Object) {
	for _, d := range u.decls {
		if f, ok := d.stmt.(*syntax.FnDecl); ok && f.Receiver != nil && f.Name != nil && Plain(f.Name.Name) == name {
			if o := p.Lookup(receiverName(f.Receiver.Type, u.File.Src)); o != nil && o.Kind.IsType() {
				types = append(types, o)
			}
		}
	}
	return types
}

// OwnerOf returns the type that a field, an enum value, a method or a constant belongs to.
func (w *World) OwnerOf(o *Object) Type {
	if o.Owner != nil {
		return named(o.Owner, nil)
	}
	of := receiverOf(o)
	if owner := o.Pkg.typeOfReceiver(of); owner != nil && owner.Kind.IsType() {
		return named(owner, nil)
	}
	if b := basicType(of); b != nil {
		return b
	}
	return nil
}

// receiverOf names the type that a method, a static function or a constant is declared on.
func receiverOf(o *Object) string {
	if d, ok := o.Node.(*syntax.FnDecl); ok {
		switch {
		case d.Receiver != nil:
			return receiverName(d.Receiver.Type, o.Unit.File.Src)
		case d.Static != nil:
			return d.Static.Name
		}
	}
	return o.Of()
}
