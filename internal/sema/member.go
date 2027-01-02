package sema

import (
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Member is a field or method of a type.
type Member struct {
	Obj    *Object // nil when the compiler provides it
	Name   string
	Type   Type // of the field, or the *Fn of the method; nil if unknown
	Method bool
	sum    *Object // the sum type whose variants all have this field
	// Mut tells that a method needs a mutable receiver.
	Mut    bool
	Quoted bool   // V only finds the field with an @ before its name
	part   bool   // only one variant of the sum type has this field
	args   []Type // those of the type that declares the method
}

type found uint8

const (
	unsure  found = iota // the type is not fully known
	present              //
	absent               // certain: there is no such member
)

func method(name string, ret Type, params ...Param) Member {
	return Member{Name: name, Method: true, Type: &Fn{Params: params, Ret: ret}}
}

// member finds a field or method of a value of type t.
func (e *env) member(t Type, name string) (Member, found) { return e.memberDepth(t, name, true, 0) }

// find is member for the expression x.name. A type may have a field and a method
// of the same name: x.name() is the method and x.name the field.
func (e *env) find(t Type, name string, call bool) (Member, found) {
	return e.memberDepth(t, name, call, 0)
}

// written is find for a name as the code has it, which may begin with an @.
func (e *env) written(t Type, name string, call bool) (Member, found) {
	plain := Plain(name)
	defer func(old bool) { e.quoted = old }(e.quoted)
	e.quoted = plain != name
	return e.find(t, plain, call)
}

func (e *env) memberDepth(t Type, name string, call bool, depth int) (Member, found) {
	if depth > 200 {
		return Member{}, unsure
	}
	_, ptr := t.(*Pointer)
	t = deref(t)
	switch t := t.(type) {
	case *Named:
		m, f := e.namedMember(t, name, call, depth)
		if ptr && m.Obj != nil && m.Obj.Pkg == e.w.Builtin && strings.HasPrefix(name, "hex") {
			return Member{}, unsure
		}
		if t.Mod == "C" && (f != present || ptr && m.Method && m.Obj != nil && !m.Obj.byPointer()) {
			// Another module can declare the same struct, with more methods or the same one for pointers.
			if o := e.direct(func(p *Package) *Object {
				if p == nil {
					return nil
				}
				if o := p.method(t.receiver(), name); o != nil && (f != present || o.byPointer()) {
					return o
				}
				return nil
			}); o != nil {
				return e.methodMember(o, t.Args), present
			}
			if f == unsure && e.lacks(t, name) {
				f = absent
			}
		}
		if f == absent && t.Pkg == e.w.Builtin.Key {
			switch t.Name + "." + name { // what only the compiler knows
			case "FunctionData.is_pub", "FieldData.is_opt":
				return Member{Name: name, Type: Bool}, present
			case "FunctionData.params":
				return e.namedMember(t, "args", call, depth)
			}
		}
		return m, f
	case *Basic:
		if t == String && !call {
			if f, ok := e.builtinField("string", name); ok {
				return f, present
			}
		}
		m, f := e.basicMember(t, name)
		if ptr && t.ofWidth() && name != "str" && name != "free" {
			return Member{}, absent
		}
		if ptr && t != String && m.Obj != nil && strings.HasPrefix(name, "hex") {
			return Member{}, unsure // V does not find it through a pointer
		}
		return m, f
	case *Array, *Fixed:
		return e.arrayMember(t, name)
	case *Map:
		return e.mapMember(t, name)
	case *Chan:
		switch name {
		case "len", "cap":
			return Member{Name: name, Type: Int}, present
		case "closed":
			return Member{Name: name, Type: Bool}, present
		}
		if o := e.w.Builtin.method("chan", name); o != nil {
			f := *e.w.Signature(o)
			f.Params = append([]Param(nil), f.Params...)
			if name != "close" {
				for i := range f.Params {
					f.Params[i].Type = nil
				}
			}
			return Member{Obj: o, Name: name, Method: true, Type: &f}, present
		}
		return universal(name)
	case *Thread:
		if name == "wait" {
			return method("wait", t.Elem), present
		}
		return universal(name)
	case *Fn:
		return universal(name)
	}
	return Member{}, unsure
}

// universal are the methods every type has.
func universal(name string) (Member, found) {
	switch name {
	case "str", "type_name":
		return method(name, String), present
	case "type_idx":
		return method(name, Int), present
	case "free":
		return method(name, Void), present
	}
	return Member{}, absent
}

func (e *env) namedMember(n *Named, name string, call bool, depth int) (Member, found) {
	o := e.w.decl(e.pkg, n)
	if o == nil {
		return Member{}, unsure
	}
	if len(e.inside) == 0 {
		e.steps = 5000
	}
	if e.steps--; e.steps < 0 {
		return Member{}, unsure
	}
	if slices.Contains(e.inside, o) {
		return Member{}, absent
	}
	e.inside = append(e.inside, o)
	defer func() { e.inside = e.inside[:len(e.inside)-1] }()
	own, hasOwn := e.ownMethod(n, name)
	if !hasOwn && o.Pkg.every { // a type for another platform
		if m := o.Pkg.method(n.Name, name); m != nil {
			own, hasOwn = e.methodMember(m, n.Args), true
		}
	}
	forgets := o.Kind == InterfaceObj && len(n.Args) > 0 // V does not know which methods of a generic interface are `mut`
	own.Mut = own.Mut && !forgets
	if hasOwn && call {
		return own, present
	}
	in := e.w.info(o)
	args := typeArgs(o.TypeParams(), n.Args)
	result := absent
	switch {
	case !hasOwn || o.Kind == StructObj || o.Kind == InterfaceObj:
	case o.Kind == SumObj || o.Kind == AliasObj:
		if m, f := e.fieldBelow(o, args, name, depth); f == present || f == unsure && !e.isC(n) {
			return m, f
		}
		return own, present
	default:
		return own, present
	}
	switch o.Kind {
	case StructObj, InterfaceObj:
		for _, f := range in.fields {
			if f.Name == name {
				if call && !callable(f.Type) { // x.str() next to a field `str`
					if m, ok := universal(name); ok == present {
						return m, present
					}
					for _, em := range in.embeds {
						if m, f := e.memberDepth(subst(em, args), name, true, depth+1); f == unsure || f == present && m.Method {
							return m, f
						}
					}
				}
				return Member{Obj: f, Name: name, Type: subst(f.Type, args)}, present
			}
		}
		if hasOwn { // a promoted field comes first in x.name
			for _, em := range in.embeds {
				if m, f := e.memberDepth(subst(em, args), name, false, depth+1); f == present && !m.Method {
					return m, f
				}
			}
			return own, present
		}
		for _, m := range in.methods {
			if m.Name == name {
				return Member{Obj: m, Name: name, Method: true, Type: subst(e.w.Signature(m), args), Mut: m.Mut && !forgets}, present
			}
		}
		for _, em := range in.embeds {
			em = subst(em, args)
			en, ok := deref(em).(*Named)
			if !ok {
				result = unsure
				continue
			}
			if en.Name == name && o.Kind == StructObj {
				return Member{Obj: e.w.decl(e.pkg, en), Name: name, Type: em}, present
			}
		}
		var promoted Member
		for _, em := range in.embeds {
			m, f := e.memberDepth(subst(em, args), name, call, depth+1)
			m.Mut = m.Mut && o.Kind != InterfaceObj // V forgets it in an interface inside of another
			if f == present && !(m.Obj == nil && name != "str") {
				if promoted.Name != "" && promoted.Obj != m.Obj {
					if o.Kind == InterfaceObj && m.Method && promoted.Method && identical(m.Type, promoted.Type) {
						continue // both ask for the same
					}
					if m = e.nearer(promoted, m); m.Name == "" { // V calls it ambiguous
						return Member{}, unsure
					}
				}
				promoted, result = m, present
			}
			if f == unsure && result != present {
				result = unsure
			}
		}
		if result == present {
			return promoted, present
		}
		if o.Lang != "" || o.inForeign() {
			result = unsure // C structs, and what is in them, are declared as far as needed
		}
	case SumObj:
		if m, f := universal(name); f == present && call {
			return m, f
		}
		if m, f := e.fieldBelow(o, args, name, depth); f != absent {
			if call && m.part && !callable(m.Type) { // the variant may have a method with that name too
				return Member{}, unsure
			}
			return m, f
		}
	case AliasObj:
		if len(in.variants) != 1 {
			return Member{}, unsure
		}
		of := deref(subst(in.variants[0], args))
		m, f := e.memberDepth(of, name, call, depth+1)
		switch of.(type) { // V does without some of what it provides for the type itself
		case *Fixed:
			if m.Obj != nil && m.Obj == e.w.Builtin.method("array", name) && slices.Contains(ownFixedMethods, name) {
				return Member{}, absent
			}
		case *Array:
			if m.Method && m.Obj == nil && (name == "equals" || name == "wait") {
				return Member{}, unsure
			}
		}
		if _, ptr := in.variants[0].(*Pointer); ptr && m.Method && m.Obj != nil && name != "str" && name != "free" {
			if n, ok := e.w.Under(e.pkg, of).(*Named); !ok || n.Mod != "C" {
				return Member{}, unsure
			}
		}
		if fn, ok := m.Type.(*Fn); ok && name == "clone" && m.Obj != nil && m.Obj.Pkg == e.w.Builtin {
			if _, isMap := fn.Ret.(*Map); isMap { // the clone of an array is not of the alias
				m.Type = &Fn{Ret: n}
			}
		}
		return m, f
	case EnumObj:
		self := Type(n)
		if o.HasAttr("flag") {
			switch name {
			case "has", "all":
				return method(name, Bool, Param{Type: self}), present
			case "is_empty":
				return method(name, Bool), present
			case "set", "clear", "toggle":
				m := method(name, Void, Param{Type: self})
				m.Mut = true
				return m, present
			case "set_all", "clear_all":
				m := method(name, Void)
				m.Mut = true
				return m, present
			}
		}
	}
	if m, f := universal(name); f == present {
		return m, f
	}
	if d, ok := o.Node.(*syntax.StructDecl); ok && name == "clone" && slices.ContainsFunc(d.Implements, func(x syntax.Expr) bool {
		id, ok := x.(*syntax.Ident)
		return ok && id.Name == "IClone"
	}) {
		return method(name, n), present
	}
	return Member{}, result
}

// lacks reports whether no module of the program says that n, a struct of C that some declare, has
// the member: each one declares what it needs, and V keeps the longest declaration.
func (e *env) lacks(n *Named, name string) bool {
	r := e.w.reach(e.pkg)
	if !r.whole {
		return false
	}
	declared := false
	for _, p := range append(slices.Clip(r.pkgs), e.w.Builtin) {
		if p.method(n.receiver(), name) != nil {
			return false
		}
		for ; p != nil; p = p.Base {
			for _, o := range append([]*Object{p.ctypes[n.Name]}, p.again...) {
				if o == nil || o.Name != n.Name || o.Lang != "C" || !o.Kind.IsType() {
					continue
				}
				declared = true
				d, ok := o.Node.(*syntax.StructDecl)
				if !ok || o.Unsure || len(d.Fields) == 0 || slices.ContainsFunc(d.Fields, func(f *syntax.Field) bool {
					return f.Name == nil || Plain(f.Name.Name) == name
				}) {
					return false
				}
			}
		}
	}
	return declared
}

// isC reports whether n is another name for a struct of C, whose declaration may leave out
// fields that nobody uses.
func (e *env) isC(n *Named) bool {
	u, ok := deref(e.w.Under(e.pkg, n)).(*Named)
	if !ok {
		return false
	}
	o := e.w.decl(e.pkg, u)
	return o != nil && o.Lang != ""
}

// ofGeneric reports whether t is a generic struct or embeds one. V does not compare what those
// bring with what the others do.
func (e *env) ofGeneric(t Type, depth int) bool {
	n, ok := deref(t).(*Named)
	if !ok || depth > maxLevels {
		return false
	}
	if len(n.Args) > 0 {
		return true
	}
	o := e.w.decl(e.pkg, n)
	return o != nil && slices.ContainsFunc(e.w.info(o).embeds, func(t Type) bool { return e.ofGeneric(t, depth+1) })
}

// ambiguous returns two of the structs that t embeds if each one brings a field or a method called
// name, and t has none of its own, which is why it cannot be told which one is meant.
func (e *env) ambiguous(t Type, name string, call bool) (a, b Type) {
	n, ok := deref(t).(*Named)
	if !ok {
		return nil, nil
	}
	o := e.w.decl(e.pkg, n)
	alias := o != nil && o.Kind == AliasObj
	if alias {
		if n, ok = e.w.Under(e.pkg, n).(*Named); ok {
			o = e.w.decl(e.pkg, n)
		}
	}
	if o == nil || o.Kind != StructObj || o.Lang != "" || o.inline() || o.Unsure || len(o.TypeParams()) > 0 {
		return nil, nil
	}
	if _, own := e.ownMethod(n, name); own {
		return nil, nil
	}
	in := e.w.info(o)
	if slices.ContainsFunc(in.fields, func(f *Object) bool { return f.Name == name }) {
		return nil, nil
	}
	args := typeArgs(o.TypeParams(), n.Args)
	var first Member
	for _, em := range in.embeds {
		em = subst(em, args)
		m, f := e.memberDepth(em, name, call, 1)
		if f == unsure {
			return nil, nil
		}
		if f != present || e.ofGeneric(em, 0) || m.Obj == nil || m.Obj == first.Obj || alias && !m.Method {
			continue
		}
		if a != nil && m.Method == first.Method && e.nearer(first, m).Name == "" {
			return a, em
		}
		a, first = em, m
	}
	return nil, nil
}

// nearer returns which of two fields with the same name is the one that is written, if it can
// be known: that which is declared in the same way, `type` or `@type`, and then that of C,
// where a word of V needs no @.
func (e *env) nearer(a, b Member) Member {
	x, y := declared(a.Obj), declared(b.Obj)
	if x == "" || y == "" {
		return Member{}
	}
	if at := x[0] == '@'; at != (y[0] == '@') {
		if at == e.quoted {
			return a
		}
		return b
	}
	if c := foreignField(a.Obj); e.quoted && x[0] != '@' && c != foreignField(b.Obj) {
		if c {
			return a
		}
		return b
	}
	return Member{}
}

// declared returns the name of a field as its declaration has it, "" if o is something else.
func declared(o *Object) string {
	if o == nil {
		return ""
	}
	f, ok := o.Node.(*syntax.Field)
	if !ok || f.Name == nil {
		return ""
	}
	return f.Name.Name
}

func foreignField(o *Object) bool { return o.Owner != nil && o.Owner.Lang == "C" }

// fieldBelow finds a field of what the alias o stands for, or one that all the
// variants of the sum type o share. V looks for these in structs and in other sum types.
func (e *env) fieldBelow(o *Object, args map[string]Type, name string, depth int) (Member, found) {
	var field Member
	part, shared := false, false // whether one of a sum type inside of this one has it, or all
	has, variants := 0, e.w.info(o).variants
	for _, v := range variants {
		v = subst(v, args)
		m, f := e.memberDepth(v, name, false, depth+1)
		if f == unsure || f == present && !m.Method && o.Kind == SumObj && !e.sharesFields(v) {
			return Member{}, unsure
		}
		if f == present && !m.Method {
			if has++; has == 1 {
				field = m
			} else if !identical(field.Type, m.Type) {
				return Member{}, unsure
			}
			part = part || m.part
			shared = shared || !m.part && e.isSum(v)
		}
	}
	switch {
	case has == 0:
		return Member{}, absent
	case has == len(variants) && (has == 1 || !part):
		if has > 1 {
			field.sum = o
		}
		return field, present
	case has == 1 && !shared: // V also gives the field that only one variant has
		field.part = true
		return field, present
	}
	return Member{}, unsure
}

func (e *env) isSum(t Type) bool {
	o := e.below(t)
	return o != nil && o.Kind == SumObj
}

// sharesFields reports whether the fields of the variant v of a sum type can be those of the sum type.
func (e *env) sharesFields(v Type) bool {
	o := e.below(v)
	return o != nil && (o.Kind == StructObj || o.Kind == SumObj)
}

// below returns the declaration of t, or of what it is an alias of. It is nil if it has none.
func (e *env) below(t Type) *Object {
	if n, ok := e.w.Under(e.pkg, t).(*Named); ok {
		return e.w.decl(e.pkg, n)
	}
	return nil
}

func callable(t Type) bool {
	switch t.(type) {
	case nil, *Fn, *Named, *TypeParam, *Option, *Pointer:
		return true
	}
	return false
}

// within looks in p for what a type has, and in its files for other platforms where the type
// or the code is for one of them.
func (e *env) within(p *Package, typ string, in func(*Package) *Object) *Object {
	o := in(p)
	if o != nil || !e.dormant && p.Lookup(typ) != nil {
		return o
	}
	for _, h := range e.w.hidden(p) {
		if o := in(h); o != nil {
			return o
		}
	}
	return nil
}

// ownMethod finds a method declared on n itself.
func (e *env) ownMethod(n *Named, name string) (Member, bool) {
	p := e.at(n.Pkg)
	if p == nil || n.local != nil {
		return Member{}, false
	}
	o := e.within(p, n.Name, func(p *Package) *Object { return p.method(n.receiver(), name) })
	if o == nil {
		return Member{}, false
	}
	if o.twin && len(n.Args) > 0 {
		o = e.closest(o, n)
	}
	return e.methodMember(o, n.Args), true
}

// byPointer reports whether o is a method for pointers.
func (o *Object) byPointer() bool {
	d, ok := o.Node.(*syntax.FnDecl)
	if !ok || d.Receiver == nil {
		return false
	}
	_, ok = d.Receiver.Type.(*syntax.PrefixType)
	return ok
}

// closest returns the method called like o whose receiver is the most like n: List[int] has
// the one of List[int] before the one of List[T].
func (e *env) closest(o *Object, n *Named) *Object {
	best, most := o, -1
	for _, m := range append([]*Object{o}, o.Pkg.others...) {
		if m.Name != o.Name || m.Kind != MethodObj || receiverOf(m) != receiverOf(o) {
			continue
		}
		d := m.Node.(*syntax.FnDecl)
		r, ok := deref(e.w.envOf(m).fnEnv(d).typ(d.Receiver.Type)).(*Named)
		if !ok || len(r.Args) != len(n.Args) {
			continue
		}
		like := 0
		for i, a := range r.Args {
			k := likeness(a, n.Args[i])
			if k < 0 {
				like = k
				break
			}
			like += k
		}
		if like > most {
			best, most = m, like
		}
	}
	return best
}

// likeness counts the parts of t that p has written, where p can have type parameters. It
// is negative if t is not a p.
func likeness(p, t Type) int {
	parts := func(ps, ts []Type) int {
		n := 1
		for i := range ps {
			k := likeness(ps[i], ts[i])
			if k < 0 {
				return k
			}
			n += k
		}
		return n
	}
	switch p := p.(type) {
	case *TypeParam:
		return 0
	case *Array:
		if t, ok := t.(*Array); ok {
			return parts([]Type{p.Elem}, []Type{t.Elem})
		}
	case *Pointer:
		if t, ok := t.(*Pointer); ok {
			return parts([]Type{p.Elem}, []Type{t.Elem})
		}
	case *Option:
		if t, ok := t.(*Option); ok {
			return parts([]Type{p.Elem}, []Type{t.Elem})
		}
	case *Fixed:
		if t, ok := t.(*Fixed); ok && (t.Len == p.Len || t.Len < 0 || p.Len < 0) {
			return parts([]Type{p.Elem}, []Type{t.Elem})
		}
	case *Chan:
		if t, ok := t.(*Chan); ok {
			return parts([]Type{p.Elem}, []Type{t.Elem})
		}
	case *Fn, *Thread, *Result, *Tuple: // not looked into
		return 0
	case *Map:
		if t, ok := t.(*Map); ok {
			return parts([]Type{p.Key, p.Val}, []Type{t.Key, t.Val})
		}
	case *Named:
		if t, ok := t.(*Named); ok && t.Name == p.Name && t.Pkg == p.Pkg && len(t.Args) == len(p.Args) {
			return parts(p.Args, t.Args)
		}
	default:
		if p != nil && t != nil && identical(p, t) {
			return 1
		}
	}
	return -1
}

func (e *env) methodMember(o *Object, args []Type) Member {
	var t Type
	if f := e.w.Signature(o); f != nil {
		d := o.Node.(*syntax.FnDecl)
		m := typeArgs(receiverParams(d), args)
		if inner := innerParams(d); len(inner) > 0 {
			for _, id := range inner {
				m[id.Name] = nil
			}
			of := e.w.envOf(o).fnEnv(d)
			for i, x := range receiverArgs(d) {
				if i < len(args) {
					unify(of.typ(x), args[i], m)
				}
			}
		}
		t = subst(f, m)
	}
	return Member{Obj: o, Name: o.Name, Method: true, Type: t, Mut: o.Mut, args: args}
}

func (e *env) basicMember(b *Basic, name string) (Member, found) {
	recv := []string{b.Name}
	// byteptr is &u8 and charptr is &char, but builtin has some methods for the two names.
	// These are the ones that V calls for byteptr and charptr, whatever the type is.
	raw := name == "vbytes" || name == "vstring" || name == "vstring_with_len" || name == "str" && (b == Byteptr || b == Charptr)
	switch b {
	case U8, Byteptr:
		if recv = []string{"u8", "byteptr"}; raw {
			slices.Reverse(recv)
		}
	case Char, Charptr:
		if recv = []string{"char", "charptr"}; raw {
			slices.Reverse(recv)
		}
	case IntLit:
		recv = []string{"int_literal", "int", "u8", "i64", "u64", "f64"}
	case FloatLit:
		recv = []string{"float_literal", "f64"}
	case Nil:
		b, recv = Voidptr, []string{Voidptr.Name}
	case None, Void:
		return Member{}, unsure
	}
	for _, r := range recv {
		if o := e.pkg.method(r, name); o != nil {
			return e.methodMember(o, nil), present
		}
		if o := e.w.Builtin.method(r, name); o != nil {
			return e.methodMember(o, nil), present
		}
	}
	if b == String {
		if f, ok := e.builtinField("string", name); ok {
			return f, present
		}
	}
	if b == Voidptr && name == "free" {
		return Member{}, unsure
	}
	if b.ofWidth() {
		switch name {
		case "hex", "bin":
			return method(name, String), present
		case "str_base":
			return method(name, String, Param{Type: Int}), present
		case "type_name", "type_idx":
			return Member{}, absent
		}
	}
	return universal(name)
}

func (e *env) builtinField(typ, name string) (Member, bool) {
	if o := e.w.Builtin.names[typ]; o != nil && o.Kind == StructObj {
		for _, f := range e.w.info(o).fields {
			if f.Name == name {
				return Member{Obj: f, Name: name, Type: f.Type}, true
			}
		}
	}
	return Member{}, false
}

func isFixed(t Type) bool { _, ok := t.(*Fixed); return ok }

func elemOf(t Type) Type {
	switch t := t.(type) {
	case *Array:
		return t.Elem
	case *Fixed:
		return t.Elem
	}
	return nil
}

// fixedMethods are the methods of arrays that work with those of a fixed length. Of them,
// another name for such an array does not have ownFixedMethods.
var (
	fixedMethods = append([]string{"all", "any", "clone", "contains", "count", "filter", "first", "index", "last", "last_index", "map", "pointers", "sort", "sorted", "sorted_with_compare", "str", "wait"},
		ownFixedMethods...)
	ownFixedMethods = []string{"reverse", "reverse_in_place", "sort_with_compare"}
	flagMethods     = []string{"has", "all", "is_empty", "set", "set_all", "clear", "clear_all", "toggle"}
)

// onlyDynamic reports whether V refuses for an array of a fixed length what the others have.
func (e *env) onlyDynamic(name string) bool {
	_, field := e.builtinField("array", name)
	return field && name != "len"
}

// notOfFixed reports whether t is an array of a fixed length, or another name for one, for which there is
// nothing of what the others have with that name.
func (e *env) notOfFixed(t Type, name string) bool {
	f, fixed := deref(e.under(t)).(*Fixed)
	if !fixed {
		return false
	}
	if name == "free" || e.onlyDynamic(name) || f.Packed && slices.Contains(fixedMethods, name) && name != "str" {
		return true
	}
	_, alias := deref(t).(*Named)
	return e.w.Builtin.method("array", name) != nil && (!slices.Contains(fixedMethods, name) || alias && slices.Contains(ownFixedMethods, name))
}

func isList(t Type) bool {
	switch t.(type) {
	case *Array, *Fixed:
		return true
	}
	return false
}

func (e *env) arrayMember(t Type, name string) (Member, found) {
	elem, fixed := elemOf(t), isFixed(t)
	if fixed && name == "free" && e.pkg.method(Format(t, e.pkg), name) == nil {
		return Member{}, absent
	}
	recv := "[]" + Format(elem, e.pkg)
	for _, p := range []*Package{e.pkg, e.w.Builtin} {
		if o := p.method(recv, name); o != nil {
			return e.methodMember(o, nil), present
		}
	}
	if n, ok := elem.(*Named); ok { // declared next to the element type
		if p := e.at(n.Pkg); p != nil {
			if o := p.method("[]"+Format(n, p), name); o != nil {
				return e.methodMember(o, nil), present
			}
		}
	}
	if u := e.w.Under(e.pkg, elem); u != elem && u != nil {
		if o := e.w.Builtin.method("[]"+Format(u, e.pkg), name); o != nil {
			if fixed || u == String && name != "join" && name != "free" { // V does not look that far
				return Member{}, unsure
			}
			return e.methodMember(o, nil), present
		}
	}
	if fixed {
		if o := e.pkg.method(Format(t, e.pkg), name); o != nil {
			return e.methodMember(o, nil), present
		}
		if e.onlyDynamic(name) {
			return Member{}, absent
		}
	}
	if f, ok := e.builtinField("array", name); ok {
		return f, present
	}
	if f, ok := e.under(t).(*Fixed); ok && f.Packed && name != "str" {
		return Member{}, absent // V looks for them, and what it writes for C does not compile
	}
	if fixed && !slices.Contains(fixedMethods, name) && e.w.Builtin.method("array", name) != nil {
		return Member{}, absent // for some of them V only says it once it compiles the code for C, or never
	}
	switch name {
	case "to_fixed_size": // V only has it for literals, whose length it can see
		return method(name, nil), present
	case "equals":
		return method(name, Bool, Param{Name: "other", Type: t}), present
	case "wait": // []thread T
		if th, ok := e.w.Under(e.pkg, elem).(*Thread); ok {
			ret := th.Elem
			if inner, wrapped := unwrap(ret); wrapped {
				if _, isOpt := ret.(*Option); isOpt {
					return method(name, &Option{listOf(inner)}), present
				}
				return method(name, &Result{listOf(inner)}), present
			}
			return method(name, listOf(ret)), present
		}
	case "join":
		if elem == nil || elem == String {
			return Member{}, unsure
		}
	}
	o := e.w.Builtin.method("array", name)
	if o == nil {
		if elem == nil {
			return Member{}, unsure
		}
		// Generic methods may be declared on []T.
		if m := e.pkg.method("[]T", name); m != nil {
			return Member{}, unsure
		}
		return universal(name)
	}
	sig := e.w.Signature(o)
	f := &Fn{Variadic: sig.Variadic, Ret: sig.Ret}
	for _, p := range sig.Params {
		switch p.Type.(type) {
		case *Basic:
			if p.Type == Voidptr {
				p.Type = nil
				if name == "contains" || name == "index" || name == "last_index" {
					p.Type = elem
				}
			}
		default:
			p.Type = nil
		}
		f.Params = append(f.Params, p)
	}
	switch r := sig.Ret.(type) {
	case *Basic:
		if r == Voidptr {
			f.Ret = elem
		}
	case *Named:
		if r.Name == "array" {
			f.Ret = &Array{elem}
			if fixed && name == "reverse" {
				f.Ret = &Fixed{Elem: elem, Len: -1} // or the other, since V does not say which one
			}
		}
	}
	if name == "map" {
		f.Ret = &Array{nil}
	}
	if name == "get" {
		f.Ret = withOption(elem)
	}
	if name == "sort_with_compare" || name == "sorted_with_compare" {
		item, by := Param{Type: &Pointer{elem}}, Param{Type: Voidptr}
		if fixed || isAddress(e.under(elem)) {
			by.Type = nil // anything
		}
		f.Params = []Param{{Name: "callback", Type: &Fn{Params: []Param{item, item}, Ret: Int, by: &Fn{Params: []Param{by, by}}}}}
	}
	if name == "sort" || name == "sorted" { // the comparison is optional
		f.Params = nil
		f.Variadic = true
		f.Params = []Param{{Name: "callback"}}
	}
	f.shown = func() *Fn { return overElements(sig, f.Ret, elem) }
	return Member{Obj: o, Name: name, Method: true, Type: f, Mut: o.Mut}, present
}

// overElements writes the signature of a method of arrays, which is declared over untyped
// memory, for those with elements of type elem.
func overElements(sig *Fn, ret, elem Type) *Fn {
	out := &Fn{Params: slices.Clone(sig.Params), Ret: ret, Variadic: sig.Variadic}
	for i, p := range out.Params {
		switch t := p.Type.(type) {
		case *Basic:
			if t == Voidptr && (i+1 == len(out.Params) || out.Params[i+1].Name != "size") {
				out.Params[i].Type = elem
			}
		case *Fn:
			over := &Fn{Params: slices.Clone(t.Params), Ret: t.Ret}
			for j := range over.Params {
				over.Params[j].Type = elem
			}
			if t.Ret == Voidptr { // what `map` makes of each element
				over.Ret = &TypeParam{"U"}
				out.Ret = &Array{over.Ret}
			}
			out.Params[i].Type = over
		}
	}
	return out
}

func listOf(t Type) Type {
	if isVoid(t) {
		return Void
	}
	return &Array{t}
}

func (e *env) mapMember(t *Map, name string) (Member, found) {
	if f, ok := e.builtinField("map", name); ok {
		return f, present
	}
	if name == "len" {
		return Member{Name: name, Type: Int}, present
	}
	recv := Format(t, e.pkg)
	for _, p := range []*Package{e.pkg, e.w.Builtin} {
		if o := p.method(recv, name); o != nil {
			return e.methodMember(o, nil), present
		}
	}
	for _, part := range []Type{t.Val, t.Key} { // declared next to what it holds
		if n, ok := part.(*Named); ok {
			if p := e.at(n.Pkg); p != nil {
				if o := p.method(Format(t, p), name); o != nil {
					return e.methodMember(o, nil), present
				}
			}
		}
	}
	o := e.w.Builtin.method("map", name)
	if o == nil {
		if !known(t) {
			return Member{}, unsure
		}
		return universal(name)
	}
	sig := e.w.Signature(o)
	f := &Fn{Ret: sig.Ret}
	for _, p := range sig.Params {
		if p.Type == Voidptr {
			p.Type = nil
			switch p.Name {
			case "key":
				p.Type = t.Key
			case "value", "val":
				p.Type = t.Val
			}
		}
		f.Params = append(f.Params, p)
	}
	switch name {
	case "keys":
		f.Ret = &Array{t.Key}
	case "values":
		f.Ret = &Array{t.Val}
	case "clone", "move":
		f.Ret = t
	}
	return Member{Obj: o, Name: name, Method: true, Type: f, Mut: o.Mut}, present
}

// static finds what `Type.name` refers to, where call tells if that is called. A method
// without its receiver is a function that takes it.
func (e *env) static(t Type, name string, call bool) (Member, found) {
	m, f := e.staticOnly(t, name, call)
	if f == present {
		return m, f
	}
	switch t := t.(type) {
	case *Named:
		if o := e.w.decl(e.pkg, t); o != nil && o.Kind == InterfaceObj {
			m, _ = e.find(t, Plain(name), true)
		} else if m, _ = e.ownMethod(t, Plain(name)); m.Obj == nil && e.isAlias(t) {
			if m, of := e.static(e.w.Under(e.pkg, t), name, call); of == present && (m.Obj == nil || m.Obj.Kind != VariantObj) {
				return m, of
			}
		}
	case *Basic:
		m, _ = e.basicMember(t, Plain(name))
	}
	if m.Obj == nil || !m.Method {
		return Member{}, f
	}
	return Member{Obj: m.Obj, Name: m.Name, Method: true, Type: unbound(m, t)}, present
}

// ofValue reports whether m is a method, and not a static function.
func (m *Member) ofValue() bool {
	if !m.Method || m.Obj == nil {
		return false
	}
	d, ok := m.Obj.Node.(*syntax.FnDecl)
	return ok && d.Static == nil
}

func (e *env) isAlias(n *Named) bool {
	o := e.w.decl(e.pkg, n)
	return o != nil && o.Kind == AliasObj
}

// unbound is the type of the method m of t as Type.method gives it.
func unbound(m Member, t Type) Type {
	f, _ := m.Type.(*Fn)
	d, _ := m.Obj.Node.(*syntax.FnDecl)
	if f == nil || d == nil {
		return nil
	}
	if d.Receiver == nil { // it is of an interface
		return &Fn{Params: append([]Param{{Type: &Pointer{t}, Mut: m.Mut}}, f.Params...), Variadic: f.Variadic, Ret: f.Ret}
	}
	if p, ok := d.Receiver.Type.(*syntax.PrefixType); ok && p.Op == syntax.Amp {
		t = &Pointer{t}
	}
	return &Fn{Params: append([]Param{{Type: t, Mut: d.Receiver.Mut}}, f.Params...), Variadic: f.Variadic, Ret: f.Ret}
}

// staticOnly is static without the methods. The name is as it is written, since an enum can
// have both `type` and `@type`, and a value with the name of a function that all of them
// have, which is what x.name() calls.
func (e *env) staticOnly(t Type, written string, call bool) (Member, found) {
	name := Plain(written)
	n, ok := t.(*Named)
	if !ok {
		return Member{}, unsure
	}
	o := e.w.decl(e.pkg, n)
	if o == nil {
		return Member{}, unsure
	}
	if p := e.at(n.Pkg); p != nil && n.local == nil {
		s := e.within(p, n.Name, func(p *Package) *Object { return p.static(n.Name, name) })
		if s != nil && !call && o.Kind == EnumObj && s.Kind == FnObj && slices.ContainsFunc(e.w.info(o).fields, func(f *Object) bool { return f.Name == name }) {
			s = nil // only a call is for the function that has the name of a value
		}
		if s != nil {
			if s.Kind == ConstObj {
				return Member{Obj: s, Name: name, Type: e.w.typeOf(s, e.busy)}, present
			}
			var sig Type
			if f := e.w.Signature(s); f != nil {
				sig = f
				if len(n.Args) > 0 { // otherwise the call tells them
					sig = subst(f, typeArgs(o.TypeParams(), n.Args))
				}
			}
			return Member{Obj: s, Name: name, Method: true, Type: sig}, present
		}
	}
	switch o.Kind {
	case EnumObj:
		var value *Object
		for _, f := range e.w.info(o).fields {
			if f.Name == name && (value == nil || f.Node.(*syntax.EnumField).Name.Name == written) {
				value = f
			}
		}
		if value != nil && !call {
			return Member{Obj: value, Name: name, Type: n}, present
		}
		switch name {
		case "from":
			return method(name, &Result{n}, Param{Name: "input", Type: &TypeParam{Name: "T"}}), present
		case "from_string":
			return method(name, &Option{n}, Param{Name: "input", Type: String}), present
		case "zero":
			if o.HasAttr("flag") {
				return method(name, n), present
			}
		}
		if value != nil {
			return Member{Obj: value, Name: name, Type: n}, present
		}
		return Member{}, absent
	case SumObj:
		for i, v := range e.w.info(o).names {
			if v.Name != name {
				continue
			}
			payload := subst(e.w.info(o).payloads[i], typeArgs(o.TypeParams(), n.Args))
			if payload == Void {
				return Member{Obj: v, Name: name, Type: n}, present
			}
			return Member{Obj: v, Name: name, Type: &Fn{Params: []Param{{Type: payload}}, Ret: n}}, present
		}
	case AliasObj:
		if _, _, ok := e.bounds(n); ok && !call {
			switch name {
			case "min", "max":
				return Member{Name: name, Type: Int}, present
			case "range":
				return Member{Name: name, Type: &Array{Int}}, present
			}
		}
		u := e.w.Under(e.pkg, n)
		if _, same := u.(*Named); same {
			m, f := e.staticOnly(u, written, call)
			if m.Obj != nil && m.Obj.Kind == VariantObj { // they are only of the type that lists them
				return Member{}, absent
			}
			if fn, ok := m.Type.(*Fn); ok && f == present && m.Obj == nil { // from, from_string and zero give the alias
				r := *fn
				switch ret := r.Ret.(type) {
				case *Result:
					r.Ret = &Result{n}
				case *Option:
					r.Ret = &Option{n}
				default:
					if identical(ret, u) {
						r.Ret = n
					}
				}
				m.Type = &r
			}
			return m, f
		}
		if !known(u) {
			return Member{}, unsure
		}
	}
	if o.Lang != "" || call && (name == "from" || name == "zero") && o.Kind != StructObj && o.Kind != InterfaceObj && o.Kind != SumObj {
		return Member{}, unsure
	}
	return Member{}, absent
}

// Members lists the fields and methods of a value of type t for code in pkg.
func (w *World) Members(pkg *Package, unit *Unit, t Type) []Member {
	return w.members(pkg, unit, t, map[*Object]bool{}, false)
}

// Quoted is Members where the names have an @, as in x.@type: if two of the structs that t
// embeds have the field, V may take another one than without it.
func (w *World) Quoted(pkg *Package, unit *Unit, t Type) []Member {
	return w.members(pkg, unit, t, map[*Object]bool{}, true)
}

// members is Members or Quoted without the types in done, which it adds to.
func (w *World) members(pkg *Package, unit *Unit, t Type, done map[*Object]bool, quoted bool) []Member {
	e := &env{w: w, pkg: pkg, unit: unit, quoted: quoted}
	seen := map[string]Member{}
	var out []Member
	add := func(m Member) {
		if m.Name == "" || !isName(m.Name) {
			return
		}
		if old, ok := seen[m.Name]; ok { // x.name can be a field where x.name() is a method
			if m.Method == old.Method {
				return
			}
			if same, f := e.find(t, m.Name, m.Method); f != present || same.Method != m.Method || same.Obj != m.Obj {
				return
			}
		}
		seen[m.Name] = m
		out = append(out, m)
	}
	var walk func(t Type)
	of, doubt := t, false // whether some of what is found may not be there for t
	declared := func(p *Package, recv string, args []Type) {
		if p != nil {
			p.methodsOf(recv, func(o *Object) { add(e.methodMember(o, args)) })
		}
	}
	builtin := func(typ string) {
		if o := w.Builtin.names[typ]; o != nil && o.Kind == StructObj {
			for _, f := range w.info(o).fields {
				if _, fixed := deref(w.Under(pkg, deref(t))).(*Fixed); fixed && e.onlyDynamic(f.Name) {
					continue
				}
				if f.Pub || f.Name == "len" || f.Name == "cap" || pkg.Dir == w.Builtin.Dir {
					add(Member{Obj: f, Name: f.Name, Type: f.Type})
				}
			}
		}
		w.Builtin.methodsOf(typ, func(o *Object) {
			if o.Pub || pkg.Dir == w.Builtin.Dir || project.IsTest(filepath.Base(unit.Path)) {
				if m, f := e.member(t, o.Name); f == present {
					add(m)
				}
			}
		})
	}
	walk = func(t Type) {
		switch t := deref(t).(type) {
		case *Named:
			o := w.decl(pkg, t)
			if o == nil || done[o] {
				return
			}
			done[o] = true
			in, list := w.info(o), shownArgs(o.TypeParams(), t.Args)
			declared(e.at(t.Pkg), t.receiver(), list)
			args := typeArgs(o.TypeParams(), list)
			switch o.Kind {
			case StructObj, InterfaceObj:
				for _, f := range in.fields {
					add(Member{Obj: f, Name: f.Name, Type: subst(f.Type, args)})
				}
				for _, m := range in.methods {
					add(Member{Obj: m, Name: m.Name, Method: true, Type: subst(w.Signature(m), args), Mut: m.Mut})
				}
				doubt = doubt || len(in.embeds) > 1 // whose members can clash
				for _, em := range in.embeds {
					em = subst(em, args)
					if n, ok := deref(em).(*Named); ok && o.Kind == StructObj && n.Name != inlineStruct {
						add(Member{Obj: w.decl(pkg, n), Name: n.Name, Type: em})
					}
					walk(em)
				}
			case SumObj:
				if len(in.variants) == 0 {
					return
				}
				for _, m := range w.members(pkg, unit, subst(in.variants[0], args), done, quoted) {
					if !m.Method && !slices.ContainsFunc(in.variants[1:], func(v Type) bool {
						other, f := e.find(subst(v, args), m.Name, false)
						return f != present || other.Method
					}) {
						if c, f := e.member(t, m.Name); f == present {
							add(c)
						}
					}
				}
			case AliasObj:
				if len(in.variants) == 1 {
					doubt = true
					walk(subst(in.variants[0], args))
				}
			case EnumObj:
				for _, name := range flagMethods {
					if m, f := e.member(of, name); f == present {
						add(m)
					}
				}
			}
		case *Basic:
			pkg.methodsOf(t.Name, func(o *Object) {
				if m, f := e.member(t, o.Name); f == present { // builtin has some for byteptr too
					add(m)
				}
			})
			builtin(settle(t).(*Basic).Name)
			for _, name := range []string{"hex", "bin", "str_base"} {
				if m, f := e.member(of, name); f == present && t.ofWidth() {
					add(m)
				}
			}
			_, ptr := of.(*Pointer)
			doubt = doubt || ptr
		case *Array, *Fixed:
			recv := "[]" + Format(elemOf(t), pkg)
			declared(pkg, recv, nil)
			w.Builtin.methodsOf(recv, func(o *Object) { add(e.methodMember(o, nil)) })
			if u := w.Under(pkg, elemOf(t)); u != nil && u != elemOf(t) {
				w.Builtin.methodsOf("[]"+Format(u, pkg), func(o *Object) { add(e.methodMember(o, nil)) })
				doubt = true
			}
			doubt = doubt || isFixed(t)
			if n, ok := elemOf(t).(*Named); ok {
				declared(e.at(n.Pkg), "[]"+Format(n, e.at(n.Pkg)), nil)
			}
			builtin("array")
			for _, name := range []string{"wait", "equals"} {
				if m, f := e.member(t, name); f == present && (name != "equals" || !isFixed(t)) {
					add(m)
				}
			}
		case *Map:
			declared(pkg, Format(t, pkg), nil)
			for _, part := range []Type{t.Val, t.Key} {
				if n, ok := part.(*Named); ok {
					declared(e.at(n.Pkg), Format(t, e.at(n.Pkg)), nil)
				}
			}
			builtin("map")
			add(Member{Name: "len", Type: Int})
		case *Chan:
			for _, name := range []string{"len", "cap", "closed", "close", "try_push", "try_pop"} {
				if m, f := e.member(t, name); f == present {
					add(m)
				}
			}
		case *Thread:
			add(method("wait", t.Elem))
		case *TypeParam:
			add(method("str", String))
		}
	}
	walk(t)
	provided := []string{"free", "clone"}
	var o *Object
	alias := false
	under := w.Under(pkg, deref(t))
	if n, ok := deref(under).(*Named); ok {
		o, alias = w.decl(pkg, n), !identical(n, deref(t))
	}
	_, hidden := under.(*Pointer) // by the alias of a reference
	if o != nil && !hidden && (o.Kind == SumObj || o.Kind == InterfaceObj && !alias) {
		provided = append(provided, "type_name", "type_idx")
	}
	_, ptr := t.(*Pointer)
	switch {
	case o == nil:
		provided = append(provided, "str")
	case o.Pkg == w.Builtin && slices.Contains([]string{"EnumData", "FieldData", "VariantData"}, o.Name): // of $for
		if provided = nil; o.Name == "FieldData" {
			provided = []string{"str"}
		}
	case o.Lang != "" && o.union():
	case o.Kind == InterfaceObj && !ptr: // only what it declares
	case o.Kind != StructObj || e.pkg.SameModule(o.Pkg) || o.Pub: // V does not print what is private
		provided = append(provided, "str")
	}
	for _, name := range provided {
		if m, f := e.find(t, name, true); f == present {
			add(m)
		}
	}
	if !doubt {
		return out
	}
	there := out[:0]
	for _, m := range out {
		found, f := e.find(t, m.Name, m.Method)
		if f != present && !quoted { // two have it, and the @ tells which
			if found, f = e.written(t, "@"+m.Name, m.Method); f == present {
				found.Quoted = true
			}
		}
		if f == present {
			if quoted || found.Quoted {
				m = found
			}
			there = append(there, m)
		}
	}
	return there
}

func isName(s string) bool { return isWord(s[0]) }

// Apart reports whether V gives a pointer to t other members than those of t.
func (w *World) Apart(pkg *Package, t Type) bool {
	_, named := t.(*Named)
	switch t := w.Under(pkg, t).(type) {
	case *Basic:
		return named || t != String
	case *Named:
		o := w.decl(pkg, t)
		return o != nil && o.Kind == InterfaceObj
	}
	return false
}

// Rare lists the fields that only one of the types of the sum type t has. V gives them for a
// value about which a smart cast cannot say anything, such as what a call returns.
func (w *World) Rare(pkg *Package, unit *Unit, t Type) (out []Member) {
	n, ok := deref(w.Under(pkg, t)).(*Named)
	if !ok {
		return nil
	}
	o := w.decl(pkg, n)
	if o == nil || o.Kind != SumObj {
		return nil
	}
	e := &env{w: w, pkg: pkg, unit: unit}
	args := typeArgs(o.TypeParams(), n.Args)
	for _, v := range w.info(o).variants {
		for _, m := range w.Members(pkg, unit, subst(v, args)) {
			if m.Method || m.Obj == nil || !unit.Sees(w, pkg, v, m.Obj) {
				continue
			}
			if m, f := e.fieldBelow(o, args, m.Name, 0); f == present {
				out = append(out, m)
			}
		}
	}
	return out
}

// Statics lists what can follow the name of a type and a dot.
func (w *World) Statics(pkg *Package, unit *Unit, t Type) []Member {
	e := &env{w: w, pkg: pkg, unit: unit}
	var out []Member
	method := func(o *Object) { // without its receiver it is a function that takes it
		if m, f := e.static(t, o.Name, true); f == present && m.Obj == o {
			out = append(out, m)
		}
	}
	if b, ok := t.(*Basic); ok {
		w.Builtin.methodsOf(b.Name, method)
	}
	n, ok := t.(*Named)
	if !ok {
		return out
	}
	o := w.decl(pkg, n)
	if o == nil {
		return nil
	}
	for _, v := range w.info(o).names {
		m, _ := e.static(n, v.Name, false)
		out = append(out, m)
	}
	if o.Kind == EnumObj {
		for _, f := range w.info(o).fields {
			out = append(out, Member{Obj: f, Name: f.Name, Type: n})
		}
		for _, name := range []string{"from", "from_string", "zero"} {
			if name == "zero" && !pkg.SameModule(o.Pkg) {
				continue // V does not find it
			}
			if m, f := e.static(n, name, true); f == present {
				out = append(out, m)
			}
		}
	}
	if _, _, ok := e.bounds(n); ok {
		for _, name := range []string{"min", "max", "range"} {
			m, _ := e.static(n, name, false)
			out = append(out, m)
		}
	}
	if u, ok := w.Under(pkg, n).(*Named); ok && o.Kind == AliasObj {
		for _, m := range w.Statics(pkg, unit, u) {
			if m, f := e.static(n, m.Name, m.Method); f == present {
				out = append(out, m)
			}
		}
	}
	if p := e.at(n.Pkg); p != nil {
		p.Statics(n.Name, func(o *Object) {
			m, _ := e.static(n, o.Name, true)
			out = append(out, m)
		})
		p.methodsOf(n.receiver(), method)
	}
	return out
}
