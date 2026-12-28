package sema

import (
	"slices"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Member is a field or method of a type.
type Member struct {
	Obj    *Object // nil when the compiler provides it
	Name   string
	Type   Type // of the field, or the *Fn of the method; nil if unknown
	Method bool
	// Mut tells that a method needs a mutable receiver.
	Mut bool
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

func (e *env) memberDepth(t Type, name string, call bool, depth int) (Member, found) {
	if depth > 12 {
		return Member{}, unsure
	}
	t = deref(t)
	switch t := t.(type) {
	case *Named:
		return e.namedMember(t, name, call, depth)
	case *Basic:
		if t == String && !call {
			if f, ok := e.builtinField("string", name); ok {
				return f, present
			}
		}
		return e.basicMember(t, name)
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
	if hasOwn && call {
		return own, present
	}
	in := e.w.info(o)
	args := typeArgs(o.TypeParams(), n.Args)
	result := absent
	switch {
	case !hasOwn || o.Kind == StructObj || o.Kind == InterfaceObj:
	case o.Kind == SumObj || o.Kind == AliasObj:
		if m, f := e.fieldBelow(o, args, name, depth); f == present || f == unsure {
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
				if m, ok := universal(name); call && ok == present && !callable(f.Type) {
					return m, present // x.str() next to a field `str`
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
				return Member{Obj: m, Name: name, Method: true, Type: subst(e.w.Signature(m), args)}, present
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
			if f == present && !(m.Obj == nil && name != "str") {
				if promoted.Name != "" && promoted.Obj != m.Obj { // V calls it ambiguous
					return Member{}, unsure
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
		if o.Lang != "" {
			result = unsure // C structs are declared as far as needed
		}
	case SumObj:
		if m, f := universal(name); f == present && call {
			return m, f
		}
		if m, f := e.fieldBelow(o, args, name, depth); f != absent {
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
				return Member{}, unsure
			}
		case *Named:
			if m.Method && m.Obj == nil && slices.Contains(flagMethods, name) {
				return Member{}, unsure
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

// fieldBelow finds a field of what the alias o stands for, or one that all the
// variants of the sum type o share.
func (e *env) fieldBelow(o *Object, args map[string]Type, name string, depth int) (Member, found) {
	var field Member
	has, variants := 0, e.w.info(o).variants
	for _, v := range variants {
		m, f := e.memberDepth(subst(v, args), name, false, depth+1)
		if f == unsure {
			return Member{}, unsure
		}
		if f == present && !m.Method {
			if has++; has == 1 {
				field = m
			}
		}
	}
	switch has {
	case 0:
		return Member{}, absent
	case len(variants):
		return field, present
	}
	return Member{}, unsure
}

func callable(t Type) bool {
	switch t.(type) {
	case nil, *Fn, *Named, *TypeParam, *Option, *Pointer:
		return true
	}
	return false
}

// ownMethod finds a method declared on n itself.
func (e *env) ownMethod(n *Named, name string) (Member, bool) {
	p := e.at(n.Pkg)
	if p == nil || n.local != nil {
		return Member{}, false
	}
	o := p.method(n.Name, name)
	if o == nil {
		return Member{}, false
	}
	return e.methodMember(o, n.Args), true
}

func (e *env) methodMember(o *Object, args []Type) Member {
	var t Type
	if f := e.w.Signature(o); f != nil {
		t = subst(f, typeArgs(receiverParams(o.Node.(*syntax.FnDecl)), args))
	}
	return Member{Obj: o, Name: o.Name, Method: true, Type: t, Mut: o.Mut}
}

func (e *env) basicMember(b *Basic, name string) (Member, found) {
	recv := []string{b.Name}
	switch b {
	case IntLit:
		recv = []string{"int", "u8", "i64", "u64", "f64"}
	case FloatLit:
		recv = []string{"f64"}
	case Nil, None, Void:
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
	if basics[b.Name] == nil { // u24 and the like
		return Member{}, unsure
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
	fixedMethods = append([]string{"all", "any", "clone", "contains", "count", "filter", "index", "last_index", "map", "pointers", "sort", "str", "wait"},
		ownFixedMethods...)
	ownFixedMethods = []string{"reverse", "reverse_in_place", "sort_with_compare", "sorted", "sorted_with_compare"}
	flagMethods     = []string{"has", "all", "is_empty", "set", "set_all", "clear", "clear_all", "toggle"}
)

// onlyDynamic reports whether V refuses for an array of a fixed length what the others have.
func (e *env) onlyDynamic(name string) bool {
	_, field := e.builtinField("array", name)
	return field && name != "len" || name == "free"
}

func (e *env) arrayMember(t Type, name string) (Member, found) {
	elem := elemOf(t)
	recv := "[]" + Format(elem, e.pkg.Key)
	for _, p := range []*Package{e.pkg, e.w.Builtin} {
		if o := p.method(recv, name); o != nil {
			return e.methodMember(o, nil), present
		}
	}
	if n, ok := elem.(*Named); ok { // declared next to the element type
		if p := e.at(n.Pkg); p != nil {
			if o := p.method("[]"+Format(n, n.Pkg), name); o != nil {
				return e.methodMember(o, nil), present
			}
		}
	}
	if u := e.w.Under(e.pkg, elem); u != elem && u != nil {
		if o := e.w.Builtin.method("[]"+Format(u, e.pkg.Key), name); o != nil {
			return e.methodMember(o, nil), present
		}
	}
	if f, ok := t.(*Fixed); ok {
		if o := e.pkg.method(Format(f, e.pkg.Key), name); o != nil {
			return e.methodMember(o, nil), present
		}
	}
	_, fixed := t.(*Fixed)
	if fixed && e.onlyDynamic(name) {
		return Member{}, absent
	}
	if f, ok := e.builtinField("array", name); ok {
		return f, present
	}
	if fixed && !slices.Contains(fixedMethods, name) && e.w.Builtin.method("array", name) != nil {
		return Member{}, unsure // it does not work, but V does not say so
	}
	switch name {
	case "to_fixed_size":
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
			if fixed && slices.Contains(ownFixedMethods, name) { // V does not tell what it returns
				f.Ret = nil
			}
		}
	}
	if name == "map" {
		f.Ret = &Array{nil}
	}
	if name == "get" {
		f.Ret = &Option{elem}
	}
	if name == "sort_with_compare" || name == "sorted_with_compare" {
		item := Param{Type: &Pointer{elem}}
		f.Params = []Param{{Name: "callback", Type: &Fn{Params: []Param{item, item}, Ret: Int}}}
	}
	if name == "sort" || name == "sorted" { // the comparison is optional
		f.Params = nil
		f.Variadic = true
		f.Params = []Param{{Name: "callback"}}
	}
	return Member{Obj: o, Name: name, Method: true, Type: f, Mut: o.Mut}, present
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
	recv := Format(t, e.pkg.Key)
	for _, p := range []*Package{e.pkg, e.w.Builtin} {
		if o := p.method(recv, name); o != nil {
			return e.methodMember(o, nil), present
		}
	}
	for _, part := range []Type{t.Val, t.Key} { // declared next to what it holds
		if n, ok := part.(*Named); ok {
			if p := e.at(n.Pkg); p != nil {
				if o := p.method(Format(t, n.Pkg), name); o != nil {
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

// static finds what `Type.name` refers to.
func (e *env) static(t Type, name string) (Member, found) {
	if _, ok := t.(*TypeParam); ok || t == nil {
		return Member{}, unsure
	}
	n, ok := t.(*Named)
	if !ok {
		return Member{}, unsure
	}
	o := e.w.decl(e.pkg, n)
	if o == nil {
		return Member{}, unsure
	}
	if p := e.at(n.Pkg); p != nil && n.local == nil {
		if s := p.static(n.Name, name); s != nil {
			var sig Type
			if f := e.w.Signature(s); f != nil {
				sig = subst(f, typeArgs(o.TypeParams(), n.Args))
			}
			return Member{Obj: s, Name: name, Method: true, Type: sig}, present
		}
	}
	switch o.Kind {
	case EnumObj:
		for _, f := range e.w.info(o).fields {
			if f.Name == name {
				return Member{Obj: f, Name: name, Type: n}, present
			}
		}
		switch name {
		case "from":
			return method(name, &Result{n}, Param{Name: "input"}), present
		case "from_string":
			return method(name, &Option{n}, Param{Name: "input", Type: String}), present
		case "zero":
			if o.HasAttr("flag") {
				return method(name, n), present
			}
		}
		return Member{}, absent
	case SumObj:
		for i, v := range e.w.info(o).names {
			if v.Name != name {
				continue
			}
			payload := subst(e.w.info(o).variants[i], typeArgs(o.TypeParams(), n.Args))
			if payload == Void {
				return Member{Obj: v, Name: name, Type: n}, present
			}
			return Member{Obj: v, Name: name, Type: &Fn{Params: []Param{{Type: payload}}, Ret: n}}, present
		}
	case AliasObj:
		u := e.w.Under(e.pkg, n)
		if _, same := u.(*Named); same {
			return e.static(u, name)
		}
	}
	return Member{}, unsure
}

// Members lists the fields and methods of a value of type t for code in pkg.
func (w *World) Members(pkg *Package, unit *Unit, t Type) []Member {
	return w.members(pkg, unit, t, map[*Object]bool{})
}

// members is Members without the types in done, which it adds to.
func (w *World) members(pkg *Package, unit *Unit, t Type, done map[*Object]bool) []Member {
	e := &env{w: w, pkg: pkg, unit: unit}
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
	of, several := t, false // whether a struct embeds several types, whose members can clash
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
				if f.Pub || f.Name == "len" || f.Name == "cap" || pkg == w.Builtin {
					add(Member{Obj: f, Name: f.Name, Type: f.Type})
				}
			}
		}
		w.Builtin.methodsOf(typ, func(o *Object) {
			if o.Pub || pkg.Dir == w.Builtin.Dir || typ == "array" && o.Name == "get" {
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
			declared(e.at(t.Pkg), t.Name, t.Args)
			in := w.info(o)
			args := typeArgs(o.TypeParams(), t.Args)
			switch o.Kind {
			case StructObj, InterfaceObj:
				for _, f := range in.fields {
					add(Member{Obj: f, Name: f.Name, Type: subst(f.Type, args)})
				}
				for _, m := range in.methods {
					add(Member{Obj: m, Name: m.Name, Method: true, Type: subst(w.Signature(m), args)})
				}
				several = several || len(in.embeds) > 1
				for _, em := range in.embeds {
					em = subst(em, args)
					if n, ok := deref(em).(*Named); ok && o.Kind == StructObj {
						add(Member{Obj: w.decl(pkg, n), Name: n.Name, Type: em})
					}
					walk(em)
				}
			case SumObj:
				if len(in.variants) > 0 {
					for _, m := range w.members(pkg, unit, subst(in.variants[0], args), done) {
						if !m.Method {
							if c, f := e.member(t, m.Name); f == present {
								add(c)
							}
						}
					}
				}
			case AliasObj:
				if len(in.variants) == 1 {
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
			declared(pkg, t.Name, nil)
			builtin(settle(t).(*Basic).Name)
		case *Array, *Fixed:
			recv := "[]" + Format(elemOf(t), pkg.Key)
			declared(pkg, recv, nil)
			w.Builtin.methodsOf(recv, func(o *Object) { add(e.methodMember(o, nil)) })
			if u := w.Under(pkg, elemOf(t)); u != nil && u != elemOf(t) {
				w.Builtin.methodsOf("[]"+Format(u, pkg.Key), func(o *Object) { add(e.methodMember(o, nil)) })
			}
			if n, ok := elemOf(t).(*Named); ok {
				declared(e.at(n.Pkg), "[]"+Format(n, n.Pkg), nil)
			}
			builtin("array")
			for _, name := range []string{"wait", "to_fixed_size"} {
				if m, f := e.member(t, name); f == present {
					add(m)
				}
			}
		case *Map:
			declared(pkg, Format(t, pkg.Key), nil)
			for _, part := range []Type{t.Val, t.Key} {
				if n, ok := part.(*Named); ok {
					declared(e.at(n.Pkg), Format(t, n.Pkg), nil)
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
	if n, ok := deref(w.Under(pkg, deref(t))).(*Named); ok {
		o = w.decl(pkg, n)
	}
	if o != nil && (o.Kind == SumObj || o.Kind == InterfaceObj) {
		provided = append(provided, "type_name", "type_idx")
	}
	if o == nil || o.Kind != StructObj || e.pkg.SameModule(o.Pkg) || o.Pub || o.Lang != "" { // V does not print what is private
		provided = append(provided, "str")
	}
	for _, name := range provided {
		if m, f := e.find(t, name, true); f == present {
			add(m)
		}
	}
	if several {
		out = slices.DeleteFunc(out, func(m Member) bool { _, f := e.find(t, m.Name, m.Method); return f != present })
	}
	return out
}

func isName(s string) bool { return isWord(s[0]) }

// Statics lists what can follow the name of a type and a dot.
func (w *World) Statics(pkg *Package, unit *Unit, t Type) []Member {
	e := &env{w: w, pkg: pkg, unit: unit}
	n, ok := t.(*Named)
	if !ok {
		return nil
	}
	o := w.decl(pkg, n)
	if o == nil {
		return nil
	}
	var out []Member
	for _, v := range w.info(o).names {
		m, _ := e.static(n, v.Name)
		out = append(out, m)
	}
	if o.Kind == EnumObj {
		for _, f := range w.info(o).fields {
			out = append(out, Member{Obj: f, Name: f.Name, Type: n})
		}
		for _, name := range []string{"from", "from_string", "zero"} {
			if m, f := e.static(n, name); f == present {
				out = append(out, m)
			}
		}
	}
	if u, ok := w.Under(pkg, n).(*Named); ok && o.Kind == AliasObj {
		for _, m := range w.Statics(pkg, unit, u) {
			if m, f := e.static(n, m.Name); f == present {
				out = append(out, m)
			}
		}
	}
	if p := e.at(n.Pkg); p != nil {
		p.Statics(n.Name, func(o *Object) {
			m, _ := e.static(n, o.Name)
			out = append(out, m)
		})
	}
	return out
}
