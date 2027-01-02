package sema

import (
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Kind tells what an Object is.
type Kind uint8

const (
	FnObj Kind = iota
	MethodObj
	StructObj
	InterfaceObj
	EnumObj
	SumObj
	AliasObj
	ConstObj
	GlobalObj
	VarObj
	ParamObj
	FieldObj
	EnumValueObj
	VariantObj // a named variant of a sum type
	ModuleObj
	TypeParamObj
	LabelObj // of a loop, or a place to go to
)

// IsType reports whether k is the kind of a declared type.
func (k Kind) IsType() bool { return k >= StructObj && k <= AliasObj }

// Object is anything a name can refer to. Objects of a package are immutable.
type Object struct {
	Kind  Kind
	count bool // it goes through a range from a number, and V takes it for any integer
	// received marks a variable that a select gives its value: V does not mind that it can change.
	received bool
	// several marks a copy of what can have several types, in a branch of a `match` for them.
	several bool
	// apart marks one of a field or of an element: V gives it each of those types, and not the one that holds them.
	apart bool
	// ofField marks one of those that is of a field.
	ofField bool
	// boxed marks a variable that V takes for the struct that an element of the list refers to.
	boxed bool
	// entry marks one that is of a map.
	entry bool
	Name  string
	Pkg   *Package    // nil for locals
	Unit  *Unit       // the file that declares it
	Span  syntax.Span // of the name
	Node  syntax.Node // the declaration
	Owner *Object     // the type of a field, enum value or interface method
	Lang  string      // "C", "JS" or ""
	Pub   bool
	Mut   bool
	lent  bool // a copy of it is a reference as well; here it does not make objects larger
	loose bool // it is assigned to, and nobody declared it
	far   bool // V has it for a reference to its type, as in `for mut x in &list`
	locks bool // its elements are `shared`
	turns bool // the variable of a loop over something
	made  bool // what it refers to was written in its definition, or in that of another one
	Type  Type // of locals and fields; use World.TypeOf otherwise
	// Import is the key of the package a ModuleObj stands for, "" if not found.
	Import string
	// Magic marks names that exist without being written, such as `it` or `err`.
	Magic bool
	// Unsure marks a declaration that depends on flags the server does not know, or a
	// variable of a statement where V goes on although something is missing or left over.
	Unsure bool
	rare   bool // it is there only with a flag that nobody gives by default
	twin   bool // its package has more declarations of the same thing
	used   bool
	// ref marks a variable that is a reference to what it stands for, as those of
	// `for mut x in list` are.
	ref      bool
	inner    bool      // that reference holds another one, as for a list of pointers
	captured bool      // the copy that a closure has of a variable
	near     []*Object // the types declared inside the same function, for a local type
}

// Spelled returns the name as it is declared, which may be with an @. V wants it like that.
func (o *Object) Spelled() string {
	if o.Unit != nil && o.Unit.File != nil && int(o.Span.P) < len(o.Unit.File.Src) && o.Unit.File.Src[o.Span.P] == '@' {
		return "@" + o.Name
	}
	return o.Name
}

// Of returns the name of the type that the constant o belongs to, as in `const User.max_age = 150`. It is empty for the
// other ones.
func (o *Object) Of() string {
	if d, ok := o.Node.(*syntax.ConstSpec); ok && d.Static != nil {
		return Plain(d.Static.Name)
	}
	return ""
}

// Full returns the name of o, after its type for a constant of one.
func (o *Object) Full() string {
	if of := o.Of(); of != "" {
		return of + "." + o.Name
	}
	return o.Name
}

// Shared reports whether o is a variable, a parameter or a field that can be read only in a lock.
func (o *Object) Shared() bool {
	switch n := o.Node.(type) {
	case *syntax.Binding:
		return n.Kind == syntax.KwShared
	case *syntax.Param:
		return n.Kind == syntax.KwShared
	case *syntax.Field:
		return isShared(n.Type)
	case *syntax.GlobalSpec:
		return isShared(n.Type)
	}
	return false
}

// Refers reports whether the variable o stands for something of others, as a `mut` parameter does.
func (o *Object) Refers() bool { return o.ref || o.Mut && (o.Kind == ParamObj || o.captured) }

// Rebinds reports whether o is the variable of a loop that changes what a reference holds. What
// is assigned to one of some types is another reference.
func (o *Object) Rebinds() bool { return o.inner }

// Replaces reports whether the package of o has other declarations of the same thing, of
// which this one counts.
func (o *Object) Replaces() bool { return o.twin }

// Same reports whether two objects are the same declaration, even when they come
// from different snapshots, or one from a function that has been written again.
func (o *Object) Same(p *Object) bool {
	switch {
	case o == p:
		return true
	case o == nil || p == nil || o.Unit == nil || p.Unit == nil || o.Unit.Path != p.Unit.Path || o.Name != p.Name || o.Magic || p.Magic:
		return false
	case o.Unit == p.Unit || o.Unit.base == nil && p.Unit.base == nil:
		return o.Span == p.Span
	}
	a, there := o.stayed()
	b, also := p.stayed()
	return there && also && a == b && o.Unit.Whole() == p.Unit.Whole()
}

// stayed returns where o is in the whole unit. It is false if it is not known, as it is in the
// body of a function that has been written again.
func (o *Object) stayed() (syntax.Span, bool) {
	d := o.Unit.was
	if d == nil {
		return o.Span, true
	}
	at := syntax.Span{P: o.Span.P + d.P, E: o.Span.E + d.P}
	return at, at.E <= d.Body.P
}

// Import is one import of a file.
type Import struct {
	Path   string // a.b.c
	Name   string // the name it is used by
	Decl   *syntax.ImportDecl
	guards []guard
}

type guard struct {
	x      *syntax.If
	branch int
}

type decl struct {
	stmt   syntax.Stmt
	guards []guard
}

// Unit is what one file contributes, computed once from its syntax.
type Unit struct {
	Path    string
	File    *syntax.File
	Module  string // "main" when the file does not say
	Imports []Import
	// Program marks a file with `fn main` or top-level statements. A directory may
	// hold several, which are then separate programs.
	Program bool
	decls   []decl
	// base is the unit of the whole file when this one only has a function of it, which
	// has changed since. There it was as was says.
	base *Unit
	was  *syntax.FnDecl
}

// Again returns a unit with the function d of u, whose body has been written again. That is all
// that f has.
func (u *Unit) Again(d *syntax.FnDecl, f *syntax.File) *Unit {
	return &Unit{Path: u.Path, File: f, Module: u.Module, Imports: u.Imports, Program: u.Program, base: u, was: d}
}

// Whole returns the unit that has the imports and all the other declarations.
func (u *Unit) Whole() *Unit {
	if u.base != nil {
		return u.base
	}
	return u
}

// says reports whether the module of the file has the attribute called name.
func (u *Unit) says(name string) bool {
	f := u.Whole().File
	return f.Module != nil && hasAttr(f.Module.Attrs, f.Src, name)
}

// Plain removes the @ that lets a keyword be a name. Compile-time names such as
// @FILE keep it.
func Plain(name string) string {
	if len(name) > 1 && name[0] == '@' && name[1] >= 'a' && name[1] <= 'z' {
		return name[1:]
	}
	return name
}

// NewUnit indexes a parsed file.
func NewUnit(path string, f *syntax.File) *Unit {
	u := &Unit{Path: path, File: f, Module: "main"}
	if f.Module != nil && f.Module.Name.Name != "" {
		u.Module = Plain(f.Module.Name.Name)
	}
	for _, d := range f.Imports {
		if len(d.Path) == 0 {
			continue
		}
		parts := make([]string, len(d.Path))
		for i, id := range d.Path {
			parts[i] = Plain(id.Name)
		}
		im := Import{Path: strings.Join(parts, "."), Name: parts[len(parts)-1], Decl: d}
		if d.Alias != nil {
			im.Name = Plain(d.Alias.Name)
		}
		u.Imports = append(u.Imports, im)
	}
	u.collect(f.Decls, nil)
	return u
}

func (u *Unit) collect(stmts []syntax.Stmt, guards []guard) {
	for _, s := range stmts {
		switch s := s.(type) {
		case *syntax.ImportDecl:
			if i := slices.IndexFunc(u.Imports, func(im Import) bool { return im.Decl == s }); i >= 0 {
				u.Imports[i].guards = guards
			}
		case *syntax.ComptimeIfDecl:
			for i, b := range s.If.Branches {
				u.collect(b.Body.Stmts, append(slices.Clip(guards), guard{s.If, i}))
			}
		case *syntax.ExprStmt:
			if m, ok := s.X.(*syntax.Match); ok && m.Comptime {
				for _, b := range m.Branches {
					u.collect(b.Body.Stmts, append(slices.Clip(guards), guard{}))
				}
				continue
			}
			u.Program = u.Program || u.Module == "main"
		case *syntax.FnDecl:
			if s.Receiver == nil && s.Static == nil && s.Lang == "" && s.Name.Name == "main" {
				u.Program = true
			}
			u.decls = append(u.decls, decl{s, guards})
		case *syntax.ConstDecl, *syntax.GlobalDecl, *syntax.EnumDecl, *syntax.StructDecl, *syntax.InterfaceDecl, *syntax.TypeDecl:
			u.decls = append(u.decls, decl{s, guards})
		case *syntax.DefineStmt, *syntax.AssignStmt, *syntax.For, *syntax.ForIn, *syntax.Assert, *syntax.Defer, *syntax.Block:
			u.Program = u.Program || u.Module == "main"
		}
	}
}

type methodKey struct{ recv, name string }

// Package is the set of files that are compiled together as one module.
//
// Several programs may share a directory, and a test sees the module it sits in.
// Those are packages of their own on top of the shared one, which is their Base.
type Package struct {
	Key   string // the directory, or the file for a program or test
	Dir   string
	Name  string
	Units []*Unit
	Base  *Package
	memo

	names   map[string]*Object
	fns     map[string]*Object // functions named like a constant or a global, which names has
	c       map[string]*Object
	ctypes  map[string]*Object // C has a struct stat and a function stat
	methods map[methodKey]*Object
	byRecv  map[string][]*Object
	statics map[methodKey]*Object
	every   bool         // it has what is for any platform or flag
	unsure  bool         // declare marks what it adds as Unsure
	rare    bool         // and as rare
	again   []*Object    // further declarations of a name, for other flags or platforms
	others  []*Object    // the same for methods
	dups    [][2]*Object // a declaration, and an earlier one of the same thing
	globals []*Object
}

// NewPackage merges units into a package. With no target, both sides of every
// compile-time if count.
func NewPackage(key, dir, name string, units []*Unit, base *Package, target project.Target) *Package {
	p := &Package{
		Key: key, Dir: dir, Name: name, Units: units, Base: base, every: target == (project.Target{}),
		names: map[string]*Object{}, fns: map[string]*Object{}, c: map[string]*Object{}, ctypes: map[string]*Object{},
		methods: map[methodKey]*Object{}, byRecv: map[string][]*Object{}, statics: map[methodKey]*Object{},
	}
	for _, u := range units {
		for _, d := range u.decls {
			live := true
			p.unsure, p.rare = false, false
			for _, g := range d.guards {
				if g.x == nil { // one branch of a $match
					p.unsure = true
					continue
				}
				switch BranchTruth(g.x, g.branch, target) {
				case project.No:
					live = live && target == (project.Target{})
				case project.Maybe:
					p.unsure = true
					p.rare = p.rare || BranchTruth(g.x, g.branch, target.Usual()) == project.No
				}
			}
			if live {
				p.declare(u, d.stmt)
			}
		}
	}
	return p
}

func (p *Package) add(o *Object) {
	if o.Name == "" { // the parser reported it
		return
	}
	m := p.names
	if o.Lang != "" && o.Kind.IsType() {
		m = p.ctypes
	} else if o.Lang != "" {
		m = p.c
	} else if old := m[o.Name]; old != nil && old.Kind.isValue() && o.Kind == FnObj {
		m = p.fns
	} else if old != nil && old.Kind == FnObj && o.Kind.isValue() {
		p.fns[o.Name] = old
		m[o.Name] = o
		return
	}
	switch old := m[o.Name]; {
	case old == nil:
		m[o.Name] = o
	case o.instead(old), old.Lang != "" && old.Kind == StructObj && len(old.Node.(*syntax.StructDecl).Fields) == 0:
		o.twin = true
		m[o.Name] = o
		p.again = append(p.again, old)
	default:
		old.twin = true
		p.again = append(p.again, o)
		p.twice(old, o)
	}
}

// addStatic adds o, which the type recv has without a value of it: a function or a constant.
func (p *Package) addStatic(recv string, o *Object) {
	k := methodKey{recv, o.Name}
	switch old := p.statics[k]; {
	case old == nil:
		p.statics[k] = o
	case o.instead(old):
		o.twin = true
		p.statics[k] = o
		p.others = append(p.others, old)
	default:
		old.twin = true
		p.others = append(p.others, o)
		p.twice(old, o)
	}
}

// instead reports whether o is used and not an earlier declaration of the same thing: that
// one needs a flag, or o is in a file for the flag that is given, or it is what x.c.v has for C.
func (o *Object) instead(old *Object) bool {
	if o.rare != old.rare {
		return old.rare
	}
	if o.flagged() != old.flagged() {
		return o.flagged()
	}
	return o.forC() && !old.forC() && (old.Unsure || !o.Unsure)
}

// flagged reports whether o is in a file that is there only with a flag, such as map_d_big.v.
func (o *Object) flagged() bool {
	return strings.Contains(filepath.Base(o.Unit.Path), "_d_")
}

func (o *Object) forC() bool {
	return (o.Kind == FnObj || o.Kind == MethodObj) && o.Lang == "" && strings.HasSuffix(o.Unit.Path, ".c.v")
}

func (p *Package) twice(old, o *Object) {
	// x.c.v replaces what x.v declares, and so do files for a flag.
	if (o.Lang != "" || old.Lang != "") && !(o.Lang == "C" && old.Lang == "C" && o.Kind == StructObj && old.Kind == StructObj) || o.Unsure || old.Unsure || (o.Kind == ConstObj) != (old.Kind == ConstObj) ||
		o.Unit != old.Unit && (special(o.Unit) || special(old.Unit)) {
		return
	}
	for _, o := range []*Object{old, o} {
		d, ok := o.Node.(*syntax.FnDecl)
		if ok && d.Body == nil {
			return // it only says that there is one
		}
		if ok && d.Receiver != nil {
			// Methods of List[T] and List[int] can live together, and those of C.List and List.
			if t := string(o.Unit.File.Src[d.Receiver.Type.Pos():d.Receiver.Type.End()]); strings.ContainsAny(t, "[.") {
				return
			}
		}
	}
	p.dups = append(p.dups, [2]*Object{o, old})
}

func special(u *Unit) bool {
	name := strings.TrimSuffix(filepath.Base(u.Path), ".v")
	return strings.Contains(name, ".") || strings.Contains(name, "_d_") || strings.Contains(name, "_notd_")
}

func (p *Package) declare(u *Unit, s syntax.Stmt) {
	obj := func(k Kind, id *syntax.Ident, n syntax.Node, pub bool, lang string) *Object {
		return &Object{Kind: k, Name: Plain(id.Name), Pkg: p, Unit: u, Span: id.Span, Node: n, Pub: pub, Lang: lang, Unsure: p.unsure, rare: p.rare}
	}
	switch d := s.(type) {
	case *syntax.FnDecl:
		o := obj(FnObj, d.Name, d, d.Pub, d.Lang)
		switch {
		case d.Receiver != nil:
			o.Kind = MethodObj
			o.Mut = d.Receiver.Mut
			recv := receiverName(d.Receiver.Type, u.File.Src)
			k := methodKey{recv, o.Name}
			switch old := p.methods[k]; {
			case old == nil:
				p.methods[k] = o
				p.byRecv[recv] = append(p.byRecv[recv], o)
			case o.instead(old):
				o.twin = true
				p.methods[k] = o
				p.byRecv[recv][slices.Index(p.byRecv[recv], old)] = o
				p.others = append(p.others, old)
			default:
				old.twin = true
				p.others = append(p.others, o)
				p.twice(old, o)
			}
		case d.Static != nil:
			p.addStatic(d.Static.Name, o)
		default:
			p.add(o)
		}
	case *syntax.StructDecl:
		p.add(obj(StructObj, d.Name, d, d.Pub, d.Lang))
	case *syntax.InterfaceDecl:
		p.add(obj(InterfaceObj, d.Name, d, d.Pub, d.Lang))
	case *syntax.EnumDecl:
		p.add(obj(EnumObj, d.Name, d, d.Pub, ""))
	case *syntax.TypeDecl:
		k := SumObj
		if len(d.Variants) == 1 {
			if _, named := d.Variants[0].(*syntax.Call); !named {
				k = AliasObj
			}
		}
		p.add(obj(k, d.Name, d, d.Pub, d.Lang))
	case *syntax.ConstDecl:
		for _, c := range d.Specs {
			if o := obj(ConstObj, c.Name, c, d.Pub, c.Lang); c.Static == nil {
				p.add(o)
			} else if o.Name != "" {
				p.addStatic(c.Static.Name, o)
			}
		}
	case *syntax.GlobalDecl:
		for _, g := range d.Specs {
			o := obj(GlobalObj, g.Name, g, d.Pub, g.Lang)
			o.Mut = true
			p.add(o)
			p.globals = append(p.globals, o)
		}
	}
}

// receiverName is the key methods are stored under: the bare type name, or the
// text of the type for receivers such as []string. Point and C.Point are two types.
func receiverName(t syntax.Expr, src string) string {
	for {
		switch x := t.(type) {
		case *syntax.PrefixType:
			if x.X == nil {
				return ""
			}
			t = x.X
		case *syntax.Index:
			t = x.X
		case *syntax.Ident:
			if x.Name == "byte" {
				return "u8"
			}
			return x.Name
		case *syntax.Selector:
			if id, ok := x.X.(*syntax.Ident); ok {
				return id.Name + "." + x.Sel.Name // C.FILE
			}
			return x.Sel.Name
		default:
			return strings.ReplaceAll(syntax.Span{P: int32(t.Pos()), E: int32(t.End())}.Text(src), " ", "")
		}
	}
}

// receiver is the name of the methods of o, a type, in receiverName.
func (o *Object) receiver() string {
	if o.Lang != "" {
		return o.Lang + "." + o.Name
	}
	return o.Name
}

// typeOfReceiver finds the type that receiverName gave a name to.
func (p *Package) typeOfReceiver(recv string) *Object {
	if name, ok := strings.CutPrefix(recv, "C."); ok {
		return p.typeC(name)
	} else if name, ok := strings.CutPrefix(recv, "JS."); ok {
		return p.lookupC(name)
	}
	return p.Lookup(recv)
}

func (k Kind) isValue() bool { return k == ConstObj || k == GlobalObj }

// has reports whether code of the package writes the names of the one with that key as
// its own.
func (p *Package) has(key string) bool {
	for ; p != nil; p = p.Base {
		if p.Key == key {
			return true
		}
	}
	return false
}

// Function finds the function that name() calls. A constant or a global may have the
// same name.
func (p *Package) Function(name string) *Object {
	for ; p != nil; p = p.Base {
		for _, o := range []*Object{p.names[name], p.fns[name]} {
			if o != nil && o.Kind == FnObj {
				return o
			}
		}
	}
	return nil
}

// Lookup finds a top-level name, looking through the shared package too.
func (p *Package) Lookup(name string) *Object {
	for ; p != nil; p = p.Base {
		if o := p.names[name]; o != nil {
			return o
		}
	}
	return nil
}

// speaks reports whether o is of a language: what C.name declares is not JS.name.
func (o *Object) speaks(lang string) bool {
	of, _, _ := strings.Cut(o.Lang, ".")
	return of == lang
}

func (p *Package) lookupC(name string) *Object {
	for ; p != nil; p = p.Base {
		if o := p.c[name]; o != nil {
			return o
		}
	}
	return nil
}

func (p *Package) typeC(name string) *Object {
	for ; p != nil; p = p.Base {
		if o := p.ctypes[name]; o != nil {
			return o
		}
	}
	return nil
}

func (p *Package) method(recv, name string) *Object {
	for ; p != nil; p = p.Base {
		if o := p.methods[methodKey{recv, name}]; o != nil {
			return o
		}
	}
	return nil
}

// declares reports whether any declaration of type recv has the method, function or field.
func (p *Package) declares(recv, name string) bool {
	if k := (methodKey{recv, name}); p.methods[k] != nil || p.statics[k] != nil && p.statics[k].Kind != ConstObj { // no value has a constant of its type
		return true
	}
	for _, o := range append([]*Object{p.typeOfReceiver(recv)}, p.again...) {
		if o == nil || o.receiver() != recv {
			continue
		}
		switch d := o.Node.(type) {
		case *syntax.StructDecl:
			for _, f := range d.Fields {
				if f.Name != nil && Plain(f.Name.Name) == name {
					return true
				}
			}
		case *syntax.EnumDecl:
			for _, f := range d.Fields {
				if Plain(f.Name.Name) == name {
					return true
				}
			}
		}
	}
	return false
}

func (p *Package) static(recv, name string) *Object {
	for ; p != nil; p = p.Base {
		if o := p.statics[methodKey{recv, name}]; o != nil {
			return o
		}
	}
	return nil
}

// Names calls f for every top-level object.
func (p *Package) Names(f func(*Object)) {
	for ; p != nil; p = p.Base {
		for _, o := range p.names {
			f(o)
		}
		for _, o := range p.fns {
			f(o)
		}
	}
}

// Statics calls f for every function declared as `fn recv.name()`, and every constant as `const recv.name = 1`.
func (p *Package) Statics(recv string, f func(*Object)) {
	for ; p != nil; p = p.Base {
		for k, o := range p.statics {
			if k.recv == recv {
				f(o)
			}
		}
	}
}

func (p *Package) methodsOf(recv string, f func(*Object)) {
	for ; p != nil; p = p.Base {
		for _, o := range p.byRecv[recv] {
			f(o)
		}
	}
}

// IsProgramDir reports the units of a directory that are programs of their own.
// One program and the rest of the directory are a single package.
func programs(units []*Unit) (n int) {
	for _, u := range units {
		if u.Program {
			n++
		}
	}
	return n
}

// Shared returns the units that every file of the module sees: all of them
// unless the directory holds several programs.
func Shared(units []*Unit) []*Unit {
	if programs(units) <= 1 {
		return units
	}
	var out []*Unit
	for _, u := range units {
		if !u.Program {
			out = append(out, u)
		}
	}
	return out
}

// ModuleOf picks the module a directory holds.
func ModuleOf(dir string, units []*Unit) string {
	names := make([]string, len(units))
	for i, u := range units {
		names[i] = u.Module
	}
	return project.ModuleOf(dir, names)
}

// BranchTruth tells whether a branch of a compile-time if is compiled.
func BranchTruth(x *syntax.If, i int, t project.Target) project.Truth {
	result := project.Yes
	for j := 0; j <= i; j++ {
		v := project.Yes
		if c := x.Branches[j].Cond; c != nil {
			v = condTruth(c, t)
		}
		if j == i {
			if result == project.Yes || v == project.No {
				return v
			}
			return result
		}
		switch v {
		case project.Yes:
			return project.No
		case project.Maybe:
			result = project.Maybe
		}
	}
	return result
}

// ofTypes reports whether the condition of a $if, as it is written, asks only about types and
// their members: then no branch is for another platform or flag.
func ofTypes(cond string) bool {
	for part := range strings.FieldsFuncSeq(cond, func(r rune) bool { return r == '&' || r == '|' }) {
		asks := func(word string) bool { return strings.Contains(part, word) }
		if asks(" is ") || asks(" !is ") || asks(" in ") || asks(" !in ") { // `T is ?int` has no flag
			continue
		}
		if strings.ContainsAny(part, "?@(") || !asks(".") {
			return false
		}
	}
	return true
}

func condTruth(c syntax.Expr, t project.Target) project.Truth {
	switch c := c.(type) {
	case *syntax.Ident:
		return t.Flag(c.Name)
	case *syntax.Paren:
		return condTruth(c.X, t)
	case *syntax.Postfix:
		if id, ok := c.X.(*syntax.Ident); ok {
			return t.Defined(id.Name)
		}
	case *syntax.Lit:
		switch c.Kind {
		case syntax.KwTrue:
			return project.Yes
		case syntax.KwFalse:
			return project.No
		}
	case *syntax.Unary:
		if c.Op == syntax.Not {
			switch condTruth(c.X, t) {
			case project.Yes:
				return project.No
			case project.No:
				return project.Yes
			}
		}
	case *syntax.Binary:
		if x, ok := c.X.(*syntax.Ident); ok && x.Name == "@BACKEND" {
			native := t.Flag("native")
			y, ok := c.Y.(*syntax.StringLit)
			if !ok || y.E-y.P != int32(len("'c'")) || native != project.No { // no other has a name so short
				return project.Maybe
			} else if c.Op == syntax.Eq && t.Backend == "" || c.Op == syntax.Ne && t.Backend != "" {
				return project.Yes
			} else if c.Op == syntax.Eq || c.Op == syntax.Ne {
				return project.No
			}
		}
		a, b := condTruth(c.X, t), condTruth(c.Y, t)
		switch c.Op {
		case syntax.AndAnd:
			if a == project.No || b == project.No {
				return project.No
			}
			if a == project.Yes && b == project.Yes {
				return project.Yes
			}
		case syntax.OrOr:
			if a == project.Yes || b == project.Yes {
				return project.Yes
			}
			if a == project.No && b == project.No {
				return project.No
			}
		}
	}
	return project.Maybe
}
