package sema

import (
	"math"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Loader supplies packages. A Loader stands for one immutable state of the disk,
// and answers the same question always with the same package.
type Loader interface {
	// Package returns the package with the given key, nil if there is none.
	Package(key string) *Package
	// Resolve returns the key of the module a file imports, "" if not found.
	Resolve(u *Unit, path string) string
	// Exists reports whether the import names a directory with V files, even if
	// none of them is compiled for this platform.
	Exists(u *Unit, path string) bool
	// Hidden returns the package with the given key as if the files and branches
	// for every platform and flag were compiled at once. It is only consulted
	// before reporting that something does not exist.
	Hidden(key string) *Package
	// Top reports whether the folder of a file is right inside the one that modules are looked
	// for in.
	Top(u *Unit) bool
}

// World answers questions about one state of the program. It is safe for
// concurrent use; everything it remembers is derived from the Loader.
type World struct {
	Loader
	Target  project.Target
	Builtin *Package
	memo

	sigs    sync.Map    // *Object -> *Fn
	infos   sync.Map    // *Object -> *typeInfo
	values  sync.Map    // *Object -> Type of a const or global
	inlines sync.Map    // *syntax.StructDecl or *syntax.StructLit -> *Object of a struct without a name
	enums   sync.Map    // *Object of an enum -> its enumNumbers
	library sync.Map    // *Unit of the library of V -> *Info, to read its generic functions
	shares  atomic.Bool // a field that is `shared` was seen
}

// NewWorld returns a World over l. builtin is the key of the builtin module.
func NewWorld(l Loader, t project.Target, builtin string) *World {
	w := &World{Loader: l, Target: t}
	if builtin != "" {
		w.Builtin = l.Package(builtin)
	}
	if w.Builtin == nil {
		w.Builtin = NewPackage("builtin", "", "builtin", nil, nil, t)
	}
	return w
}

// env is the place code is read from: it decides what names mean.
type env struct {
	w       *World
	pkg     *Package
	unit    *Unit
	tparams []string
	given   map[string]Type  // what a type parameter is, when a generic function is read for some types
	busy    *asking          // constants whose value is being typed, to stop cycles
	near    []*Object        // types declared inside the function being read
	numbers map[string]int64 // of the enum whose values are being read
	enums   *enumsAsked      // those whose values are being read, as one can ask for another
	runes   bool             // characters are numbers too
	cut     bool             // evalInt gave up, although it could know more from another place
	c       *checker         // nil unless a file is being checked
	dormant bool             // the code is for another platform or flag than the one compiled here
	steps   int32            // how many more types the search below may look into

	// The types a search for a member is inside of: half-written code can make types
	// contain each other.
	inside []*Object
	quoted bool // the member that is looked for is written with an @, as x.@type
}

func (w *World) envOf(o *Object) *env {
	return &env{w: w, pkg: o.Pkg, unit: o.Unit, near: o.near, dormant: o.Pkg != nil && o.Pkg.every}
}

// nearby finds a type declared inside the function being read.
func (e *env) nearby(name string) *Object {
	for _, o := range slices.Backward(e.near) {
		if o.Name == name {
			return o
		}
	}
	return nil
}

// at returns the package to search for members of a type declared in key: the
// program or test being checked may add to it.
func (e *env) at(key string) *Package { return e.w.from(e.pkg, key) }

func (w *World) from(pkg *Package, key string) *Package {
	if pkg.has(key) {
		return pkg
	}
	if key == w.Builtin.Key {
		return w.Builtin
	}
	if key == "" {
		return nil
	}
	return w.Package(key)
}

// lookup resolves a name that is not a local.
func (e *env) lookup(name string) *Object {
	if o := e.pkg.Lookup(name); o != nil {
		if o.twin && o.Unit != e.unit.Whole() { // the one of this file comes first
			for _, x := range o.Pkg.again {
				if x.Name == name && x.Unit == e.unit.Whole() && x.Kind == o.Kind && (x.forC() || !o.forC()) {
					return x
				}
			}
		}
		return o
	}
	for _, im := range e.unit.Imports {
		for _, s := range im.Decl.Syms {
			if Plain(s.Name) == name {
				if p := e.w.from(e.pkg, e.w.Resolve(e.unit, im.Path)); p != nil {
					if o := p.Lookup(name); o != nil {
						e.usedImport(im)
						return o
					}
				}
			}
		}
	}
	if strings.HasSuffix(e.unit.Path, ".vsh") { // scripts see the os module
		if p := e.w.Package(e.w.Resolve(e.unit, "os")); p != nil {
			if o := p.Lookup(name); o != nil && o.Pub {
				return o
			}
		}
	}
	return e.w.Builtin.Lookup(name)
}

func (e *env) usedImport(im Import) {
	if e.c != nil && !slices.Contains(e.c.imports, im.Decl) {
		e.c.imports = append(e.c.imports, im.Decl)
	}
}

// module resolves the name of an imported module.
func (e *env) module(name string) (*moduleRef, *Import) {
	for i := range e.unit.Imports {
		im := &e.unit.Imports[i]
		if im.Name == name {
			e.usedImport(*im)
			return &moduleRef{Key: e.w.Resolve(e.unit, im.Path)}, im
		}
	}
	switch {
	case foreign(name):
		return &moduleRef{Lang: name}, nil
	case name == e.pkg.Name:
		return &moduleRef{Key: e.pkg.Key}, nil
	case name == "builtin":
		return &moduleRef{Key: e.w.Builtin.Key}, nil
	case name == "os" && strings.HasSuffix(e.unit.Path, ".vsh"):
		return &moduleRef{Key: e.w.Resolve(e.unit, "os")}, nil
	}
	return nil, nil
}

// importsType reports whether one of the modules that the file imports has the type name.
func (e *env) importsType(name string) bool {
	return name[0] >= 'A' && name[0] <= 'Z' && slices.ContainsFunc(e.unit.Imports, func(im Import) bool {
		p := e.at(e.w.Resolve(e.unit, im.Path))
		if p == nil {
			return false
		}
		o := p.Lookup(name)
		return o != nil && o.Kind.IsType()
	})
}

// elsewhere reports whether to say nothing about name, which p lacks: either nobody
// would hear it, or a file of the same directory that is not compiled here declares it.
func (e *env) elsewhere(p *Package, name string) bool {
	return e.c == nil || e.c.silent() || p == nil || e.w.elsewhere(p, name)
}

// imported reports whether an import lists a name. If its module lacks it, or is missing,
// that is said there.
func (e *env) imported(name string) bool {
	return slices.ContainsFunc(e.unit.Imports, func(im Import) bool {
		return slices.ContainsFunc(im.Decl.Syms, func(s *syntax.Ident) bool { return Plain(s.Name) == name })
	})
}

// elsewhere reports whether name, which p lacks, is declared by a file of the
// same directory that is not compiled here. It may have to read all of them.
func (w *World) elsewhere(p *Package, name string) bool {
	for _, h := range w.hidden(p) {
		if h.names[name] != nil {
			return true
		}
	}
	return false
}

// elsewhereC is elsewhere for C.name.
func (w *World) elsewhereC(p *Package, name string) bool {
	for _, h := range w.hidden(p) {
		if h.c[name] != nil || h.ctypes[name] != nil {
			return true
		}
	}
	return false
}

// hidden returns the packages to look in before saying that p lacks something.
func (w *World) hidden(p *Package) (out []*Package) {
	for ; p != nil; p = p.Base {
		if h := w.Hidden(p.Key); h != nil {
			out = append(out, h)
		}
	}
	return out
}

// other finds what p lacks among what its files declare for other platforms and flags,
// for code that is for one of them too. When there are several with that name it is the
// only one of the same file, if any. in tells where a package has them.
func (e *env) other(p *Package, name string, in func(*Package) map[string]*Object) *Object {
	if !e.dormant {
		return nil
	}
	for _, h := range e.w.hidden(p) {
		first := in(h)[name]
		if first == nil {
			continue
		}
		all := []*Object{first}
		for _, o := range h.again {
			if o.Name == name && o.Lang == first.Lang && (o.Lang == "" || o.Kind.IsType() == first.Kind.IsType()) {
				all = append(all, o)
			}
		}
		if near := slices.DeleteFunc(slices.Clone(all), func(o *Object) bool { return o.Unit.Path != e.unit.Path }); len(near) > 0 {
			all = near
		}
		if len(all) == 1 {
			return all[0]
		}
	}
	return nil
}

func names(p *Package) map[string]*Object { return p.names }

func (e *env) errorf(n syntax.Node, code, msg string) {
	if e.c != nil {
		e.c.report(n, Error, code, msg)
	}
}

func (e *env) use(id *syntax.Ident, o *Object) {
	if e.c != nil {
		e.c.use(id, o)
	}
}

func named(o *Object, args []Type) *Named {
	mod := o.Pkg.Name
	if o.Lang != "" {
		mod = o.Lang
	}
	n := &Named{Pkg: o.Pkg.Key, Mod: mod, Name: o.Name, Args: args}
	if o.near != nil {
		n.local = o
		if o.inline() {
			n.Mod = ""
		}
	}
	return n.weigh()
}

// receiver is the name of the methods of n in receiverName.
func (n *Named) receiver() string {
	if n.Mod == "C" || n.Mod == "JS" {
		return n.Mod + "." + n.Name
	}
	return n.Name
}

// looksGeneric reports whether an unresolved name can only be a type parameter.
func looksGeneric(name string) bool { return len(name) == 1 && name[0] >= 'A' && name[0] <= 'Z' }

// typ reads a type.
func (e *env) typ(x syntax.Expr) Type {
	switch x := x.(type) {
	case *syntax.Ident:
		if ofNothing(x) && !ofRuntime[e.pkg.Name] {
			e.errorf(x, "unknown-type", "`"+x.Name+"` alone is a type of the runtime: write what it holds, such as "+
				map[string]string{"map": "`map[string]int`", "array": "`[]int`"}[x.Name])
		}
		return e.typeName(x, nil)
	case *syntax.Selector:
		return e.typeSelector(x, nil)
	case *syntax.Index:
		args := make([]Type, len(x.Args))
		for i, a := range x.Args {
			args[i] = e.typ(a)
			e.notInside(a)
		}
		var t Type
		switch b := x.X.(type) {
		case *syntax.Ident:
			t = e.typeName(b, args)
		case *syntax.Selector:
			t = e.typeSelector(b, args)
		}
		if e.c != nil {
			e.c.fewArgs(x, t)
		}
		e.c.allowedType(x, t)
		return t
	case *syntax.PrefixType:
		if x.X == nil {
			switch x.Op {
			case syntax.Question:
				return &Option{Void}
			case syntax.Not:
				return &Result{Void}
			}
			return nil
		}
		if op, wraps := wrapper(x); wraps {
			if in, twice := wrapper(x.X); twice {
				e.errorf(x, "type", "`"+op.String()+in.String()+"`: a type is an option or a result only once")
			}
		}
		if x.Op == syntax.Ellipsis && e.c != nil { // V does not look at the constraints there
			defer func(lax bool) { e.c.lax = lax }(e.c.lax)
			e.c.lax = true
		}
		t := e.typ(x.X)
		if x.Op != syntax.KwShared && x.Op != syntax.KwAtomic && x.Op != syntax.KwMut {
			e.notInside(x.X)
		}
		switch x.Op {
		case syntax.Amp, syntax.Star, syntax.KwMut:
			return &Pointer{t}
		case syntax.Question:
			if e.optional(t) {
				return t
			}
			return &Option{t}
		case syntax.Not:
			return &Result{t}
		case syntax.Ellipsis:
			return &Array{t}
		}
		return t
	case *syntax.Unary: // &T written where a value may stand
		if x.Op == syntax.Amp {
			return &Pointer{e.typ(x.X)}
		}
	case *syntax.ArrayType:
		t := e.typ(x.Elem)
		e.notInside(x.Elem)
		if x.Len == nil {
			return &Array{t}
		}
		if n := e.indexEnum(x.Len); n != nil {
			return e.byEnum(x, n, t)
		}
		n := int64(-1)
		by := *e
		if by.c = nil; e.c != nil { // the names of the length are those of any value
			e.c.mute++
			e.c.value(x.Len, nil)
			e.c.mute--
		}
		if v, ok := by.evalInt(x.Len, 0); ok {
			n = v
		} else if id, ok := x.Len.(*syntax.Ident); ok && basicType(Plain(id.Name)) != nil && e.lookup(Plain(id.Name)) == nil {
			if e.c != nil { // V says nothing of most of these, and the C that it writes is wrong
				e.c.rule(x, Error, "type", "`"+id.Name+"` is a type, and not a number of elements: a map is a `map["+id.Name+"]"+e.c.text(x.Elem)+"`")
			}
			return nil
		}
		if e.c != nil {
			e.c.mute++
			e.c.value(x.Len, Int)
			e.c.mute--
			if e.c.heading.what != "" && !e.c.silent() && (!hasBuiltin(x.Len) || isA[*syntax.Builtin](x.Len)) {
				e.c.size(x.Len, 0) // V finds most of this only when it compiles the C that it writes
			}
		}
		// For the sizes that C has there is nothing to pack, so that it is the array without it.
		b, isNumber := t.(*Basic)
		return &Fixed{Elem: t, Len: n, Packed: x.Packed && isNumber && b.ofWidth()}
	case *syntax.MapType:
		e.notInside(x.Key)
		e.notInside(x.Val)
		return &Map{e.typ(x.Key), e.typ(x.Val)}
	case *syntax.ComptimeType: // $comptime(f(1)), which gives the type
		for _, t := range x.Types {
			e.typ(t)
		}
		if e.c != nil {
			old := e.c.making
			e.c.making = true
			for _, a := range x.Args {
				e.c.value(a, nil)
			}
			e.c.making = old
		}
	case *syntax.ChanType:
		if x.Thread {
			if x.Elem == nil {
				return &Thread{Void}
			}
			return &Thread{e.typ(x.Elem)}
		}
		if x.Elem != nil {
			e.notInside(x.Elem)
		}
		if x.Elem == nil {
			e.errorf(x, "unknown-type", "expected what goes through the channel: `chan int`")
			return &Chan{}
		}
		p, ok := x.Elem.(*syntax.PrefixType)
		return &Chan{e.typ(x.Elem), ok && p.Op == syntax.KwMut}
	case *syntax.FnType:
		for _, p := range x.Params {
			if p.Name != nil && e.c != nil {
				e.c.notReserved(p.Name)
			}
		}
		return e.fnType(x.Params, x.Ret)
	case *syntax.TupleType:
		if len(x.Elems) == 1 { // [](?int)
			return e.typ(x.Elems[0])
		}
		t := &Tuple{}
		for _, el := range x.Elems {
			t.Elems = append(t.Elems, e.typ(el))
		}
		return t
	case *syntax.Paren:
		return e.typ(x.X)
	case *syntax.StructLit: // decode[map[string]User{}](text)
		if x.Type != nil && len(x.Fields) == 0 {
			return e.typ(x.Type)
		}
	case *syntax.Lit:
		if x.Kind == syntax.KwNone {
			return None
		}
	case *syntax.Call: // a named variant of a sum type
		for _, a := range x.Args {
			e.typ(a.X)
		}
	case *syntax.Builtin: // typeof(x)
		if e.c != nil {
			if x.Kind == syntax.KwTypeOf && e.c.fn != nil {
				if len(x.Args) == 1 {
					return settle(e.c.value(x.Args[0], nil))
				}
				e.c.expr(x, nil)
				return nil
			}
			e.c.mute++
			defer func() { e.c.mute-- }()
			if x.Kind == syntax.KwTypeOf && len(x.Args) == 1 {
				return settle(e.c.value(x.Args[0], nil))
			}
			e.c.expr(x, nil)
		}
	case *syntax.StructType:
		if x.Decl == nil {
			return nil
		}
		o := e.inline(x.Decl)
		if e.c != nil {
			e.c.structBody(x.Decl, o)
		}
		return named(o, nil)
	}
	return nil
}

// inlineStruct is the name of the types that `struct { ... }` declares where a type is
// expected. V has rules of its own to compare them, so nothing is reported about that.
const inlineStruct = "struct"

func (o *Object) inline() bool { return o.Name == inlineStruct }

// inForeign reports whether o is a struct without a name that one of another language has inside.
func (o *Object) inForeign() bool {
	if !o.inline() || o.Unit == nil {
		return false
	}
	for _, d := range o.Unit.File.Decls {
		if s, ok := d.(*syntax.StructDecl); ok && s.P <= o.Span.P && o.Span.P < s.E {
			return s.Lang != ""
		}
	}
	return false
}

// union reports whether o is a union, with a name or without it.
func (o *Object) union() bool {
	if o == nil {
		return false
	}
	switch n := o.Node.(type) {
	case *syntax.StructDecl:
		return n.Union
	case *syntax.StructLit:
		t, ok := n.Type.(*syntax.StructType)
		return ok && t.Union
	}
	return false
}

func (e *env) inline(d *syntax.StructDecl) *Object {
	if o, ok := e.w.inlines.Load(d); ok {
		return o.(*Object)
	}
	word := inlineStruct
	if d.Union {
		word = "union"
	}
	o := &Object{Kind: StructObj, Name: inlineStruct, Pkg: e.pkg, Unit: e.unit, Span: syntax.Span{P: d.P, E: d.P + int32(len(word))}, Node: d}
	o.near = append(slices.Clip(e.near), o)
	first, _ := e.w.inlines.LoadOrStore(d, o)
	return first.(*Object)
}

func isInline(t Type) bool {
	n, ok := deref(t).(*Named)
	return ok && n.Name == inlineStruct
}

// ofRuntime has the modules that can name the types behind arrays and maps.
var ofRuntime = map[string]bool{"builtin": true, "os": true, "strconv": true, "sync": true}

// wrapper returns the ? or ! that a type begins with.
func wrapper(x syntax.Expr) (syntax.Kind, bool) {
	if t, ok := x.(*syntax.TupleType); ok && len(t.Elems) == 1 { // ?(?int)
		x = t.Elems[0]
	}
	p, ok := x.(*syntax.PrefixType)
	if !ok {
		return 0, false
	}
	return p.Op, p.Op == syntax.Question || p.Op == syntax.Not
}

func (e *env) fnType(params []*syntax.Param, ret syntax.Expr) *Fn {
	f := &Fn{Ret: Void}
	for i, p := range params {
		q := Param{Mut: p.Mut, Kind: p.Kind}
		if p.Name != nil {
			q.Name = Plain(p.Name.Name)
		}
		if v, ok := p.Type.(*syntax.PrefixType); ok && v.Op == syntax.Ellipsis {
			f.Variadic = true
			if v.X != nil {
				q.Type = e.typ(v.X)
			}
		} else if i > 0 && p.Type == params[i-1].Type { // a, b int
			q.Type = f.Params[i-1].Type
		} else {
			q.Type = e.typ(p.Type)
		}
		if e.c != nil && p.Name != nil {
			t := q.Type
			if f.Variadic && t != nil {
				t = &Array{t}
			}
			e.c.def(p.Name, &Object{Kind: ParamObj, Name: q.Name, Unit: e.unit, Span: p.Name.Span, Node: p, Mut: p.Mut}, t)
		}
		f.Params = append(f.Params, q)
	}
	if ret != nil {
		if e.c != nil && e.c.heading.what == "interface" {
			e.c.heading.noAny = true
		}
		f.Ret = e.typ(ret)
	}
	return f
}

func (e *env) typeName(id *syntax.Ident, args []Type) Type {
	name := id.Name
	if t := e.given[name]; t != nil {
		return t
	}
	if slices.Contains(e.tparams, name) {
		if e.c != nil && e.c.info != nil {
			e.c.useParam(id)
		}
		return &TypeParam{name}
	}
	if b := basicType(name); b != nil {
		e.c.oldInteger(id, b)
		e.c.ofWidth(id, b)
		return b
	}
	switch name {
	case "any":
		if e.c != nil {
			e.c.ofLanguage(id)
		}
		return nil
	case "", "it", "type":
		return nil
	case "int_literal", "float_literal": // of methods that numbers have as they are written
		if e.c != nil {
			e.c.ofLanguage(id)
		}
		if name == "int_literal" {
			return IntLit
		}
		return FloatLit
	case "void":
		return Void
	case "chan":
		return &Chan{}
	case "thread":
		return &Thread{Void}
	}
	if o := e.nearby(name); o != nil {
		e.use(id, o)
		return named(o, args)
	}
	declared := e.lookup(Plain(name))
	if declared != nil && declared.Kind.IsType() {
		e.use(id, declared)
		return named(declared, args)
	}
	if looksGeneric(name) {
		if e.c != nil {
			e.c.letter(id)
		}
		return &TypeParam{name}
	}
	if name == "IClone" || name == "Drop" { // known to the compiler
		return nil
	}
	if o := e.other(e.pkg, Plain(name), names); o != nil && o.Kind.IsType() {
		e.use(id, o)
		return named(o, args)
	}
	if e.c != nil && e.c.nameOnly && e.importsType(Plain(name)) {
		return nil
	}
	if !e.elsewhere(e.pkg, Plain(name)) && (declared != nil || !e.imported(Plain(name))) {
		e.errorf(id, "unknown-type", "unknown type `"+name+"`")
	}
	return nil
}

func (e *env) typeSelector(x *syntax.Selector, args []Type) Type {
	id, ok := x.X.(*syntax.Ident)
	if !ok {
		if e.c != nil && ofTypeOf(x) {
			e.c.mute++
			t := e.c.expr(x, nil)
			e.c.mute--
			if v, ok := t.(*typeValue); ok {
				return v.T
			}
			return nil
		}
		e.variant(x)
		return nil
	}
	if e.c != nil && slices.Contains(e.tparams, id.Name) && x.Sel.Name != "" && !isCapital(x.Sel.Name[0]) { // is T.pointee_type
		if e.c.heading.what != "" && e.partOf(x) {
			e.c.errorf(x, "unknown-type", "V does not know `"+e.c.text(x)+"` here, only in the body of a function")
			return nil
		}
		if slices.Contains(typeParts, x.Sel.Name) && x.Sel.Name != "name" {
			if v, ok := e.c.expr(x, nil).(*typeValue); ok {
				return v.T
			}
		}
		return nil
	}
	m, im := e.module(Plain(id.Name))
	if m == nil {
		if x.Sel.Name == "" {
			return nil
		}
		if e.variant(x) {
			if e.c != nil && e.c.which != x {
				if e.isVariant(x) {
					e.c.variantAsType(x)
				} else if _, o := e.c.declOf(e.typ(x.X)); o != nil && (o.Kind == EnumObj || o.Kind == StructObj) {
					e.c.rule(x, Error, "unknown-type", "`"+e.c.text(x)+"` is not a type")
				}
			}
			return nil
		}
		e.errorf(id, "undefined", "undefined module `"+id.Name+"`")
		return nil
	}
	e.useModule(id, m, im)
	if x.Sel.Name == "" {
		return nil
	}
	if m.Lang != "" {
		if o := e.typeC(m.Lang, x.Sel.Name); o != nil {
			e.use(x.Sel, o)
			return named(o, args)
		}
		if o := e.lookupC(m.Lang, x.Sel.Name); o != nil { // V takes &C.name(x) for a cast in any case
			e.use(x.Sel, o)
		}
		return &Named{Mod: m.Lang, Name: x.Sel.Name, Args: args}
	}
	p := e.at(m.Key)
	if p == nil {
		return nil
	}
	o := p.Lookup(Plain(x.Sel.Name))
	if o == nil {
		o = e.other(p, Plain(x.Sel.Name), names)
	}
	if o == nil || !o.Kind.IsType() {
		if !e.elsewhere(p, Plain(x.Sel.Name)) {
			e.errorf(x.Sel, "unknown-type", "unknown type `"+id.Name+"."+x.Sel.Name+"`")
		}
		return nil
	}
	e.use(x.Sel, o) // V lets signatures name private types
	return named(o, args)
}

// variant resolves the named variant Shape.Circle, which stands for a type only
// after `is`.
func (e *env) variant(x *syntax.Selector) bool {
	if id, ok := x.X.(*syntax.Ident); ok {
		if o := e.lookup(Plain(id.Name)); e.nearby(Plain(id.Name)) == nil && (o == nil || !o.Kind.IsType()) {
			return false
		}
	}
	if e.c == nil { // only a check notes names, and what the type is can depend on this very name
		return true
	}
	t := e.typ(x.X)
	if m, f := e.static(t, x.Sel.Name, false); f == present && m.Obj != nil {
		e.use(x.Sel, m.Obj)
	} else if f == absent && e.c.namesVariants(e.w.Under(e.pkg, t)) && e.c.ruled() {
		e.errorf(x.Sel, "no-member", "`"+e.c.fmt(t)+"` has no variant `"+x.Sel.Name+"`")
	}
	return true
}

// isVariant reports whether x is a named variant.
func (e *env) isVariant(x syntax.Expr) bool {
	sel, ok := x.(*syntax.Selector)
	if !ok {
		return false
	}
	m, f := e.static(e.typ(sel.X), sel.Sel.Name, false)
	return f == present && m.Obj != nil && m.Obj.Kind == VariantObj
}

func (e *env) useModule(id *syntax.Ident, m *moduleRef, im *Import) {
	if e.c == nil || m.Lang != "" {
		return
	}
	o := &Object{Kind: ModuleObj, Name: Plain(id.Name), Import: m.Key, Magic: im == nil}
	if im != nil {
		o.Unit, o.Node = e.unit.Whole(), im.Decl
		o.Span = im.Decl.Path[len(im.Decl.Path)-1].Span
		if im.Decl.Alias != nil {
			o.Span = im.Decl.Alias.Span
		}
	}
	e.c.use(id, o)
}

// checkField reports a private field used outside its module.
func (e *env) checkField(n syntax.Node, t Type, o *Object) {
	if e.closed(t, o) {
		e.checkPub(n, o)
	}
}

// closed reports whether o is a field that only its module can use if it is private.
// Fields reached through an embedded struct, and those of interfaces, of structs without a
// name and of C and builtin structs, are open.
func (e *env) closed(t Type, o *Object) bool {
	named, ok := deref(t).(*Named)
	return ok && o.Owner != nil && o.Owner.Kind == StructObj && o.Owner.Lang == "" && !o.Owner.inline() && o.Pkg != e.w.Builtin && e.w.decl(e.pkg, named) == o.Owner
}

func (e *env) checkPub(n syntax.Node, o *Object) {
	if e.c == nil || e.sees(o) {
		return
	}
	what := map[Kind]string{FnObj: "function", MethodObj: "method", ConstObj: "constant", StructObj: "struct", FieldObj: "field",
		EnumObj: "enum", InterfaceObj: "interface", SumObj: "type", AliasObj: "type"}[o.Kind]
	if what != "" {
		name := o.Pkg.Name + "." + o.Full()
		if o.Kind == MethodObj || o.Kind == FieldObj {
			name = o.Name
		}
		e.errorf(n, "private", what+" `"+name+"` is private")
	}
}

// promotes reports whether t is a struct of the module, which opens the methods of what it
// embeds.
func (w *World) promotes(pkg *Package, t Type) bool {
	n, ok := deref(t).(*Named)
	if !ok {
		return false
	}
	d := w.decl(pkg, n)
	return d != nil && d.Kind == StructObj && d.Pkg != nil && pkg.SameModule(d.Pkg)
}

// sees reports whether the code can use a name of a module, or a field that is closed.
func (e *env) sees(o *Object) bool {
	return o.Pub || o.Lang != "" || o.Pkg == nil || e.pkg.SameModule(o.Pkg) ||
		o.Kind != FieldObj && project.IsTest(filepath.Base(e.unit.Path)) // tests see everything but private fields
}

// lookupC finds a function of C, or of the other language lang. It can be declared in any
// module that the program has, but nothing says that it must be.
func (e *env) lookupC(lang, name string) *Object { return e.findC(farKey{e.pkg, lang, name, false}) }

// typeC is lookupC for types.
func (e *env) typeC(lang, name string) *Object { return e.findC(farKey{e.pkg, lang, name, true}) }

// farKey asks for a name of another language that the modules imported by one can declare.
type farKey struct {
	from       *Package
	lang, name string
	typ        bool
}

// direct looks for something in this module, in those that the file imports and in builtin.
func (e *env) direct(find func(*Package) *Object) *Object {
	if o := find(e.pkg); o != nil {
		return o
	}
	for _, im := range e.unit.Imports {
		if p := e.w.Package(e.w.Resolve(e.unit, im.Path)); p != nil {
			if o := find(p); o != nil {
				e.usedImport(im)
				return o
			}
		}
	}
	return find(e.w.Builtin)
}

// in returns the names of p among which k is looked for.
func (k farKey) in(p *Package) map[string]*Object {
	if k.typ {
		return p.ctypes
	}
	return p.c
}

func (k farKey) find(p *Package) *Object {
	for ; p != nil; p = p.Base {
		if o := k.in(p)[k.name]; o != nil && o.speaks(k.lang) {
			return o
		}
	}
	return nil
}

// decides reports whether o, a function of C, is surely the declaration that V goes by: a program
// can have several of the same one.
func (e *env) decides(o *Object) bool {
	return !o.twin && !o.Unsure && e.direct(farKey{e.pkg, "C", o.Name, false}.find) == o
}

func (e *env) findC(k farKey) *Object {
	if o := e.direct(k.find); o != nil {
		return o
	}
	far := e.w.Keep(k, func() any {
		for _, p := range e.w.reach(e.pkg).pkgs {
			if o := k.find(p); o != nil {
				return o
			}
		}
		return (*Object)(nil) // as most constants of C
	}).(*Object)
	if far != nil {
		return far
	}
	if o := e.other(e.pkg, k.name, k.in); o != nil && o.speaks(k.lang) {
		return o
	}
	return nil
}

// reached is every module that a program has because of one of them.
type reached struct {
	pkgs  []*Package // it, and those that are imported from there on
	whole bool       // all of them were found
}

type reachKey struct{ from *Package }

// reach finds the modules in which a name of C may be declared: it needs no import.
func (w *World) reach(p *Package) *reached {
	return w.Keep(reachKey{p}, func() any {
		r := &reached{whole: true}
		done := map[string]bool{"": true}
		add := func(p *Package) {
			if p != nil && !done[p.Key] {
				done[p.Key] = true
				r.pkgs = append(r.pkgs, p)
			}
		}
		add(p)
		for i := 0; i < len(r.pkgs); i++ {
			for q := r.pkgs[i]; q != nil; q = q.Base {
				for _, u := range q.Units {
					for _, im := range u.Imports {
						at := w.Package(w.Resolve(u, im.Path))
						r.whole = r.whole && at != nil
						add(at)
					}
				}
			}
		}
		return r
	}).(*reached)
}

// numberType returns the type of the language that x names, which can be an alias of one. It
// does not read the declaration of anything else, which may depend on the number.
func (e *env) numberType(x syntax.Expr) Type {
	by := *e
	by.c = nil
	for range 20 {
		switch x.(type) {
		case *syntax.Ident, *syntax.Selector:
		default:
			return nil
		}
		n, ok := by.typ(x).(*Named)
		if !ok {
			return by.typ(x)
		}
		o := e.w.decl(by.pkg, n)
		if o == nil || o.Kind != AliasObj || o.Unsure {
			return nil
		}
		d, ok := o.Node.(*syntax.TypeDecl)
		if !ok || len(d.Variants) != 1 {
			return nil
		}
		by, x = *e.w.envOf(o), d.Variants[0]
	}
	return nil
}

// optional reports whether t is an alias of an option, which `?` does not change. It does not
// ask for what the alias is, since that may be what is being read.
func (e *env) optional(t Type) bool {
	by := *e
	by.c = nil
	for range 20 {
		n, ok := t.(*Named)
		if !ok {
			return false
		}
		o := e.w.decl(by.pkg, n)
		if o == nil || o.Kind != AliasObj {
			return false
		}
		d, ok := o.Node.(*syntax.TypeDecl)
		if !ok || len(d.Variants) != 1 {
			return false
		}
		switch x := d.Variants[0].(type) {
		case *syntax.PrefixType:
			return x.Op == syntax.Question
		case *syntax.Ident, *syntax.Selector:
			by = *e.w.envOf(o)
			t = by.typ(x)
		default:
			return false
		}
	}
	return false
}

// macro returns the type that V gives to names of C that nothing declares: that of an
// integer, but for some that it knows.
func (e *env) macro(x syntax.Expr) Type {
	if !e.macros(x) {
		return nil
	}
	if s, ok := bare(x).(*syntax.Selector); ok {
		switch s.Sel.Name {
		case "NULL", "INVALID_HANDLE_VALUE", "SIG_DFL", "SIG_ERR", "SIG_IGN":
			return Voidptr
		}
	}
	return Int
}

// macros reports whether x is made of names of C that nothing declares, which are integers
// for V.
func (e *env) macros(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Paren:
		return e.macros(x.X)
	case *syntax.Lit:
		return x.Kind == syntax.Number && !strings.Contains(x.Text, ".")
	case *syntax.Binary:
		return x.Op == syntax.Pipe && e.macros(x.X) && e.macros(x.Y)
	case *syntax.If:
		for _, b := range x.Branches {
			if len(b.Body.Stmts) != 1 {
				return false
			}
			if s, ok := b.Body.Stmts[0].(*syntax.ExprStmt); !ok || !e.macros(s.X) {
				return false
			}
		}
		return x.Branches[len(x.Branches)-1].Cond == nil
	case *syntax.Selector:
		id, ok := x.X.(*syntax.Ident)
		if !ok {
			_, field := x.X.(*syntax.Selector)
			return field && e.macros(x.X)
		}
		name := x.Sel.Name // in lower case it is a variable, which can be of any type
		return id.Name == "C" && name != strings.ToLower(name) && e.lookupC("C", name) == nil && e.w.reach(e.pkg).whole && !e.w.elsewhereC(e.pkg, name)
	}
	return false
}

// Number returns the number that an enum value stands for, which in a flag enum is a bit. If
// it has no sign, n has its bits.
func (w *World) Number(o *Object) (n int64, unsign, ok bool) {
	v := w.envOf(o).number(o)
	if n, ok = v.n, v.ok || v.big; !ok || o.Owner.HasAttr("flag") {
		return n, true, ok
	}
	d := o.Owner.Node.(*syntax.EnumDecl)
	if d.Base == nil {
		return n, false, true
	}
	kind, bits := numeric(w.envOf(o).typ(d.Base))
	if kind == unsigned && bits <= 64 {
		n = int64(uint64(n) << (64 - bits) >> (64 - bits))
	}
	return n, kind == unsigned, true
}

// enumNumbers are the numbers of the values of an enum.
type enumNumbers map[syntax.Node]enumNumber

type enumNumber struct {
	n   int64
	ok  bool
	big bool // more than what an int64 has, so only good to show
}

// enumsAsked is what is being read to tell the number of a value of an enum.
type enumsAsked struct {
	open int
	read map[*Object]enumNumbers // what is known up to now of each one
}

// number returns the number of a value of an enum. All those of an enum are read at once.
func (e *env) number(o *Object) enumNumber {
	if o.Owner == nil {
		return enumNumber{}
	}
	d, isEnum := o.Owner.Node.(*syntax.EnumDecl)
	if !isEnum {
		return enumNumber{}
	}
	if known, ok := e.w.enums.Load(o.Owner); ok {
		return known.(enumNumbers)[o.Node]
	}
	asked := e.enums
	if asked == nil {
		asked = &enumsAsked{read: map[*Object]enumNumbers{}}
	}
	all, begun := asked.read[o.Owner]
	if v, ok := all[o.Node]; ok || begun || asked.open > 50 {
		e.cut = true // the enum asks for itself, so where it is asked from may matter
		return v
	}
	all = make(enumNumbers, len(d.Fields))
	asked.read[o.Owner] = all
	flag := o.Owner.HasAttr("flag")
	in := e.w.envOf(o)
	in.numbers = make(map[string]int64, len(d.Fields))
	in.enums = asked
	asked.open++
	next := enumNumber{ok: true}
	for _, f := range d.Fields { // those of a flag are the places of their bits
		if f.Value != nil {
			next = enumNumber{}
			next.n, next.ok = in.evalInt(f.Value, 0)
			if x, isLit := f.Value.(*syntax.Lit); !next.ok && isLit {
				n, err := strconv.ParseUint(x.Text, 0, 64)
				next.n, next.big = int64(n), err == nil
			}
		}
		if all[f] = next; flag {
			all[f] = enumNumber{n: 1 << uint64(next.n), ok: next.ok && uint64(next.n) < 64}
		}
		if next.ok {
			in.numbers[Plain(f.Name.Name)] = next.n
		}
		next.n++
	}
	asked.open--
	if in.cut {
		e.cut = true
	} else {
		e.w.enums.Store(o.Owner, all)
	}
	return all[o.Node]
}

// enumAt returns the enum that x names, nil if it is not one.
func (e *env) enumAt(x syntax.Expr) *Object {
	if o := e.namedAt(x); o != nil && o.Kind == EnumObj {
		return o
	}
	return nil
}

// namedAt returns what the name x, or the name x of a module, is declared as.
func (e *env) namedAt(x syntax.Expr) *Object {
	switch x := x.(type) {
	case *syntax.Ident:
		return e.lookup(Plain(x.Name))
	case *syntax.Selector:
		if id, ok := x.X.(*syntax.Ident); ok {
			if m, _ := e.module(Plain(id.Name)); m != nil {
				if p := e.at(m.Key); p != nil {
					return p.Lookup(Plain(x.Sel.Name))
				}
			}
		}
	}
	return nil
}

// mentions records the names of x, the constant o after its type, where nothing else reads them.
func (e *env) mentions(x *syntax.Selector, o *Object) {
	at := x.X
	if i, ok := at.(*syntax.Index); ok {
		at = i.X
	}
	of := e.namedAt(at)
	switch at := at.(type) {
	case *syntax.Ident:
		if of != nil {
			e.use(at, of)
		}
	case *syntax.Selector:
		if id, ok := at.X.(*syntax.Ident); ok {
			if m, im := e.module(Plain(id.Name)); m != nil {
				e.useModule(id, m, im)
			}
		}
		if of != nil {
			e.use(at.Sel, of)
		}
	}
	e.use(x.Sel, o)
	e.checkPub(x.Sel, o)
}

// typeAt returns the type that x names, as `User`, `mod.User` and `Box[int]` do.
func (e *env) typeAt(x syntax.Expr) *Object {
	if i, ok := x.(*syntax.Index); ok { // what Box[int] holds does not matter
		x = i.X
	}
	o := e.namedAt(x)
	if id, ok := x.(*syntax.Ident); ok && e.c != nil {
		if l, _ := e.c.local(Plain(id.Name)); l != nil {
			return nil
		} else if n, ok := e.c.given[id.Name].(*Named); ok {
			o = e.w.decl(e.pkg, n)
		}
	}
	if o == nil || !o.Kind.IsType() {
		return nil
	}
	return o
}

// constantOfType returns the constant that x names after a type, as `User.max_age` and `mod.User.max_age` do.
func (e *env) constantOfType(x *syntax.Selector) *Object {
	o := e.typeAt(x.X)
	if o == nil {
		return nil
	}
	if m, f := e.static(named(o, nil), x.Sel.Name, false); f == present && m.Obj != nil && m.Obj.Kind == ConstObj {
		return m.Obj
	}
	return nil
}

// evalInt computes a constant integer, for the sizes of arrays and the values of enums.
func (e *env) evalInt(x syntax.Expr, depth int) (int64, bool) {
	if depth > 20 {
		e.cut = true
		return 0, false
	}
	constant := func(o *Object) (int64, bool) {
		if o == nil || o.Kind != ConstObj {
			return 0, false
		}
		if o.Pkg == e.w.Builtin { // they are in an `$if` of flags that nearly nobody gives
			switch o.Name {
			case "max_int":
				return math.MaxInt32, true
			case "min_int":
				return math.MinInt32, true
			}
		}
		in := e.w.envOf(o)
		in.enums, in.runes = e.enums, e.runes
		v, ok := in.evalInt(o.Node.(*syntax.ConstSpec).Value, depth+1)
		e.cut = e.cut || in.cut
		return v, ok
	}
	switch x := x.(type) {
	case *syntax.Lit:
		if x.Kind == syntax.Number {
			text := x.Text
			for len(text) > 1 && text[0] == '0' && (text[1] == '_' || '0' <= text[1] && text[1] <= '9') {
				text = text[1:] // 010 is ten
			}
			v, err := strconv.ParseInt(strings.TrimLeft(text, "_"), 0, 64)
			return v, err == nil
		}
		if x.Kind == syntax.Rune && e.runes {
			v, ok := runeOf(x.Text)
			return int64(v), ok
		}
	case *syntax.Paren:
		return e.evalInt(x.X, depth+1)
	case *syntax.EnumVal:
		v, ok := e.numbers[Plain(x.Name.Name)]
		return v, ok
	case *syntax.Unary:
		v, ok := e.evalInt(x.X, depth+1)
		switch x.Op {
		case syntax.Minus:
			return e.cutTo(x.X, -v), ok
		case syntax.Tilde:
			return e.cutTo(x.X, ^v), ok
		}
	case *syntax.If:
		for i, b := range x.Branches {
			truth := BranchTruth(x, i, e.w.Target)
			if !x.Comptime || truth == project.Maybe {
				break
			}
			if truth == project.Yes && b.Body != nil && len(b.Body.Stmts) == 1 {
				if s, ok := b.Body.Stmts[0].(*syntax.ExprStmt); ok {
					return e.evalInt(s.X, depth+1)
				}
			}
		}
	case *syntax.ComptimeCall: // $d('jobs', 4) is 4 unless a flag says something else
		if x.Name.Name == "d" && len(x.Args) == 2 {
			return e.evalInt(x.Args[1], depth+1)
		}
	case *syntax.Call: // u8(3)
		if len(x.Args) != 1 {
			return 0, false
		}
		num, bits := numeric(e.numberType(x.Fn))
		v, ok := e.evalInt(x.Args[0].X, depth+1)
		if num != signed && num != unsigned || bits > 64 {
			return 0, false
		}
		return cutTo(v, num, bits), ok
	case *syntax.Ident:
		o := e.lookup(Plain(x.Name))
		if o != nil {
			e.use(x, o)
		}
		if v, ok := constant(o); ok {
			return v, true
		}
		v, ok := e.numbers[Plain(x.Name)]
		return v, ok
	case *syntax.Selector:
		if id, ok := x.X.(*syntax.Ident); ok {
			if m, im := e.module(Plain(id.Name)); m != nil {
				e.useModule(id, m, im)
				if p := e.at(m.Key); p != nil {
					o := p.Lookup(Plain(x.Sel.Name))
					if o != nil {
						e.use(x.Sel, o)
					}
					return constant(o)
				}
			}
		}
		if o := e.constantOfType(x); o != nil {
			if e.c != nil {
				e.mentions(x, o)
			}
			return constant(o)
		}
		if o := e.enumAt(x.X); o != nil { // Color.red
			var found *Object
			for _, f := range e.w.info(o).fields {
				same := f.Node.(*syntax.EnumField).Name.Name == x.Sel.Name // it can have both type and @type
				if same || found == nil && f.Name == Plain(x.Sel.Name) {
					found = f
				}
			}
			if found != nil {
				v := e.number(found)
				return v.n, v.ok
			}
		}
	case *syntax.Binary:
		a, ok1 := e.evalInt(x.X, depth+1)
		b, ok2 := e.evalInt(x.Y, depth+1)
		if !ok1 || !ok2 {
			return 0, false
		}
		v, ok := operate(x.Op, a, b)
		return e.cutTo(x, v), ok
	}
	return 0, false
}

// operate returns what an operator of integers gives.
func operate(op syntax.Kind, a, b int64) (int64, bool) {
	switch op {
	case syntax.Plus:
		return a + b, true
	case syntax.Minus:
		return a - b, true
	case syntax.Star:
		return a * b, true
	case syntax.Power:
		if b >= 0 && b < 64 {
			n := int64(1)
			for range b {
				n *= a
			}
			return n, true
		}
	case syntax.Slash:
		if b != 0 {
			return a / b, true
		}
	case syntax.Percent:
		if b != 0 {
			return a % b, true
		}
	case syntax.Pipe:
		return a | b, true
	case syntax.Amp:
		return a & b, true
	case syntax.Caret:
		return a ^ b, true
	case syntax.Shl:
		if b >= 0 && b < 63 {
			return a << b, true
		}
	case syntax.Shr:
		if b >= 0 && b < 63 {
			return a >> b, true
		}
	}
	return 0, false
}

// cutTo leaves of v, the number of x, what the type of x holds: V goes around when that of a
// constant does not fit in it.
func (e *env) cutTo(x syntax.Expr, v int64) int64 {
	num, bits := e.width(x, 0)
	return cutTo(v, num, bits)
}

func cutTo(v int64, num numClass, bits int) int64 {
	switch cut := 64 - bits; {
	case bits == 0 || cut <= 0:
		return v
	case num == signed:
		return v << cut >> cut
	default:
		return int64(uint64(v) << cut >> cut)
	}
}

// width returns the kind of the integer x and how many bits it has, 0 if nothing tells it.
func (e *env) width(x syntax.Expr, depth int) (numClass, int) {
	if depth > 20 {
		e.cut = true
		return 0, 0
	}
	switch x := x.(type) {
	case *syntax.Paren:
		return e.width(x.X, depth+1)
	case *syntax.Unary:
		return e.width(x.X, depth+1)
	case *syntax.Binary:
		num, bits := e.width(x.X, depth+1)
		if bits == 0 && x.Op != syntax.Shl && x.Op != syntax.Shr {
			return e.width(x.Y, depth+1)
		}
		return num, bits
	case *syntax.Call:
		if len(x.Args) == 1 {
			if num, bits := numeric(e.numberType(x.Fn)); (num == signed || num == unsigned) && bits <= 64 {
				return num, bits
			}
		}
	case *syntax.Ident, *syntax.Selector:
		o := (*Object)(nil)
		if sel, ok := x.(*syntax.Selector); ok {
			o = e.constantOfType(sel)
		} else {
			o = e.namedAt(x)
		}
		if o != nil && o.Kind == ConstObj {
			in := e.w.envOf(o)
			num, bits := in.width(o.Node.(*syntax.ConstSpec).Value, depth+1)
			e.cut = e.cut || in.cut
			return num, bits
		}
	}
	return 0, 0
}

func identNames(ids []*syntax.Ident) []string {
	out := make([]string, len(ids))
	for i, id := range ids {
		out[i] = id.Name
	}
	return out
}

// TypeParams returns the names of the type parameters a declaration introduces.
func (o *Object) TypeParams() []string {
	_, ids := heading(o.Node)
	return identNames(ids)
}

// heading returns the name of a declaration and its type parameters.
func heading(n syntax.Node) (*syntax.Ident, []*syntax.Ident) {
	switch d := n.(type) {
	case *syntax.StructDecl:
		return d.Name, d.TypeParams
	case *syntax.InterfaceDecl:
		return d.Name, d.TypeParams
	case *syntax.TypeDecl:
		return d.Name, d.TypeParams
	case *syntax.FnDecl:
		return d.Name, d.TypeParams
	}
	return nil, nil
}

// receiverParams returns T for `fn (x Foo[T]) name()`.
func receiverParams(d *syntax.FnDecl) []string {
	ids := receiverIdents(d)
	if ids == nil {
		return nil
	}
	out := make([]string, len(ids))
	for i, id := range ids {
		if id != nil {
			out[i] = id.Name
		}
	}
	return out
}

// receiverIdents is receiverParams with the names as they are written, nil for what is
// another type.
func receiverIdents(d *syntax.FnDecl) []*syntax.Ident {
	args := receiverArgs(d)
	if args == nil {
		return nil
	}
	out := make([]*syntax.Ident, len(args))
	for i, a := range args {
		if id, ok := a.(*syntax.Ident); ok && basicType(id.Name) == nil {
			out[i] = id
		}
	}
	return out
}

// declaredParams is receiverIdents where V declares them: in fn (b Box[T]) get[T]() it is
// after the name of the method.
func declaredParams(d *syntax.FnDecl) []*syntax.Ident {
	out := receiverIdents(d)
	for i, id := range out {
		for _, own := range d.TypeParams {
			if id != nil && own.Name == id.Name {
				out[i] = own
			}
		}
	}
	return out
}

// ParamsOf returns the type parameters of a function where they are declared, those of its receiver
// included.
func ParamsOf(d *syntax.FnDecl) []*syntax.Ident {
	out := slices.Clone(d.TypeParams)
	for _, id := range receiverIdents(d) {
		if id != nil && !slices.ContainsFunc(out, func(o *syntax.Ident) bool { return o.Name == id.Name }) {
			out = append(out, id)
		}
	}
	return out
}

func receiverArgs(d *syntax.FnDecl) []syntax.Expr {
	if d.Receiver == nil {
		return nil
	}
	t := d.Receiver.Type
	for {
		p, ok := t.(*syntax.PrefixType)
		if !ok {
			break
		}
		t = p.X
	}
	if x, ok := t.(*syntax.Index); ok {
		return x.Args
	}
	return nil
}

// innerParams returns K and V for `fn (x Foo[map[K]V]) name()`. There a parameter is known
// by its name, of one letter.
func innerParams(d *syntax.FnDecl) (out []*syntax.Ident) {
	for _, a := range receiverArgs(d) {
		if _, whole := a.(*syntax.Ident); whole {
			continue
		}
		syntax.Walk(a, func(n syntax.Node) bool {
			if id, ok := n.(*syntax.Ident); ok && len(id.Name) == 1 && 'A' <= id.Name[0] && id.Name[0] <= 'Z' &&
				!slices.ContainsFunc(out, func(o *syntax.Ident) bool { return o.Name == id.Name }) {
				out = append(out, id)
			}
			_, member := n.(*syntax.Selector) // of C or of a module
			return !member
		})
	}
	return out
}

// fnEnv is the environment of a function: its type parameters are in scope.
func (e *env) fnEnv(d *syntax.FnDecl) *env {
	f := *e
	f.tparams = slices.Concat(e.tparams, identNames(d.TypeParams), receiverParams(d), identNames(innerParams(d)))
	if d.Static != nil {
		if o := e.pkg.Lookup(d.Static.Name); o != nil {
			f.tparams = append(f.tparams, o.TypeParams()...)
		}
	}
	if e.given != nil {
		f.tparams = slices.DeleteFunc(f.tparams, func(p string) bool { return e.given[p] != nil })
	}
	return &f
}

// Signature returns the type of a function or method.
func (w *World) Signature(o *Object) *Fn {
	if f, ok := w.sigs.Load(o); ok {
		return f.(*Fn)
	}
	d, ok := o.Node.(*syntax.FnDecl)
	if !ok {
		return nil
	}
	e := w.envOf(o)
	if o.Owner != nil { // interface method
		e.tparams = o.Owner.TypeParams()
	}
	f := e.fnEnv(d).fnType(d.Params, d.Ret)
	w.sigs.Store(o, f)
	return f
}

// TypeOf returns the type of an object, nil if it is not known.
func (w *World) TypeOf(o *Object) Type { return w.typeOf(o, nil) }

// asking is what is being typed to tell the type of a constant.
type asking struct {
	open []*Object
	none map[*Object]bool // of these nothing came out, which is not remembered for others
}

func (w *World) typeOf(o *Object, busy *asking) Type {
	switch o.Kind {
	case FnObj, MethodObj:
		if f := w.Signature(o); f != nil {
			return f
		}
		return nil
	case ConstObj, GlobalObj:
		if t, ok := w.values.Load(o); ok {
			t, _ := t.(*typeValue)
			return t.T
		}
		if busy == nil {
			busy = &asking{}
		}
		if busy.none[o] || slices.Contains(busy.open, o) || len(busy.open) > 50 {
			return nil
		}
		busy.open = append(busy.open, o)
		t := w.valueType(o, busy)
		if o.Unsure && o.twin && t != nil && !w.everywhere(o, t, busy) {
			t = nil
		}
		busy.open = busy.open[:len(busy.open)-1]
		if len(busy.open) == 0 || t != nil {
			w.values.Store(o, &typeValue{t})
		} else {
			if busy.none == nil {
				busy.none = map[*Object]bool{}
			}
			busy.none[o] = true
		}
		return t
	case StructObj, InterfaceObj, EnumObj, SumObj, AliasObj:
		return named(o, nil)
	}
	return o.Type
}

// valueType is the type that the declaration o of a constant or a global gives.
func (w *World) valueType(o *Object, busy *asking) Type {
	e := w.envOf(o)
	e.busy = busy
	var t Type
	switch d := o.Node.(type) {
	case *syntax.ConstSpec:
		if d.Type != nil {
			t = e.typ(d.Type)
		} else if d.Value != nil {
			t = e.quiet().expr(d.Value, nil)
			if t == nil {
				t = e.macro(d.Value)
			}
		}
	case *syntax.GlobalSpec:
		if d.Type != nil {
			t = e.typ(d.Type)
		} else if d.Value != nil {
			t = settle(e.quiet().expr(d.Value, nil))
		}
	}
	if _, isType := t.(*typeValue); isType {
		return nil
	}
	return t
}

// everywhere reports whether o has type t whatever the flags are that say which of its
// declarations counts.
func (w *World) everywhere(o *Object, t Type, busy *asking) bool {
	all := append([]*Object{o.Pkg.names[o.Name]}, o.Pkg.again...)
	if of := o.Of(); of != "" {
		all = append([]*Object{o.Pkg.statics[methodKey{of, o.Name}]}, o.Pkg.further(o)...)
	}
	for _, x := range all {
		if x != nil && x.Name == o.Name && x.Lang == o.Lang && x != o {
			if u := w.valueType(x, busy); u == nil || !identical(settle(t), settle(u)) {
				return false
			}
		}
	}
	return true
}

// decl returns the declaration of a named type, nil if it is not known.
func (w *World) decl(from *Package, n *Named) *Object {
	if n.local != nil {
		return n.local
	}
	p := w.from(from, n.Pkg)
	if p == nil {
		return nil
	}
	if n.foreign() {
		if o := p.typeC(n.Name); o != nil {
			return o
		}
	} else if o := p.Lookup(n.Name); o != nil && o.Kind.IsType() {
		return o
	}
	for _, h := range w.hidden(p) { // for another platform
		o := h.names[n.Name]
		if n.foreign() {
			o = h.ctypes[n.Name]
		}
		if o != nil && o.Kind.IsType() {
			return o
		}
	}
	return nil
}

// typeInfo is what the declaration of a type says, with its types resolved.
type typeInfo struct {
	fields   []*Object
	embeds   []Type
	methods  []*Object    // of an interface
	variants []Type       // of a sum type without names for them; the target of an alias
	names    []*Object    // the variants of a sum type that names them
	payloads []Type       // what each of names holds, Void if nothing
	requires atomic.Int32 // see checker.requires
	refers   atomic.Int32 // of a struct: 2 if a reference in it has no value, 1 if none, 0 if it is not known yet
}

func (w *World) info(o *Object) *typeInfo {
	if i, ok := w.infos.Load(o); ok {
		return i.(*typeInfo)
	}
	e := w.envOf(o)
	e.tparams = o.TypeParams()
	in := &typeInfo{}
	field := func(f *syntax.Field) {
		if f.Name == nil {
			t := e.typ(f.Type)
			in.embeds = append(in.embeds, t)
			return
		}
		if isShared(f.Type) || holdsShared(f.Type) {
			w.shares.Store(true)
		}
		in.fields = append(in.fields, &Object{Kind: FieldObj, Name: Plain(f.Name.Name), Pkg: o.Pkg, Unit: o.Unit,
			Span: f.Name.Span, Node: f, Owner: o, Pub: f.Pub, Mut: f.Mut, Type: e.typ(f.Type)})
	}
	switch d := o.Node.(type) {
	case *syntax.StructDecl:
		for _, f := range d.Fields {
			field(f)
		}
	case *syntax.InterfaceDecl:
		for _, f := range d.Fields {
			field(f)
		}
		for _, x := range d.Embeds {
			in.embeds = append(in.embeds, e.typ(x))
		}
		for _, m := range d.Methods {
			in.methods = append(in.methods, &Object{Kind: MethodObj, Name: Plain(m.Name.Name), Pkg: o.Pkg, Unit: o.Unit,
				Span: m.Name.Span, Node: m, Owner: o, Pub: true, Mut: m.Mut})
		}
	case *syntax.EnumDecl:
		for _, f := range d.Fields {
			in.fields = append(in.fields, &Object{Kind: EnumValueObj, Name: Plain(f.Name.Name), Pkg: o.Pkg, Unit: o.Unit,
				Span: f.Name.Span, Node: f, Owner: o, Pub: true, Type: named(o, nil)})
		}
	case *syntax.TypeDecl:
		if d.Named() {
			for _, v := range d.Variants {
				var payload Type = Void
				id, _ := v.(*syntax.Ident)
				if call, ok := v.(*syntax.Call); ok {
					id, _ = call.Fn.(*syntax.Ident)
					payload = nil
					if len(call.Args) == 1 {
						payload = e.typ(call.Args[0].X)
					}
				}
				if id == nil {
					continue
				}
				in.payloads = append(in.payloads, payload)
				in.names = append(in.names, &Object{Kind: VariantObj, Name: Plain(id.Name), Pkg: o.Pkg, Unit: o.Unit,
					Span: id.Span, Node: v, Owner: o, Pub: true, Type: payload})
			}
			break
		}
		for _, v := range d.Variants {
			in.variants = append(in.variants, e.typ(v))
		}
	}
	first, _ := w.infos.LoadOrStore(o, in) // others may be asking too, and a field is one object for all
	return first.(*typeInfo)
}

// typeArgs maps the type parameters of a declaration to the arguments of n.
func typeArgs(params []string, args []Type) map[string]Type {
	if len(params) == 0 {
		return nil
	}
	m := make(map[string]Type, len(params))
	for i, p := range params {
		if i < len(args) {
			m[p] = args[i]
		} else {
			m[p] = nil
		}
	}
	return m
}

// shownArgs returns the arguments of a type with parameters where one that is not known has
// the name of its parameter, as the declaration has it.
func shownArgs(params []string, args []Type) []Type {
	out := make([]Type, len(params))
	for i, p := range params {
		if i < len(args) && args[i] != nil {
			out[i] = args[i]
		} else {
			out[i] = &TypeParam{p}
		}
	}
	return out
}

// maxLevels is how far the types inside of a type are followed: one can name itself, as in
// type List = []List.
const maxLevels = 20

// Under resolves aliases. The result is unknown when a declaration is missing.
func (w *World) Under(from *Package, t Type) Type {
	for range maxLevels {
		n, ok := t.(*Named)
		if !ok {
			return t
		}
		o := w.decl(from, n)
		if o == nil {
			if n.foreign() {
				return t
			}
			return nil
		}
		if o.Kind != AliasObj {
			return t
		}
		if o.Unsure {
			return nil
		}
		v := w.info(o).variants
		if len(v) != 1 {
			return nil
		}
		t = subst(v[0], typeArgs(o.TypeParams(), n.Args))
	}
	return nil
}

// unaliased takes one alias away from t, as V does with what a pointer has at an index.
func (w *World) unaliased(from *Package, t Type) Type {
	n, ok := t.(*Named)
	if !ok {
		return t
	}
	o := w.decl(from, n)
	if o == nil || o.Kind != AliasObj || o.Unsure || len(w.info(o).variants) != 1 {
		return t
	}
	return subst(w.info(o).variants[0], typeArgs(o.TypeParams(), n.Args))
}

// hasAttr looks for the plain attribute called name, as in @[name] or
// @[other: 'x'; name].
func hasAttr(attrs []*syntax.Attr, src, name string) bool {
	_, ok := attrAfter(attrs, src, name)
	return ok
}

// attrAfter returns what follows the name of an attribute, if it is there.
func attrAfter(attrs []*syntax.Attr, src, name string) (rest string, ok bool) {
	for _, a := range attrs {
		text := a.Text(src)
		var quote byte
		first := false // at the beginning of an attribute
		for i := 0; i < len(text); i++ {
			switch b := text[i]; {
			case quote != 0:
				switch b {
				case '\\':
					i++
				case quote:
					quote = 0
				}
			case b == '\'' || b == '"':
				quote, first = b, false
			case b == '[' || b == ';' || b == ',':
				first = true
			case isWord(b):
				j := i
				for j < len(text) && isWord(text[j]) {
					j++
				}
				if first && text[i:j] == name {
					return text[j:], true
				}
				first = false
				i = j - 1
			}
		}
	}
	return "", false
}

func isWord(c byte) bool {
	return c == '_' || c >= '0' && c <= '9' || c|0x20 >= 'a' && c|0x20 <= 'z'
}

// Allocates reports whether V lets the function d take memory: it does not with @[noalloc].
func Allocates(d *syntax.FnDecl, src string) bool { return !hasAttr(d.Attrs, src, "noalloc") }

// IsUnsafe reports whether the function is `@[unsafe]`.
func IsUnsafe(d *syntax.FnDecl, src string) bool { return hasAttr(d.Attrs, src, "unsafe") }

// NeverReturns reports whether the function is `@[noreturn]`.
func NeverReturns(d *syntax.FnDecl, src string) bool { return hasAttr(d.Attrs, src, "noreturn") }

// Attrs returns the attributes of a declaration.
func (o *Object) Attrs() []*syntax.Attr {
	switch d := o.Node.(type) {
	case *syntax.FnDecl:
		return d.Attrs
	case *syntax.StructDecl:
		return d.Attrs
	case *syntax.InterfaceDecl:
		return d.Attrs
	case *syntax.EnumDecl:
		return d.Attrs
	case *syntax.TypeDecl:
		return d.Attrs
	case *syntax.ConstSpec:
		return d.Attrs
	case *syntax.Field:
		return d.Attrs
	case *syntax.EnumField:
		return d.Attrs
	}
	return nil
}

// HasAttr reports whether the declaration carries an attribute.
func (o *Object) HasAttr(name string) bool {
	return o.Unit != nil && hasAttr(o.Attrs(), o.Unit.File.Src, name)
}
