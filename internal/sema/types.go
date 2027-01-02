// Package sema gives meaning to V syntax: it resolves names, infers types and
// finds mistakes.
//
// Two rules hold everywhere. A nil Type means "not known", and nothing is ever
// reported about code that involves one: the server prefers silence to a wrong
// claim. And a named type is identified by the package that declares it and its
// name, never by pointer, so types stay valid while packages are rebuilt.
package sema

import (
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Type is the type of an expression. A nil Type is unknown.
type Type interface{ isType() }

type (
	// Basic is a type built into the language. Compare Basics by pointer.
	Basic struct {
		Name string
		num  numClass
		bits int
	}
	// Named is a declared type. Pkg is the key of its package.
	Named struct {
		Pkg, Mod, Name string
		Args           []Type
		local          *Object // set for a type declared inside a function
		size           int     // see weigh; 0 without arguments
	}
	Pointer struct{ Elem Type }
	Option  struct{ Elem Type } // Elem is Void for a bare ?
	Result  struct{ Elem Type } // Elem is Void for a bare !
	Array   struct{ Elem Type }
	Fixed   struct {
		Elem Type
		Len  int64  // -1 when it could not be computed
		By   *Named // the enum whose values are the indexes, or nil

		Packed bool // [8]u7{packed: true}, whose elements share their bytes: it is no [8]u7
	}
	Map  struct{ Key, Val Type }
	Chan struct {
		Elem Type
		Mut  bool // chan mut T, whose Elem is a &T that whoever takes it can change
	}
	Thread struct{ Elem Type }
	Fn     struct {
		Params   []Param
		Ret      Type
		Variadic bool // the last parameter takes any number of values
		by       *Fn  // what V compares others with, if it is not f
		shown    func() *Fn
	}
	Param struct {
		Name string
		Type Type
		Mut  bool
		Kind syntax.Kind // KwShared, KwAtomic or 0
	}
	Tuple     struct{ Elems []Type }
	TypeParam struct{ Name string }

	// typeValue is what the name of a type denotes where a value is expected.
	typeValue struct{ T Type }
	// moduleRef is what the name of a module denotes. Key is "" when the module
	// was not found.
	moduleRef struct {
		Key  string
		Lang string // "C" or "JS"
	}
)

func (*Basic) isType()     {}
func (*Named) isType()     {}
func (*Pointer) isType()   {}
func (*Option) isType()    {}
func (*Result) isType()    {}
func (*Array) isType()     {}
func (*Fixed) isType()     {}
func (*Map) isType()       {}
func (*Chan) isType()      {}
func (*Thread) isType()    {}
func (*Fn) isType()        {}
func (*Tuple) isType()     {}
func (*TypeParam) isType() {}
func (*typeValue) isType() {}
func (*moduleRef) isType() {}

var basics = map[string]*Basic{}

func basic(name string, num numClass, bits int) *Basic {
	b := &Basic{name, num, bits}
	basics[name] = b
	return b
}

// integers holds the types such as u24 that are named by their width.
var integers sync.Map // string -> *Basic

// basicType returns the built-in type with the given name.
func basicType(name string) *Basic {
	if b := basics[name]; b != nil {
		return b
	}
	bits := syntax.IntegerBits(name)
	if bits == 0 {
		return nil
	}
	num := signed
	if name[0] == 'u' {
		num = unsigned
	}
	b, _ := integers.LoadOrStore(name, &Basic{name, num, bits})
	return b.(*Basic)
}

var (
	Bool     = basic("bool", notNumber, 0)
	String   = basic("string", notNumber, 0)
	Rune     = basic("rune", unsigned, 32)
	Char     = basic("char", unsigned, 8)
	U8       = basic("u8", unsigned, 8)
	U16      = basic("u16", unsigned, 16)
	U32      = basic("u32", unsigned, 32)
	U64      = basic("u64", unsigned, 64)
	U128     = basic("u128", unsigned, 128)
	Uint     = basic("uint", unsigned, 64)
	Usize    = basic("usize", unsigned, 64)
	I8       = basic("i8", signed, 8)
	I16      = basic("i16", signed, 16)
	I32      = basic("i32", signed, 32)
	Int      = basic("int", signed, 64)
	I64      = basic("i64", signed, 64)
	I128     = basic("i128", signed, 128)
	Isize    = basic("isize", signed, 64)
	F32      = basic("f32", float, 32)
	F64      = basic("f64", float, 64)
	Voidptr  = basic("voidptr", notNumber, 0)
	Byteptr  = basic("byteptr", notNumber, 0)
	Charptr  = basic("charptr", notNumber, 0)
	Void     = &Basic{Name: "void"}
	Nil      = &Basic{Name: "voidptr"} // what `nil` gives to a variable
	None     = &Basic{Name: "none"}
	IntLit   = &Basic{"int literal", signed, 0}
	FloatLit = &Basic{"float literal", float, 0}
)

func init() {
	basics["byte"] = U8
}

// IsBasic reports whether name is that of a type of the language, which V does not take for
// anything else.
func IsBasic(name string) bool { return basicType(name) != nil || name == "map" || name == "thread" }

// BasicNames lists the names of the built-in types.
func BasicNames() []string {
	var out []string
	for n := range basics {
		out = append(out, n)
	}
	slices.Sort(out)
	return out
}

type numClass uint8

const (
	notNumber numClass = iota
	signed
	unsigned
	float
)

// ofWidth reports whether b is an integer such as u24, which only has its name to tell how many bits it has. It is not so for
// u8 and the others that processors have.
func (b *Basic) ofWidth() bool {
	return b.num != notNumber && basics[b.Name] == nil && b != IntLit && b != FloatLit
}

// packed reports whether b is an integer that C does not have: V keeps it in bytes, and what it writes for an operation with a
// decimal number does not compile.
func packed(t Type) bool {
	b, ok := t.(*Basic)
	if !ok || !b.ofWidth() {
		return false
	}
	switch (b.bits + 7) / 8 {
	case 1, 2, 4, 8:
		return false
	}
	return true
}

// tooWide reports whether a, which has more than 64 bits, is beside a b that is a decimal number, or the other way round: V converts
// neither of them, and C cannot.
func (e *env) tooWide(a, b Type) bool {
	a, b = e.under(a), e.under(b)
	if isFloat(a) {
		a, b = b, a
	}
	n, ok := a.(*Basic)
	return ok && n.ofWidth() && n.bits > 64 && isFloat(b)
}

// misreads reports whether V takes the bytes of an integer of type t for those of the decimal number in a list: what it holds
// then is another one. wide tells that it only does so with what is wider than 64 bits.
func (e *env) misreads(elem, t Type, wide bool) bool {
	n, ok := e.under(t).(*Basic)
	return ok && n.ofWidth() && n.bits != 128 && (!wide || n.bits > 64) && isFloat(e.under(elem))
}

// numeric classifies a basic number and gives its width in bits.
func numeric(t Type) (numClass, int) {
	if b, ok := t.(*Basic); ok {
		return b.num, b.bits
	}
	return notNumber, 0
}

func isNumber(t Type) bool { c, _ := numeric(t); return c != notNumber }
func isFloat(t Type) bool  { c, _ := numeric(t); return c == float }

// settle turns the type of a literal into the type a variable gets from it.
func settle(t Type) Type {
	switch t {
	case IntLit:
		return Int
	case FloatLit:
		return F64
	}
	return t
}

func isVoid(t Type) bool { return t == Void }

// deref removes every pointer level.
func deref(t Type) Type {
	for {
		p, ok := t.(*Pointer)
		if !ok {
			return t
		}
		t = p.Elem
	}
}

// withOption is ?T, which with an option for T is that option.
func withOption(t Type) Type {
	if isOption(t) {
		return t
	}
	return &Option{t}
}

// unwrap returns the value an option or result holds.
func unwrap(t Type) (Type, bool) {
	switch t := t.(type) {
	case *Option:
		return t.Elem, true
	case *Result:
		return t.Elem, true
	}
	return t, false
}

// known reports whether no part of t is unknown or generic.
func known(t Type) bool { return Known(t) }

// Known reports whether no part of t is unknown, nor a type parameter that is not one of params.
func Known(t Type, params ...string) bool {
	switch t := t.(type) {
	case nil, *typeValue, *moduleRef:
		return false
	case *TypeParam:
		return slices.Contains(params, t.Name)
	case *Named:
		return allKnown(t.Args, params)
	case *Pointer:
		return Known(t.Elem, params...)
	case *Option:
		return Known(t.Elem, params...)
	case *Result:
		return Known(t.Elem, params...)
	case *Array:
		return Known(t.Elem, params...)
	case *Fixed:
		return Known(t.Elem, params...) && t.Len >= 0
	case *Map:
		return Known(t.Key, params...) && Known(t.Val, params...)
	case *Chan:
		return Known(t.Elem, params...)
	case *Thread:
		return Known(t.Elem, params...)
	case *Tuple:
		return allKnown(t.Elems, params)
	case *Fn:
		for _, p := range t.Params {
			if !Known(p.Type, params...) {
				return false
			}
		}
		return Known(t.Ret, params...)
	}
	return true
}

func allKnown(ts []Type, params []string) bool {
	return !slices.ContainsFunc(ts, func(t Type) bool { return !Known(t, params...) })
}

// has reports whether f holds for t or for a type that it is made of.
func has(t Type, f func(Type) bool) bool {
	if t == nil || f(t) {
		return t != nil
	}
	in := func(t Type) bool { return has(t, f) }
	switch t := t.(type) {
	case *Named:
		return slices.ContainsFunc(t.Args, in)
	case *Pointer:
		return in(t.Elem)
	case *Option:
		return in(t.Elem)
	case *Result:
		return in(t.Elem)
	case *Array:
		return in(t.Elem)
	case *Fixed:
		return in(t.Elem)
	case *Map:
		return in(t.Key) || in(t.Val)
	case *Chan:
		return in(t.Elem)
	case *Thread:
		return in(t.Elem)
	case *Tuple:
		return slices.ContainsFunc(t.Elems, in)
	case *Fn:
		return in(t.Ret) || slices.ContainsFunc(t.Params, func(p Param) bool { return in(p.Type) })
	case *typeValue:
		return in(t.T)
	}
	return false
}

// identical reports whether two types are the same. Unknown parts match anything.
func identical(a, b Type) bool {
	if a == nil || b == nil || a == b {
		return true
	}
	switch a := a.(type) {
	case *TypeParam:
		return true
	case *Named:
		b, ok := b.(*Named)
		if ok && (a.Name == inlineStruct || b.Name == inlineStruct) {
			return a.Name == b.Name || a.foreign() || b.foreign()
		}
		if !ok || a.Name != b.Name || a.local != b.local || a.foreign() != b.foreign() || !a.foreign() && !samePackage(a.Pkg, b.Pkg) {
			return false
		}
		return len(a.Args) != len(b.Args) || identicalAll(a.Args, b.Args)
	case *Pointer:
		b, ok := b.(*Pointer)
		return ok && identical(a.Elem, b.Elem)
	case *Option:
		b, ok := b.(*Option)
		return ok && identical(a.Elem, b.Elem)
	case *Result:
		b, ok := b.(*Result)
		return ok && identical(a.Elem, b.Elem)
	case *Array:
		b, ok := b.(*Array)
		return ok && identical(a.Elem, b.Elem)
	case *Fixed:
		b, ok := b.(*Fixed)
		return ok && a.Packed == b.Packed && identical(a.Elem, b.Elem) && (a.Len == b.Len || a.Len < 0 || b.Len < 0)
	case *Map:
		b, ok := b.(*Map)
		return ok && identical(a.Key, b.Key) && identical(a.Val, b.Val)
	case *Chan:
		b, ok := b.(*Chan)
		return ok && identical(a.Elem, b.Elem)
	case *Thread:
		b, ok := b.(*Thread)
		return ok && identical(a.Elem, b.Elem)
	case *Tuple:
		b, ok := b.(*Tuple)
		return ok && len(a.Elems) == len(b.Elems) && identicalAll(a.Elems, b.Elems)
	case *Fn:
		b, ok := b.(*Fn)
		if !ok || len(a.Params) != len(b.Params) || a.Variadic != b.Variadic || !identical(a.Ret, b.Ret) {
			return false
		}
		for i, p := range a.Params {
			if !identical(p.Type, b.Params[i].Type) || p.Mut != b.Params[i].Mut || (p.Kind == syntax.KwShared) != (b.Params[i].Kind == syntax.KwShared) {
				return false
			}
		}
		return true
	}
	_, generic := b.(*TypeParam)
	return generic
}

// foreign reports whether the type is of C or JS, where modules do not count.
func (n *Named) foreign() bool { return n.Mod == "C" || n.Mod == "JS" }

// samePackage reports whether two keys stand for the same module: a program or
// test, whose key is a file, is one with the module it is in.
func samePackage(a, b string) bool {
	return a == b || filepath.Ext(a) == ".v" && project.Within(a, b) || filepath.Ext(b) == ".v" && project.Within(b, a)
}

func identicalAll(a, b []Type) bool {
	for i := range a {
		if !identical(a[i], b[i]) {
			return false
		}
	}
	return true
}

// subst replaces type parameters. A parameter mapped to nil becomes unknown.
func subst(t Type, m map[string]Type) Type {
	if len(m) == 0 {
		return t
	}
	switch t := t.(type) {
	case *TypeParam:
		if r, ok := m[t.Name]; ok {
			return r
		}
	case *Named:
		if len(t.Args) > 0 {
			n := t.with(substAll(t.Args, m))
			if n.size > maxWeight {
				return nil
			}
			return n
		}
	case *Pointer:
		return &Pointer{subst(t.Elem, m)}
	case *Option:
		return withOption(subst(t.Elem, m))
	case *Result:
		return &Result{subst(t.Elem, m)}
	case *Array:
		return &Array{subst(t.Elem, m)}
	case *Fixed:
		return &Fixed{subst(t.Elem, m), t.Len, t.By, t.Packed}
	case *Map:
		return &Map{subst(t.Key, m), subst(t.Val, m)}
	case *Chan:
		return &Chan{subst(t.Elem, m), t.Mut}
	case *Thread:
		return &Thread{subst(t.Elem, m)}
	case *Tuple:
		return &Tuple{substAll(t.Elems, m)}
	case *Fn:
		f := &Fn{Ret: subst(t.Ret, m), Variadic: t.Variadic, Params: slices.Clone(t.Params)}
		for i := range f.Params {
			f.Params[i].Type = subst(f.Params[i].Type, m)
		}
		return f
	}
	return t
}

// maxWeight bounds the size of a type. A generic type that contains itself with
// ever bigger arguments would double it at each step.
const maxWeight = 1000

// weigh stores how many types the arguments of n are made of.
func (n *Named) weigh() *Named {
	n.size = 0
	for _, a := range n.Args {
		n.size += weight(a)
	}
	return n
}

func weight(t Type) int {
	sum := 1
	switch t := t.(type) {
	case *Named:
		sum += t.size
	case *Pointer:
		sum += weight(t.Elem)
	case *Option:
		sum += weight(t.Elem)
	case *Result:
		sum += weight(t.Elem)
	case *Array:
		sum += weight(t.Elem)
	case *Fixed:
		sum += weight(t.Elem)
	case *Map:
		sum += weight(t.Key) + weight(t.Val)
	case *Chan:
		sum += weight(t.Elem)
	case *Thread:
		sum += weight(t.Elem)
	case *Tuple:
		for _, e := range t.Elems {
			sum += weight(e)
		}
	case *Fn:
		sum += weight(t.Ret)
		for _, p := range t.Params {
			sum += weight(p.Type)
		}
	}
	return sum
}

// with returns the type with other type arguments.
func (n *Named) with(args []Type) *Named {
	c := *n
	c.Args = args
	return c.weigh()
}

func substAll(ts []Type, m map[string]Type) []Type {
	out := make([]Type, len(ts))
	for i, t := range ts {
		out[i] = subst(t, m)
	}
	return out
}

// unify learns type arguments in m by matching a parameter type with the type of
// what is passed.
func unify(param, arg Type, m map[string]Type) {
	if arg == nil {
		return
	}
	switch p := param.(type) {
	case *TypeParam:
		// A literal takes the type of the other arguments.
		if old := m[p.Name]; old == nil || old == IntLit && isNumber(arg) || old == FloatLit && isFloat(arg) {
			m[p.Name] = arg
		}
	case *Named:
		if a, ok := deref(arg).(*Named); ok && a.Name == p.Name && samePackage(a.Pkg, p.Pkg) && len(a.Args) == len(p.Args) {
			for i := range p.Args {
				unify(p.Args[i], a.Args[i], m)
			}
		}
	case *Pointer:
		if a, ok := arg.(*Pointer); ok {
			unify(p.Elem, a.Elem, m)
		} else {
			unify(p.Elem, arg, m)
		}
	case *Option:
		e, _ := unwrap(arg)
		unify(p.Elem, e, m)
	case *Result:
		e, _ := unwrap(arg)
		unify(p.Elem, e, m)
	case *Array:
		switch a := deref(arg).(type) {
		case *Array:
			unify(p.Elem, a.Elem, m)
		case *Fixed:
			unify(p.Elem, a.Elem, m)
		}
	case *Fixed:
		if a, ok := deref(arg).(*Fixed); ok {
			unify(p.Elem, a.Elem, m)
		}
	case *Map:
		if a, ok := deref(arg).(*Map); ok {
			unify(p.Key, a.Key, m)
			unify(p.Val, a.Val, m)
		}
	case *Chan:
		if a, ok := arg.(*Chan); ok {
			unify(p.Elem, a.Elem, m)
		}
	case *Thread:
		if a, ok := arg.(*Thread); ok {
			unify(p.Elem, a.Elem, m)
		}
	case *Tuple:
		if a, ok := arg.(*Tuple); ok && len(a.Elems) == len(p.Elems) {
			for i := range p.Elems {
				unify(p.Elems[i], a.Elems[i], m)
			}
		}
	case *Fn:
		if a, ok := arg.(*Fn); ok && len(a.Params) == len(p.Params) {
			for i := range p.Params {
				unify(p.Params[i].Type, a.Params[i].Type, m)
			}
			unify(p.Ret, a.Ret, m)
		}
	}
}

// Shown is the signature to write for f. The methods that arrays have are declared over
// untyped memory, and take more than what theirs can say.
func (f *Fn) Shown() *Fn {
	if f.shown != nil {
		return f.shown()
	}
	return f
}

// Speller is code that writes types.
type Speller interface {
	// Module returns the name by which the code calls the module of t, "" if it needs none.
	Module(t *Named) string
}

// Format spells t as code of the package from writes it.
func Format(t Type, from *Package) string { return Spell(t, from) }

// Spell is Format for code that may have its own names for the modules.
func Spell(t Type, by Speller) string {
	var b strings.Builder
	format(&b, t, by)
	return b.String()
}

// Module returns what the module of t is called in the package, if each keeps its own name.
func (p *Package) Module(t *Named) string {
	if t.Mod != "builtin" && (t.Mod == "C" || t.Mod == "JS" || !p.has(t.Pkg)) {
		return t.Mod
	}
	return ""
}

func format(b *strings.Builder, t Type, from Speller) {
	switch t := t.(type) {
	case nil:
		b.WriteString("unknown")
	case *Basic:
		if t != Void {
			b.WriteString(t.Name)
		}
	case *Named:
		if t.Name != inlineStruct {
			if m := from.Module(t); m != "" {
				b.WriteString(m)
				b.WriteByte('.')
			}
		}
		if t.Name == inlineStruct && t.local.union() {
			b.WriteString("union")
			break
		}
		b.WriteString(t.Name)
		if len(t.Args) > 0 {
			b.WriteByte('[')
			formatList(b, t.Args, from)
			b.WriteByte(']')
		}
	case *Pointer:
		b.WriteByte('&')
		format(b, t.Elem, from)
	case *Option:
		b.WriteByte('?')
		format(b, t.Elem, from)
	case *Result:
		b.WriteByte('!')
		format(b, t.Elem, from)
	case *Array:
		b.WriteString("[]")
		format(b, t.Elem, from)
	case *Fixed:
		b.WriteByte('[')
		if t.By != nil {
			format(b, t.By, from)
		} else if t.Len >= 0 {
			b.WriteString(strconv.FormatInt(t.Len, 10))
		} else {
			b.WriteString("..")
		}
		b.WriteByte(']')
		format(b, t.Elem, from)
		if t.Packed {
			b.WriteString("{packed: true}")
		}
	case *Map:
		b.WriteString("map[")
		format(b, t.Key, from)
		b.WriteByte(']')
		format(b, t.Val, from)
	case *Chan:
		b.WriteString("chan")
		if p, ok := t.Elem.(*Pointer); ok && t.Mut {
			b.WriteString(" mut ")
			format(b, p.Elem, from)
		} else if t.Elem != nil {
			b.WriteByte(' ')
			format(b, t.Elem, from)
		}
	case *Thread:
		b.WriteString("thread")
		if t.Elem != Void {
			b.WriteByte(' ')
			format(b, t.Elem, from)
		}
	case *Tuple:
		b.WriteByte('(')
		formatList(b, t.Elems, from)
		b.WriteByte(')')
	case *Fn:
		b.WriteString("fn ")
		formatSignature(b, t, from)
	case *TypeParam:
		b.WriteString(t.Name)
	case *typeValue:
		format(b, t.T, from)
	case *moduleRef:
		b.WriteString("module")
	}
}

func formatList(b *strings.Builder, ts []Type, from Speller) {
	for i, t := range ts {
		if i > 0 {
			b.WriteString(", ")
		}
		format(b, t, from)
	}
}

func formatSignature(b *strings.Builder, f *Fn, from Speller) {
	f = f.Shown()
	b.WriteByte('(')
	for i := range f.Params {
		if i > 0 {
			b.WriteString(", ")
		}
		f.param(b, i, from)
	}
	b.WriteByte(')')
	if f.Ret != Void {
		b.WriteByte(' ')
		format(b, f.Ret, from)
	}
}

// Prefix is the word that a parameter is written with, and what is given for it.
func (p *Param) Prefix() string {
	switch {
	case p.Kind != 0:
		return p.Kind.String() + " "
	case p.Mut:
		return "mut "
	}
	return ""
}

// ParamString spells the i-th parameter.
func (f *Fn) ParamString(i int, from *Package) string {
	var b strings.Builder
	f.param(&b, i, from)
	return b.String()
}

func (f *Fn) param(b *strings.Builder, i int, from Speller) {
	p := f.Params[i]
	b.WriteString(p.Prefix())
	if p.Name != "" {
		b.WriteString(p.Name)
		b.WriteByte(' ')
	}
	if f.Variadic && i == len(f.Params)-1 {
		b.WriteString("...")
		if p.Type == nil && p.Name == "" { // as in C
			return
		}
	}
	format(b, p.Type, from)
}
