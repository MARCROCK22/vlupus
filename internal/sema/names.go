package sema

import (
	"strconv"
	"strings"
	"sync"
)

// memo keeps what editor features make out of a Package or a World, so that each
// thing is made once. It may only depend on declarations: the body of a function can
// change without a new World.
type memo struct{ kept sync.Map }

// Keep returns what make returned the first time that it was called for a key.
func (m *memo) Keep(key any, make func() any) any {
	if v, ok := m.kept.Load(key); ok {
		return v
	}
	v, _ := m.kept.LoadOrStore(key, make())
	return v
}

// KeyOf writes a type in such a way that two types with the same text are the same.
// It is false for those that cannot be told apart by their names, as the ones that are
// declared inside a function.
func KeyOf(t Type) (string, bool) {
	var b strings.Builder
	ok := keyOf(&b, t)
	return b.String(), ok
}

func keyOf(b *strings.Builder, t Type) bool {
	switch t := t.(type) {
	case nil:
		b.WriteByte('_')
	case *Basic:
		if b.WriteString(t.Name); t == Nil { // it has the name of voidptr
			b.WriteByte('0')
		}
	case *TypeParam:
		b.WriteByte('$')
		b.WriteString(t.Name)
	case *Named:
		if t.local != nil {
			return false
		}
		for _, s := range []string{t.Pkg, t.Mod, t.Name} {
			b.WriteString(s)
			b.WriteByte(0)
		}
		for _, a := range t.Args {
			if b.WriteByte('['); !keyOf(b, a) {
				return false
			}
		}
		b.WriteByte(']')
	case *Pointer:
		b.WriteByte('&')
		return keyOf(b, t.Elem)
	case *Option:
		b.WriteByte('?')
		return keyOf(b, t.Elem)
	case *Result:
		b.WriteByte('!')
		return keyOf(b, t.Elem)
	case *Array:
		b.WriteString("[]")
		return keyOf(b, t.Elem)
	case *Fixed:
		b.WriteByte('[')
		b.WriteString(strconv.FormatInt(t.Len, 10))
		b.WriteByte(']')
		return keyOf(b, t.Elem)
	case *Map:
		b.WriteString("map ")
		if !keyOf(b, t.Key) {
			return false
		}
		b.WriteByte(' ')
		return keyOf(b, t.Val)
	case *Chan:
		b.WriteString("chan ")
		if t.Mut {
			b.WriteString("mut ")
		}
		return keyOf(b, t.Elem)
	case *Thread:
		b.WriteString("thread ")
		return keyOf(b, t.Elem)
	default:
		return false
	}
	return true
}
