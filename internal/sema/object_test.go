package sema

import (
	"testing"
	"unsafe"
)

// TestObjectSize fails when a field makes all the objects take the next size that Go has for
// memory, 176. There is one for each name that a project declares.
func TestObjectSize(t *testing.T) {
	if n := unsafe.Sizeof(Object{}); n > 160 {
		t.Errorf("an object takes %d bytes", n)
	}
}

func TestOfTypes(t *testing.T) {
	for cond, want := range map[string]bool{
		"T is int": true,
		"field.typ is ?int || field.typ is fn (int)":   true,
		"field.is_pub && field.typ !in [int, ?string]": true,
		"m.name == 'run'":       true,
		"windows":               false,
		"debug ?":               false,
		"T is int && debug ?":   false,
		"pkgconfig('gtk+-3.0')": false,
		"@OS == 'linux.x'":      false,
	} {
		if got := ofTypes(cond); got != want {
			t.Errorf("%s: %v, not %v", cond, got, want)
		}
	}
}

// TestSame tells apart two types with a name if one is of a program inside the module of the other.
func TestSame(t *testing.T) {
	of := func(pkg string) Type { return &Named{Pkg: pkg, Name: "Context"} }
	if !Same(of("/veb"), of("/veb")) || Same(of("/veb/sse/sse_test.v"), of("/veb")) {
		t.Error("a type is not the one of the same name in another module")
	}
}

// TestKeyOf gives no two basic types the same text, though `nil` has the name of voidptr.
func TestKeyOf(t *testing.T) {
	seen := map[string]Type{}
	for _, b := range append([]Type{Nil, None, Void, IntLit, FloatLit}, basicTypes()...) {
		key, ok := KeyOf(b)
		if old := seen[key]; !ok || old != nil {
			t.Errorf("%s is the text of two types", key)
		}
		seen[key] = b
	}
}

func basicTypes() (list []Type) {
	for name, b := range basics {
		if name == b.Name { // and not byte
			list = append(list, b)
		}
	}
	return list
}
