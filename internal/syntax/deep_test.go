package syntax

import (
	"runtime/debug"
	"strings"
	"testing"
)

// The stack of a goroutine cannot be recovered once it overflows, so no input may
// make the parser, or what walks its trees, go too deep.
func TestDeepNesting(t *testing.T) {
	defer debug.SetMaxStack(debug.SetMaxStack(4 << 20))
	pieces := strings.Fields("( [ { ) ] } . , ; : := = + - * & && ! ? | || -> <- << .. ... ++ $ # @[ a A 1 'a' " +
		"if else for in is as or match fn struct type unsafe lock go mut shared return defer select sql asm map chan sizeof")
	pieces = append(pieces, "\n", "'${", "a:", "f(", "a[", "a.b", "A{", "[]", "?", "fn (", "if a {", "else {", "match a {", "a {", "or {", "$if a {", "&A(")
	n := 4_000
	if testing.Short() {
		n = 1_000
	}
	walk := func(src string) {
		for _, d := range Parse(src).Decls {
			Walk(d, func(Node) bool { return true })
		}
	}
	for _, a := range pieces {
		t.Run(a, func(t *testing.T) {
			t.Parallel()
			for _, b := range append([]string{""}, pieces...) {
				walk("fn f() {\n\tx := " + strings.Repeat(a+" "+b+" ", n))
			}
			walk(strings.Repeat(a+" ", n))
		})
	}
}

// What the parser reads again in another way, it must not read twice as often at each level.
func TestReadAgain(t *testing.T) {
	for _, piece := range []string{"$if fn () {\n", "$if match a {\n", "$if a == {\n", "&T[[", "&C.a[[", "&T[", "&&T[["} {
		t.Run(piece, func(t *testing.T) {
			t.Parallel()
			Parse("fn f() {\n\tx := 1\n" + strings.Repeat(piece, 200))
			Parse("fn f() {\n\tx := " + strings.Repeat(piece, 200))
		})
	}
}

func TestLongInput(t *testing.T) {
	defer debug.SetMaxStack(debug.SetMaxStack(64 << 20))
	for _, piece := range []string{"(", "[", "{", "f(", "a[", "'${", ".a", " + 1", "&", "[]", "if a {", "fn () {"} {
		t.Run(piece, func(t *testing.T) {
			t.Parallel()
			for _, d := range Parse("fn f() {\n\tx := a" + strings.Repeat(piece, 300_000)).Decls {
				Walk(d, func(Node) bool { return true })
			}
		})
	}
}
