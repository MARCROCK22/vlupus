package text

import (
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
)

func TestPositions(t *testing.T) {
	src := "ab\r\n\u00f1x \U0001F600y\n\nend"
	l := NewLines(src)
	for _, c := range []struct {
		line, col uint32
		rest      string
	}{
		{0, 0, "ab"}, {0, 2, "\r\n"}, {1, 1, "x "}, {1, 3, "\U0001F600y"}, {1, 5, "y\n"}, {2, 0, "\nend"}, {3, 3, ""},
	} {
		off := l.Offset(c.line, c.col)
		if got := src[off:]; len(got) < len(c.rest) || got[:len(c.rest)] != c.rest {
			t.Errorf("Offset(%d, %d) is before %q, want %q", c.line, c.col, got, c.rest)
		}
		if line, col := l.Position(off); line != c.line || col != c.col {
			t.Errorf("Position(%d) = %d:%d, want %d:%d", off, line, col, c.line, c.col)
		}
	}
	if got := l.Offset(0, 99); src[got] != '\r' {
		t.Errorf("a column past the end of the line gives offset %d", got)
	}
	if got := l.Offset(99, 0); got != len(src) {
		t.Errorf("a line past the end gives offset %d", got)
	}
}

// plainly counts a position in the obvious way.
func plainly(src string, off int) (line, col uint32) {
	before := src[:max(0, min(off, len(src)))]
	line = uint32(strings.Count(before, "\n"))
	for _, r := range before[strings.LastIndexByte(before, '\n')+1:] {
		col += uint32(utf16Len(r))
	}
	return line, col
}

// TestAnyText compares every way to convert a position with the obvious one, in texts
// made at random of what is hard: long and empty lines, wide and broken characters.
func TestAnyText(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	parts := []string{"a", "word ", "a stretch of plain text ", "\n", "\n\n\n", "\r\n", "\r", "\u00f1", "\u20ac", "\U0001F600", "\xff", "\xe2\x82", "\x80", "\x00"}
	for round := range 300 {
		some := parts[:3+r.IntN(len(parts)-2)] // some texts are ASCII
		var b strings.Builder
		for range r.IntN(120) {
			b.WriteString(some[r.IntN(len(some))])
		}
		src := b.String()
		l := NewLines(src)
		if got, want := len(l.starts), strings.Count(src, "\n")+1; got != want {
			t.Fatalf("%q has %d lines, want %d", src, got, want)
		}
		check := func(how string, off int, line, col uint32) {
			if wline, wcol := plainly(src, off); line != wline || col != wcol {
				t.Fatalf("round %d, %s of %d in %q: %d:%d, want %d:%d", round, how, off, src, line, col, wline, wcol)
			}
		}
		inOrder, anyhow := l.Cursor(), l.Cursor()
		for off := -1; off <= len(src)+1; off++ {
			line, col := l.Position(off)
			check("Position", off, line, col)
			line, col = inOrder.Position(off)
			check("Cursor in order", off, line, col)
			at := r.IntN(len(src) + 1)
			line, col = anyhow.Position(at)
			check("Cursor", at, line, col)
		}
		for line := range uint32(len(l.starts)) {
			for col := range uint32(40) {
				off := l.Offset(line, col)
				gotLine, gotCol := plainly(src, off)
				end := off == len(src) || src[off] == '\n' || strings.HasPrefix(src[off:], "\r\n")
				// The middle of a pair of surrogates is taken for what follows them.
				if gotLine != line || gotCol != col && !(end && gotCol < col) && gotCol != col+1 {
					t.Fatalf("Offset(%d, %d) in %q is %d, at %d:%d", line, col, src, off, gotLine, gotCol)
				}
			}
		}
	}
}

// TestEdit makes changes at random and compares the index with a new one.
func TestEdit(t *testing.T) {
	r := rand.New(rand.NewPCG(5, 6))
	parts := []string{"", "a", "\n", "\r\n", "one\ntwo\n", "\n\n", "\u00f1", "\U0001F600\n", "plain text"}
	l := NewLines("")
	for range 5000 {
		src := l.Source()
		from := r.IntN(len(src) + 1)
		to := from + r.IntN(min(len(src)-from, 9)+1)
		with := parts[r.IntN(len(parts))]
		l = l.Edit(from, to, with)
		want := NewLines(src[:from] + with + src[to:])
		if l.src != want.src || !slices.Equal(l.starts, want.starts) || l.ascii && !want.ascii {
			t.Fatalf("%q with %q from %d to %d gives %q, %v, want %v", src, with, from, to, l.src, l.starts, want.starts)
		}
	}
}
