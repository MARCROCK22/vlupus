package text

import "testing"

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
