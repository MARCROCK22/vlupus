package ide

import (
	"strings"
	"testing"
)

func TestOneLine(t *testing.T) {
	for _, code := range []string{
		"", " ", "a", " a", "a ", "a b", "a  b", "a\tb", "a\nb", "a \n b", "(a int, b string) !int", "a\x01b", "a \x01 b", "\u00f1 a", "a\u00a0b", "a\u0085b", "a \xff", "a b ", "\n",
	} {
		if got, want := oneLine(code), strings.Join(strings.Fields(code), " "); got != want {
			t.Errorf("%q gives %q, want %q", code, got, want)
		}
	}
}
