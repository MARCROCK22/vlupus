package ide

import (
	"fmt"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// TestDocsWhileFilling asks for the docs of what a file declares while the functions of
// the file are being parsed, as another request may do.
func TestDocsWhileFilling(t *testing.T) {
	src := "module main\n\nfn f() {\n" + strings.Repeat("\t// inside\n", 300) + "}\n\nconst x = 1 // after\n\n// above\nconst y = 2\n"
	x, y := strings.Index(src, "const x"), strings.Index(src, "const y")
	ask := func(f *syntax.File) (above, after string) {
		defer func() {
			if r := recover(); r != nil {
				after = "a panic: " + r.(error).Error()
			}
		}()
		return docAbove(f, y), docAfter(f, x+len("const x = 1"))
	}
	wrong := map[string]bool{}
	for range 3000 {
		f := syntax.Heads(src)
		done := make(chan struct{})
		go func() {
			defer close(done)
			f.Fill()
		}()
		for more := true; more; {
			select {
			case <-done:
				more = false
			default:
			}
			if above, after := ask(f); above != "above" || after != "after" {
				if what := fmt.Sprintf("the docs are %q and %q", above, after); !wrong[what] {
					wrong[what] = true
					t.Error(what)
				}
			}
		}
	}
}
