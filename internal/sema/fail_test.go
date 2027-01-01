package sema_test

import (
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// broken is a Loader that fails when it is asked for the module of an import.
type broken struct{}

func (broken) Package(key string) *sema.Package {
	if key == "m" {
		panic("the loader is broken")
	}
	return nil
}
func (broken) Resolve(*sema.Unit, string) string { return "m" }
func (broken) Exists(*sema.Unit, string) bool    { return true }
func (broken) Hidden(string) *sema.Package       { return nil }
func (broken) Top(*sema.Unit) bool               { return false }

// TestFailure makes sure that nothing is said of a file when checking a part of it failed,
// whoever was checking it: the import that it uses would seem not to be used.
func TestFailure(t *testing.T) {
	src := "module main\n\nimport m\n" + strings.Repeat("\nfn f() {}\n", 20) + "\nfn g() {\n\tm.h()\n}\n"
	u := sema.NewUnit("/a.v", syntax.Heads(src))
	w := sema.NewWorld(broken{}, project.Target{}, "")
	in := w.Check(sema.NewPackage("/a.v", "/", "main", []*sema.Unit{u}, nil, project.Target{}), u)
	for i := range 3 {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("time %d: it does not fail", i+1)
				}
			}()
			in.Diags()
		}()
	}
}
