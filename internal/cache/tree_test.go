package cache_test

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestOldTree asks an old snapshot and a new one at once about modules that are outside of
// the project. A file appeared between them, and the new one knows all of the project.
func TestOldTree(t *testing.T) {
	const modules = 40
	var archive, imports strings.Builder
	for i := range modules {
		fmt.Fprintf(&archive, "-- modules/m%d/m.v --\nmodule m%d\n\npub fn f() {}\n", i, i)
		fmt.Fprintf(&imports, "import m%d\n", i)
	}
	// The files are of two modules, for the first question to be about only one of them.
	fmt.Fprintf(&archive, "-- app/v.mod --\nModule {}\n-- app/one/one.v --\nmodule one\n\nimport m0\n-- app/all/all.v --\nmodule all\n\n%s", imports.String())
	dir := vtest.Write(t, archive.String())
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	cfg := vtest.Config()
	cfg.VModules = []string{at("modules")}
	roots := []string{at("app")}

	s := cache.New(cfg)
	s.Sources(roots)
	s.Users([]string{at("app/one/one.v")}, at("modules/m0"))
	if err := os.WriteFile(at("app/new.v"), []byte("module main\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	n := s.WithDiskChanges([]string{at("app/new.v")})
	n.Find(context.Background(), roots, 0, 10, func(string) (int, bool) { return 0, true })

	var wg sync.WaitGroup
	for _, x := range []*cache.Snapshot{s, n} {
		wg.Go(func() {
			if got := x.Users([]string{at("app/all/all.v")}, at("modules/m7")); len(got) != 1 {
				t.Errorf("m7 is used by %q", got)
			}
		})
	}
	wg.Wait()
}
