package ide_test

import (
	"context"
	"io/fs"
	"math/rand/v2"
	"os"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// TestBrokenCode damages real files at random, as typing does, and asks every
// question about them. Nothing may fail.
func TestBrokenCode(t *testing.T) {
	root := os.Getenv("VROOT")
	if root == "" {
		t.Skip("VROOT is not set")
	}
	var dirs []string
	for _, dir := range []string{"vlib/os", "vlib/json2", "vlib/net/http", "vlib/strings", "vlib/flag", "vlib/v/tests/generics", "vlib/v/tests/comptime", "vlib/v/tests/sumtypes", "vlib/v/tests/interfaces"} {
		dirs = append(dirs, filepath.Join(root, dir))
	}
	// STRESS_DIRS takes the files from other places.
	if list := os.Getenv("STRESS_DIRS"); list != "" {
		dirs = filepath.SplitList(list)
	}
	var files []string
	for _, dir := range dirs {
		filepath.WalkDir(dir, func(p string, d fs.DirEntry, err error) error {
			if err == nil && !d.IsDir() && strings.HasSuffix(p, ".v") {
				files = append(files, project.Clean(p))
			}
			return nil
		})
	}
	// STRESS=n takes other files and does other damage for every n.
	round, _ := strconv.Atoi(os.Getenv("STRESS"))
	step := max(1, len(files)/150)
	base := cache.New(project.Detect(root))
	var wg sync.WaitGroup
	work := make(chan int)
	for range runtime.GOMAXPROCS(0) {
		wg.Go(func() {
			for i := range work {
				damage(t, base, files[i], uint64(i+round*len(files)))
			}
		})
	}
	for i := round % step; i < len(files); i += step {
		work <- i
	}
	close(work)
	wg.Wait()
	t.Logf("%d files", len(files))
}

func damage(t *testing.T, base *cache.Snapshot, path string, seed uint64) {
	r := rand.New(rand.NewPCG(seed, 1))
	src := base.File(path).Text()
	if len(src) < 10 {
		return
	}
	what := ""
	defer func() {
		if e := recover(); e != nil {
			buf := make([]byte, 6000)
			t.Errorf("%s, seed %d, %s: %v\n%s", path, seed, what, e, buf[:runtime.Stack(buf, false)])
		}
	}()
	what = "the file as it is"
	ide.Diagnostics(base, path) // what follows shares what this reads
	pieces := []string{".", "(", ")", "{", "}", "[", "]", "'", "`", "\"", "${", ",", " := ", " or {", "fn ", "mut ", "?", "!", "\n", "if ", "match ", "struct ", "é", "$if ", "@[", "import ", "&", "<-", "0x", "/*"}
	for range 4 {
		off := r.IntN(len(src))
		var text string
		switch r.IntN(4) {
		case 0: // the file ends here
			text = src[:off]
		case 1: // a stretch disappears
			text = src[:off] + src[min(len(src), off+r.IntN(40)):]
		case 2: // something is typed
			text = src[:off] + pieces[r.IntN(len(pieces))] + src[off:]
		case 3: // something is typed in place of the rest of the line
			end := off + strings.IndexByte(src[off:]+"\n", '\n')
			text = src[:off] + pieces[r.IntN(len(pieces))] + src[end:]
		}
		s := base.WithOpen(path, text, 1)
		what = "diagnostics"
		diags := ide.Diagnostics(s, path)
		for _, d := range diags {
			if d.Span.P < 0 || d.Span.E < d.Span.P || int(d.Span.E) > len(text) {
				t.Errorf("%s, seed %d: %q is at %v of %d", path, seed, d.Msg, d.Span, len(text))
			}
		}
		f := s.File(path)
		what = "fixes"
		var actions []ide.Action
		for range min(len(diags), 3) {
			actions = append(actions, ide.Fixes(context.Background(), s, nil, path, diags[r.IntN(len(diags))].Span)...)
		}
		if a := ide.OrganizeImports(context.Background(), s, nil, path); a != nil {
			actions = append(actions, *a)
		}
		for _, a := range actions {
			for f, edits := range a.Edits {
				last := int32(0)
				for _, e := range edits {
					if e.Span.P < last || e.Span.E < e.Span.P || int(e.Span.E) > len(f.Text()) {
						t.Errorf("%s, seed %d: %q edits %v of %d after %d", path, seed, a.Title, e.Span, len(f.Text()), last)
					}
					last = e.Span.E
				}
			}
		}
		what = "document features"
		ide.Symbols(f)
		ide.Folds(f)
		ide.Tokens(s, path)
		ide.Hints(s, path, syntax.Span{P: 0, E: int32(len(text))})
		for range 6 {
			at := max(0, min(len(text), off+r.IntN(60)-30))
			what = "position features"
			ide.Hover(s, path, at)
			ide.Definition(s, path, at)
			ide.TypeDefinition(s, path, at)
			ide.Complete(s, path, at)
			ide.SignatureHelp(s, path, at)
			ide.Highlight(s, path, at)
			ide.Renameable(context.Background(), s, nil, path, at)
			ide.Rename(context.Background(), s, nil, path, at, "other_name")
		}
	}
}
