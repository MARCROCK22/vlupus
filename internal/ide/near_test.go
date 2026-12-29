package ide

import (
	"encoding/json"
	"io/fs"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestNear completes at many places of real code, also when it is not finished, in
// functions of which only what matters there is checked. The answers must be those that
// come from all of the function. $VROOT adds the code of V.
func TestNear(t *testing.T) {
	cfg := vtest.Config()
	dirs := []string{"vlib"}
	if root := os.Getenv("VROOT"); root != "" {
		cfg = project.Detect(root)
		dirs = []string{"vlib/os", "vlib/net/http", "vlib/v/parser", "vlib/v/checker", "vlib/v/gen/c", "vlib/builtin", "vlib/x/json2", "vlib/v/tests", "examples"}
	}
	var files []string
	for _, d := range dirs {
		filepath.WalkDir(filepath.Join(cfg.VRoot, filepath.FromSlash(d)), func(p string, e fs.DirEntry, err error) error {
			if err == nil && !e.IsDir() && strings.HasSuffix(p, ".v") {
				files = append(files, p)
			}
			return nil
		})
	}
	round, _ := strconv.Atoi(os.Getenv("STRESS"))
	base := cache.New(cfg)
	answer := func(v *view, off int) string {
		c := gather(v, off)
		if c == nil {
			return "nothing"
		}
		out := collect(&c.query, c.sources, c.loose)
		text, _ := json.Marshal(out)
		return string(text)
	}
	var asked, short, counted atomic.Int64
	count := min(len(files), 400)
	cache.Parallel(count, func(n int) {
		r := rand.New(rand.NewPCG(uint64(n), uint64(5+round)))
		path := files[(n*len(files)/count+round)%len(files)]
		src := base.File(path).Text()
		for range 6 {
			s, text := base, src
			var places []int
			for range 12 {
				off := r.IntN(len(src) + 1)
				if r.IntN(3) > 0 { // where a name ends
					for off < len(src) && !isWord(src[off]) {
						off++
					}
					for off < len(src) && isWord(src[off]) {
						off++
					}
				}
				places = append(places, off)
			}
			if r.IntN(3) > 0 { // something that is not finished
				typed := []string{"\n\tx.", "\n\tos.", "\n\t.", "\n\tst", "\n\tif a ", "\n\tfor x in ", "\n\tx := ", "(", "{", "}", ".", "\n\tfoo(a, "}[r.IntN(12)]
				at := places[0]
				text = src[:at] + typed + src[at:]
				s = s.WithOpen(path, text, 2)
				places[0] += len(typed)
			}
			all, _ := look(s, path, 0)
			if all == nil {
				return
			}
			for _, off := range places {
				again := *all
				again.in = all.in.World.Check(all.in.Pkg, all.in.Unit)
				part := again.in.Near(off)
				if part != again.in {
					short.Add(1)
				}
				again.in = part
				asked.Add(1)
				if got, want := answer(&again, off), answer(all, off); got != want {
					// What a call with too many arguments asks for is only told near the place.
					if ci := all.in.CallAt(off); ci != nil && ci.Fn != nil && len(ci.Call.Args) > len(ci.Fn.Params) && all.in.Near(off) != all.in {
						counted.Add(1)
						continue
					}
					// Nor is the type of its result, which those that it has may tell near the place.
					if miscounts(all.in, off) {
						counted.Add(1)
						continue
					}
					i := 0
					for i < len(got) && i < len(want) && got[i] == want[i] {
						i++
					}
					i = max(0, i-80)
					t.Errorf("%s at %d, %q:\n got %.200s\nwant %.200s", path, off, text[max(0, off-40):off], got[i:], want[i:])
				}
			}
		}
	})
	t.Logf("%d places in %d files, %d of them in functions; %d in calls with too many arguments are not compared", asked.Load(), count, short.Load(), counted.Load())
	if short.Load() == 0 {
		t.Error("no function has been checked in part")
	}
}

// miscounts reports whether some call of the function that off is in has too many arguments, or
// too few.
func miscounts(in *sema.Info, off int) bool {
	return slices.ContainsFunc(in.Unit.File.Decls, func(d syntax.Stmt) bool {
		return d.Pos() <= off && off <= d.End() && slices.ContainsFunc(in.Diags(), func(x sema.Diag) bool {
			return x.Code == "count" && d.Pos() <= x.Span.Pos() && x.Span.End() <= d.End()
		})
	})
}

// TestNearWrong asks about a call to something that has no type because of a mistake before,
// when only what matters there is checked and when all of the function has been.
func TestNearWrong(t *testing.T) {
	for _, x := range []string{
		"f() or { nothing }",
		"f() or { if true { nothing }\n\t\t'' }",
		"['a'][[1].size] or { return }",
	} {
		src := "fn f() ?string {\n\treturn 'a'\n}\n\nfn main() {\n\tx := " + x + "\n\tx.contains('b')\n}\n"
		dir := vtest.Write(t, "-- a.v --\n"+src)
		s := cache.New(vtest.Config())
		path := filepath.Join(dir, "a.v")
		off := strings.Index(src, "'b'")
		first := SignatureHelp(s, path, off)
		s.Check(path).Diags()
		if then := SignatureHelp(s, path, off); (first == nil) != (then == nil) {
			t.Errorf("%s: got %v, and %v after checking the function", x, first, then)
		}
	}
}

// TestNearLoop completes in a function without a name that comes right after a loop, whose
// variables are not there, before and after all of it has been checked.
func TestNearLoop(t *testing.T) {
	for _, code := range []string{"¦fn ({\n\t}", "fn [¦] () {\n\t}"} {
		before, after, _ := strings.Cut("fn main() {\n\tlist := [1]\n\tfor i, x in list "+code+"\n}\n", "¦")
		path := filepath.Join(vtest.Write(t, "-- a.v --\n"+before+after), "a.v")
		s := cache.New(vtest.Config())
		for _, when := range []string{"before", "after"} {
			var got []string
			for _, it := range Complete(s, path, len(before)).Items {
				if it.Kind == KindVariable {
					got = append(got, it.Label)
				}
			}
			if !slices.Equal(got, []string{"list"}) {
				t.Errorf("%s: %q are offered %s checking it", code, got, when)
			}
			s.Check(path).Diags()
		}
	}
}
