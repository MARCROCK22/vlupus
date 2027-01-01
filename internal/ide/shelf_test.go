package ide

import (
	"fmt"
	"io/fs"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// plainMatch says what fits must say.
func plainMatch(typed, name, lower string) (score int, ok bool) {
	if strings.HasPrefix(name, typed) {
		return 0, true
	}
	t, n := strings.ToLower(typed), lower
	switch {
	case strings.HasPrefix(n, t):
		return 1, true
	case strings.Contains(n, "_"+t):
		return 2, true
	case len(t) > 1 && strings.Contains(n, t):
		return 3, true
	case t[0] != n[0]:
		return 0, false
	}
	for _, c := range []byte(n) {
		if t != "" && c == t[0] {
			t = t[1:]
		}
	}
	return 4, t == ""
}

// plainCollect says what collect must choose: it makes and sorts all that there is.
func plainCollect(typed string, sources []source, looses []loose) (out []Choice, partial bool) {
	type entry struct {
		Choice
		name        string // what it is found by, which may be less than the label
		rank, score int
	}
	var all []entry
	for _, s := range sources {
		for i := range s.names {
			if s.keep != nil && !s.keep(s.objs[i]) {
				continue
			}
			score, ok := plainMatch(typed, s.names[i], s.lower[i])
			if !ok {
				continue
			}
			it := s.build(i)
			if s.swap != nil {
				it = s.swap(it)
			}
			all = append(all, entry{Choice{it, s.edits}, s.names[i], s.rank, score})
		}
	}
	for _, l := range looses { // that of a.name may be the one of its name alone
		all = append(all, entry{l.Choice, l.Label, l.rank, l.score})
	}
	slices.SortStableFunc(all, func(a, b entry) int {
		if a.score != b.score {
			return a.score - b.score
		} else if a.rank != b.rank {
			return a.rank - b.rank
		}
		return strings.Compare(a.name, b.name)
	})
	type look struct {
		label, detail string
		kind          ItemKind // a field and a variable with its name are two things to write
	}
	seen := map[look]bool{}
	for _, e := range all {
		if k := (look{e.Label, e.Detail, e.Kind}); !seen[k] {
			seen[k] = true
			out = append(out, e.Choice)
		}
	}
	if len(out) > maxItems {
		return out[:maxItems], true
	}
	return out, false
}

func sameChoices(t *testing.T, what string, got *Completion, want []Choice, partial bool) {
	t.Helper()
	show := func(list []Choice) (out []string) {
		for _, c := range list {
			out = append(out, fmt.Sprintf("%s|%d|%s|%s|%s|%v|%p", c.Label, c.Kind, c.Detail, c.Insert, c.Snippet, c.Edits, c.obj))
		}
		return out
	}
	if a, b := show(got.Items), show(want); !slices.Equal(a, b) || got.Partial != partial {
		i := 0
		for i < min(len(a), len(b)) && a[i] == b[i] {
			i++
		}
		t.Errorf("%s: %d items, want %d; %v, want %v; they differ from %d:\n got %q\nwant %q", what, len(a), len(b), got.Partial, partial, i, a[i:min(i+3, len(a))], b[i:min(i+3, len(b))])
	}
}

// TestCollect mixes lists of made-up names, with many repeated.
func TestCollect(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	word := func(n int) string {
		b := make([]byte, 1+r.IntN(n))
		for i := range b {
			b[i] = "aabbcABC_1ñ"[r.IntN(11)] // half of ñ is a byte like any other
		}
		return string(b)
	}
	for round := range 3000 {
		var sources []source
		for range r.IntN(4) {
			names := make([]string, []int{3, 30, 300, 1500}[r.IntN(4)])
			for i := range names {
				names[i] = word(6)
				if i >= 4 && names[i] == names[i-4] { // see plenty
					names[i] += "x"
				}
			}
			slices.Sort(names)
			names = slices.CompactFunc(names, func(a, b string) bool { return a == b && r.IntN(3) > 0 })
			for i := len(names) - 1; i >= 4; i-- {
				if names[i] == names[i-4] {
					names = slices.Delete(names, i, i+1)
				}
			}
			objs := make([]*sema.Object, len(names))
			for i, n := range names {
				objs[i] = &sema.Object{Name: n, Pub: r.IntN(5) > 0}
			}
			details := make([]string, len(names))
			for i := range details {
				details[i] = "xyz"[r.IntN(3):][:1]
			}
			s := source{shelf: newShelf(newList(names, objs), func(i int) *Item {
				return &Item{Label: names[i], Kind: ItemKind(i % 2), Detail: details[i], obj: objs[i]}
			}), rank: r.IntN(3)}
			if r.IntN(2) == 0 {
				s.keep = public
			}
			if r.IntN(3) == 0 { // as in code for another platform
				s.swap = func(it *Item) *Item { return &Item{Label: it.Label, Kind: it.Kind, Detail: "x", obj: it.obj} }
			}
			sources = append(sources, s)
		}
		c := completer{query: newQuery(strings.Trim(word(4), "\xc3\xb1")), sources: sources}
		if r.IntN(4) == 0 {
			c.query = newQuery("")
		}
		for range r.IntN(20) {
			it, have := &Item{Label: word(6), Detail: "xyz"[r.IntN(3):][:1]}, len(c.loose)
			c.add(it, r.IntN(4))
			if score, ok := plainMatch(c.prefix, it.Label, strings.ToLower(it.Label)); ok != (len(c.loose) > have) || ok && c.loose[have].score != score {
				t.Errorf("round %d: %q for %q is not %d, %v", round, it.Label, c.prefix, score, ok)
			}
		}
		want, partial := plainCollect(c.prefix, slices.Clone(c.sources), slices.Clone(c.loose))
		sameChoices(t, fmt.Sprintf("round %d, %q", round, c.prefix), collect(&c.query, c.sources, c.loose), want, partial)
		if t.Failed() {
			return
		}
	}
}

// TestShelves completes at many places of real code, and compares each answer with the
// one that remembers nothing. $VROOT adds that of V.
func TestShelves(t *testing.T) {
	dirs := []string{filepath.Join(vtest.Config().VRoot, "vlib")}
	cfg := vtest.Config()
	if root := os.Getenv("VROOT"); root != "" {
		cfg = project.Detect(root)
		dirs = nil
		for _, d := range []string{"vlib/os", "vlib/net/http", "vlib/v/parser", "vlib/v/checker", "vlib/builtin", "vlib/v/tests/generics", "vlib/v/tests/enums", "vlib/v/tests/structs", "examples"} {
			dirs = append(dirs, filepath.Join(cfg.VRoot, filepath.FromSlash(d)))
		}
	}
	var files []string
	for _, d := range dirs {
		filepath.WalkDir(d, func(p string, e fs.DirEntry, err error) error {
			if err == nil && !e.IsDir() && strings.HasSuffix(p, ".v") {
				files = append(files, p)
			}
			return nil
		})
	}
	s := cache.New(cfg)
	var mu sync.Mutex
	asked, items := 0, 0
	cache.Parallel(min(len(files), 250), func(n int) {
		r := rand.New(rand.NewPCG(uint64(n), 3))
		path := files[n*max(1, len(files)/250)%len(files)]
		s, src := s, s.File(path).Text()
		for i := range 60 {
			if len(src) == 0 {
				return
			}
			off := r.IntN(len(src))
			for off < len(src) && !isWord(src[off]) && src[off] != '.' {
				off++
			}
			if i%20 == 19 { // something that is not finished
				typed := []string{"\n\tx.", "\n\tos.", "\nimport n", "\n@[in", "\n\tC.", "\n\t.", "\n\tstr", "\n\tfn (p &St"}[r.IntN(8)]
				at := strings.IndexByte(src[off:]+"\n", '\n') + off
				s = s.WithOpen(path, src[:at]+typed+src[at:], 2)
				off = at + len(typed)
			}
			v, at := near(s, path, off)
			c := gather(v, at)
			if c == nil {
				s = s.WithOpen(path, src, 3)
				continue
			}
			want, partial := plainCollect(c.prefix, slices.Clone(c.sources), slices.Clone(c.loose))
			got := collect(&c.query, c.sources, c.loose)
			sameChoices(t, fmt.Sprintf("%s at %d, %q", path, off, c.prefix), got, want, partial)
			mu.Lock()
			asked, items = asked+1, items+len(got.Items)
			mu.Unlock()
			if s.File(path).Text() != src {
				s = s.WithOpen(path, src, 3)
			}
		}
	})
	t.Logf("%d answers with %d items, in %d files", asked, items, min(len(files), 250))
	if asked == 0 || items == 0 {
		t.Error("nothing was asked")
	}
}
