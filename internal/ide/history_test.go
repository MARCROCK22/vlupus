package ide_test

import (
	"context"
	"fmt"
	"maps"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// versions has what each file of a project may contain.
var versions = map[string][]string{
	"v.mod": {
		"Module {\n\tname: 'site'\n\tsubdirs: ['parts']\n}\n",
		"Module {\n\tname: 'site'\n}\n",
		"Module {\n\tname: 'site'\n\tsubdirs: ['parts', 'lib/sub']\n}\n",
		"",
	},
	"main.v": {
		"module main\n\nimport lib\n\nfn main() {\n\tprintln(lib.one() + part())\n\tprintln(deep())\n}\n",
		"module main\n\nimport lib.sub\n\nfn main() {\n\tprintln(sub.Thing{}.size)\n\tprintln(helper())\n}\n",
		"module main\n\nfn main() {\n\tprintln(helper(",
	},
	"other.v": {
		"module main\n\nfn helper() int {\n\treturn 1\n}\n",
		"module main\n\nfn part() int {\n\treturn 2\n}\n",
		"module lib\n\nfn helper() {}\n",
	},
	"main_test.v": {
		"module main\n\nfn test_a() {\n\tassert part() == helper()\n}\n",
		"import lib\n\nfn test_b() {\n\tassert lib.one() == lib.private()\n}\n",
	},
	"parts/part.v": {
		"module main\n\nfn part() int {\n\treturn helper()\n}\n",
		"module parts\n\npub fn part() int {\n\treturn 1\n}\n",
	},
	"parts/deep/deep.v":      {"module main\n\nfn deep() string {\n\treturn 'x'\n}\n", "module deep\n\npub fn deep() string {\n\treturn part()\n}\n"},
	"parts/deep/deep_test.v": {"module main\n\nfn test_deep() {\n\tassert deep() == 'x' && helper() == 1\n}\n"},
	"lib/lib.v": {
		"module lib\n\nimport lib.sub\n\npub fn one() int {\n\treturn sub.Thing{}.size\n}\n\nfn private() int {\n\treturn 1\n}\n",
		"module lib\n\npub fn one() string {\n\treturn 'x'\n}\n",
	},
	"lib/lib_windows.c.v": {"module lib\n\npub fn one() int {\n\treturn 3\n}\n"},
	"lib/lib_test.v":      {"module lib\n\nfn test_one() {\n\tassert one() == private()\n}\n"},
	"lib/sub/sub.v": {
		"module sub\n\npub struct Thing {\npub:\n\tsize int\n}\n",
		"module sub\n\npub struct Thing {\npub:\n\tsize string\n}\n",
		"module main\n\nstruct Thing {\n\tsize int\n}\n\nfn deep() int {\n\treturn Thing{}.size\n}\n",
	},
	"tool/tool.v": {"module main\n\nimport lib\n\nfn main() {\n\tprintln(lib.one())\n\tprintln(part())\n}\n"},
	"tool/more.v": {"module main\n\nfn main() {\n\thelper()\n}\n"},
}

// TestHistory makes random changes, in the editor and on the disk. Whatever came
// before, the answers must be those of a server that has just started.
func TestHistory(t *testing.T) {
	first, rounds := uint64(0), 15
	if n, err := strconv.Atoi(os.Getenv("STRESS")); err == nil {
		first, rounds = uint64(n)*1000, 150
	}
	for seed := first; seed < first+uint64(rounds); seed++ {
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			t.Parallel()
			history(t, seed)
		})
	}
}

func history(t *testing.T, seed uint64) {
	r := rand.New(rand.NewPCG(seed, 2))
	names := slices.Sorted(maps.Keys(versions))
	dir := vtest.Write(t, "")
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	pick := func(name string) string { return versions[name][r.IntN(len(versions[name]))] }
	write := func(name string) {
		os.MkdirAll(filepath.Dir(at(name)), 0o755)
		if err := os.WriteFile(at(name), []byte(pick(name)), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	for _, name := range names {
		if r.IntN(5) > 0 {
			write(name)
		}
	}
	opened := map[string]string{}
	s := cache.New(vtest.Config())
	var done []string
	for range 25 {
		name := names[r.IntN(len(names))]
		if r.IntN(3) == 0 { // an answer that is still being worked on when the change comes
			go ide.Diagnostics(s, at(names[r.IntN(len(names))]))
		}
		switch old := s; r.IntN(6) {
		case 0:
			go old.Index([]string{dir}, func() bool { return true })
		case 1:
			var asked atomic.Int64
			enough := int64(r.IntN(20)) // it is interrupted
			old.Index([]string{dir}, func() bool { return asked.Add(1) < enough })
		case 2:
			go old.WarmUsers(at(names[r.IntN(len(names))]), []string{dir}, r.IntN(2*len(names)), func() bool { return true })
		case 3:
			old.WarmUsers(at(names[r.IntN(len(names))]), []string{dir}, r.IntN(2*len(names)), func() bool { return true })
		}
		what := ""
		switch k := r.IntN(10); {
		case k < 5:
			if opened[name] = pick(name); r.IntN(6) == 0 {
				opened[name] += " "
			}
			s = s.WithOpen(at(name), opened[name], 1)
			what = "edit " + name
		case k < 7:
			if _, ok := opened[name]; !ok {
				continue
			}
			delete(opened, name)
			s = s.WithClosed(at(name))
			what = "close " + name
		case k < 8:
			write(name)
			s = s.WithDiskChanges([]string{at(name)})
			what = "write " + name
		case k < 9:
			os.Remove(at(name))
			s = s.WithDiskChanges([]string{at(name)})
			what = "remove " + name
		default:
			from := []string{"parts", "parts/deep", "lib", "lib/sub", "tool"}[r.IntN(5)]
			to := at(from) + "_moved"
			if os.Rename(at(from), to) != nil && os.Rename(to, at(from)) != nil {
				continue
			}
			s = s.WithDiskChanges([]string{at(from), to})
			what = "move " + from
		}
		done = append(done, what)
		fresh := cache.New(vtest.Config())
		for _, name := range slices.Sorted(maps.Keys(opened)) {
			fresh = fresh.WithOpen(at(name), opened[name], 1)
		}
		if what = "after " + strings.Join(done, ", "); !t.Run(fmt.Sprint(len(done)), func(t *testing.T) {
			var paths []string
			for _, name := range names {
				if filepath.Ext(name) == ".v" {
					paths = append(paths, at(name))
				}
			}
			for _, roots := range [][]string{{dir}, {at("lib"), at("tool")}} {
				compareIndex(t, s, fresh, roots, paths, []string{"part(", "helper(", "one(", "deep(", "Thing{", "Thing {"})
			}
		}) {
			t.Fatal(what)
		}
		for _, name := range names {
			if filepath.Ext(name) != ".v" {
				continue
			}
			if got, want := answers(s, dir, at(name)), answers(fresh, dir, at(name)); got != want {
				t.Fatalf("after %s\nin %s\n got %s\nwant %s", strings.Join(done, ", "), name, got, want)
			}
		}
	}
}

// answers sums up what a snapshot tells about a file.
func answers(s *cache.Snapshot, root, path string) string {
	f := s.File(path)
	if f == nil {
		return "no file"
	}
	var b strings.Builder
	for _, d := range ide.Diagnostics(s, path) {
		fmt.Fprintf(&b, "%v %s; ", d.Span, d.Msg)
	}
	for _, word := range []string{"part(", "helper(", "one(", "deep(", "Thing{"} {
		if i := strings.Index(f.Text(), word); i >= 0 {
			fmt.Fprintf(&b, "%s used at", word)
			for _, ref := range ide.References(context.Background(), s, []string{root}, path, i) {
				rel, _ := filepath.Rel(root, ref.File.Path)
				fmt.Fprintf(&b, " %s:%v", filepath.ToSlash(rel), ref.Span)
			}
			b.WriteString("; ")
		}
	}
	return b.String()
}
