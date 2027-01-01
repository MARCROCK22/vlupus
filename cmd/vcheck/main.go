// Command vcheck runs the analyzer over V code that the compiler accepts and
// groups what it reports. On such code every report is a false positive.
//
//	vcheck [-show n] [-code c] dir...
package main

import (
	"flag"
	"fmt"
	"io/fs"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"sort"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

func main() {
	show := flag.Int("show", 5, "examples per group")
	only := flag.String("code", "", "only this diagnostic code")
	warnings := flag.Bool("warnings", false, "include warnings")
	list := flag.Bool("list", false, "print one report per line instead of groups")
	skip := flag.String("skip", `testdata|[\\/]\.checks|checker[\\/]tests|parser[\\/]tests|v[\\/]slow_tests|gen[\\/]js[\\/]tests|preludes_js`, "paths to leave out, a regular expression")
	groups := flag.Int("groups", 40, "groups to print")
	flag.Parse()

	skipped := regexp.MustCompile(*skip)
	var files []string
	var roots []string
	for _, root := range flag.Args() {
		root = project.OnDisk(root)
		roots = append(roots, root)
		filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
			if err == nil && !d.IsDir() && (strings.HasSuffix(p, ".v") || strings.HasSuffix(p, ".vsh")) && !skipped.MatchString(p) {
				files = append(files, p)
			}
			return nil
		})
	}
	s := cache.New(project.Detect("", roots...))
	start := time.Now()
	type hit struct{ where, msg string }
	hits := map[string][]hit{}
	codes := map[string]int{}
	bad := map[string]bool{}
	var mu sync.Mutex
	var wg sync.WaitGroup
	work := make(chan string)
	for range runtime.GOMAXPROCS(0) {
		wg.Go(func() {
			for p := range work {
				f := s.File(p)
				if f == nil {
					continue
				}
				in := s.Check(p)
				if in == nil {
					continue
				}
				diags := in.Diags()
				if *warnings { // also what depends on the other files
					diags = s.Problems(p)
				}
				diags = append(slices.Clip(diags), ide.NotThere(s, f)...)
				if errs := f.Unit().File.Errors(); len(errs) > 0 { // the rest may follow from these
					diags = nil
					for _, e := range errs {
						diags = append(diags, sema.Diag{Span: syntax.Span{P: e.Pos, E: e.End}, Severity: sema.Error, Code: "syntax", Msg: e.Msg})
					}
				}
				for _, d := range diags {
					if d.Severity != sema.Error && !*warnings || *only != "" && d.Code != *only {
						continue
					}
					line, col := f.Lines().Position(d.Span.Pos())
					mu.Lock()
					codes[d.Code]++
					bad[p] = true
					key := d.Code + ": " + generalize.ReplaceAllString(d.Msg, "`_`")
					hits[key] = append(hits[key], hit{fmt.Sprintf("%s:%d:%d", p, line+1, col+1), d.Msg})
					if *list {
						fmt.Printf("%s\t%d:%d\t%s\t%s\n", p, line+1, col+1, d.Code, d.Msg)
					}
					mu.Unlock()
				}
			}
		})
	}
	for _, f := range files {
		work <- f
	}
	close(work)
	wg.Wait()
	if *list {
		return
	}
	fmt.Printf("%d files in %v, %d with reports\n", len(files), time.Since(start).Round(time.Millisecond), len(bad))
	for _, c := range sorted(codes, func(k string) int { return codes[k] }) {
		fmt.Printf("  %6d %s\n", codes[c], c)
	}
	keys := sorted(hits, func(k string) int { return len(hits[k]) })
	for _, k := range keys[:min(len(keys), *groups)] {
		fmt.Printf("\n%d x %s\n", len(hits[k]), k)
		for _, h := range spread(hits[k], *show) {
			fmt.Printf("    %s  %s\n", h.where, h.msg)
		}
	}
}

var generalize = regexp.MustCompile("`[^`]*`")

func sorted[V any](m map[string]V, n func(string) int) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool {
		if a, b := n(keys[i]), n(keys[j]); a != b {
			return a > b
		}
		return keys[i] < keys[j]
	})
	return keys
}

// spread picks n elements evenly, so that examples come from different places.
func spread[T any](list []T, n int) []T {
	if len(list) <= n {
		return list
	}
	out := make([]T, 0, n)
	for i := range n {
		out = append(out, list[i*len(list)/n])
	}
	return out
}
