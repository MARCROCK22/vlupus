// Command vcorpus parses V files and summarizes the syntax errors found. Run on
// code that the V compiler accepts, every error is a bug of our parser.
package main

import (
	"flag"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"runtime/debug"
	"sort"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

func main() {
	show := flag.Int("show", 3, "examples per message")
	flag.Parse()
	var files []string
	for _, root := range flag.Args() {
		filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
			if err == nil && !d.IsDir() && strings.HasSuffix(p, ".v") {
				files = append(files, p)
			}
			return nil
		})
	}
	type found struct{ file, where, msg string }
	var (
		mu           sync.Mutex
		all          []found
		bad          = map[string]bool{}
		lines, bytes int
		wg           sync.WaitGroup
		work         = make(chan string)
		parse        time.Duration
	)
	for range runtime.GOMAXPROCS(0) {
		wg.Go(func() {
			for name := range work {
				b, err := os.ReadFile(name)
				if err != nil {
					continue
				}
				src := string(b)
				t := time.Now()
				f, crash := try(src)
				d := time.Since(t)
				mu.Lock()
				parse += d
				lines += strings.Count(src, "\n")
				bytes += len(src)
				if crash != "" {
					bad[name] = true
					all = append(all, found{name, name, "PANIC " + crash})
				} else {
					for _, e := range f.Errors() {
						bad[name] = true
						ln := strings.Count(src[:e.Pos], "\n") + 1
						from := strings.LastIndexByte(src[:e.Pos], '\n') + 1
						to := from + strings.IndexByte(src[from:]+"\n", '\n')
						all = append(all, found{name, fmt.Sprintf("%s:%d: %s", name, ln, strings.TrimSpace(src[from:to])), e.Msg})
					}
				}
				mu.Unlock()
			}
		})
	}
	start := time.Now()
	for _, f := range files {
		work <- f
	}
	close(work)
	wg.Wait()
	fmt.Printf("%d files, %d lines, %.1f MB; wall %v, parse CPU %v; %d files with errors, %d errors\n",
		len(files), lines, float64(bytes)/1e6, time.Since(start).Round(time.Millisecond), parse.Round(time.Millisecond), len(bad), len(all))
	generic := regexp.MustCompile("`[^`]*`")
	groups := map[string][]found{}
	for _, e := range all {
		k := e.msg
		if !strings.HasPrefix(k, "PANIC") {
			k = generic.ReplaceAllString(k, "`_`")
		}
		groups[k] = append(groups[k], e)
	}
	keys := make([]string, 0, len(groups))
	for k := range groups {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool { return len(groups[keys[i]]) > len(groups[keys[j]]) })
	for _, k := range keys {
		g := groups[k]
		sort.Slice(g, func(i, j int) bool { return g[i].where < g[j].where })
		fmt.Printf("\n%5d  %s\n", len(g), k)
		seen := map[string]bool{}
		for _, e := range g {
			if len(seen) >= *show || seen[e.file] {
				continue
			}
			seen[e.file] = true
			fmt.Printf("         %.220s  -- %s\n", e.where, e.msg)
		}
	}
	if len(all) > 0 {
		os.Exit(1)
	}
}

func try(src string) (f *syntax.File, crash string) {
	defer func() {
		if r := recover(); r != nil {
			crash = fmt.Sprint(r, "\n", string(debug.Stack()))
		}
	}()
	return syntax.Parse(src), ""
}
