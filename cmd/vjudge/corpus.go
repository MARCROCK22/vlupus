package main

import (
	"fmt"
	"hash/fnv"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// corpus is the V code to check.
type corpus struct {
	root  string
	shard string
	all   []string // every V file under root
	files []string // those of this part; the files of a folder are in the same one, but for its tests
	part  uint32   // from 0
	parts uint32
	until time.Time // when to begin nothing else
	seed  int       // the only random program to make, or -1

	names      sync.Map // of a package, what it declares
	attributes func() map[string]bool
}

// mine reports whether this part has to do something that all of them know about.
func (c *corpus) mine(what string) bool { return hash(what)%int(c.parts) == int(c.part) }

func hash(s string) int {
	h := fnv.New32a()
	h.Write([]byte(s))
	return int(h.Sum32() >> 1)
}

// knownAttributes reads in the code of V which attributes it knows.
func knownAttributes(root string) map[string]bool {
	src, _ := os.ReadFile(filepath.Join(root, "vlib", "v", "types", "checker.v"))
	_, list, _ := strings.Cut(string(src), "\nconst builtin_attribute_names = [")
	list, _, _ = strings.Cut(list, "]")
	out := map[string]bool{"if": true}
	for name := range strings.SplitSeq(list, ",") {
		if name = strings.Trim(name, " \t\r\n'"); name != "" {
			out[name] = true
		}
	}
	return out
}

// open finds the files with some extensions in the part of root that shard says.
func open(root, shard string, exts ...string) (*corpus, error) {
	c := &corpus{root: project.OnDisk(root), shard: shard}
	if _, err := fmt.Sscanf(shard, "%d/%d", &c.part, &c.parts); err != nil || c.part < 1 || c.part > c.parts {
		return nil, fmt.Errorf("bad -shard %q", shard)
	}
	c.part--
	err := filepath.WalkDir(c.root, func(p string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() && slices.Contains(exts, filepath.Ext(p)) {
			c.all = append(c.all, p)
		}
		return err
	})
	c.attributes = sync.OnceValue(func() map[string]bool { return knownAttributes(c.root) })
	slices.Sort(c.all)
	for _, p := range c.all {
		program := p
		if !strings.HasSuffix(p, "_test.v") { // each test is a program of its own
			program = filepath.Dir(p)
		}
		if c.mine(c.rel(program)) {
			c.files = append(c.files, p)
		}
	}
	return c, err
}

// level changes the files of this part for others, for all the parts to have as much to do.
// Those of a big folder are not all in the same one.
func (c *corpus) level() {
	sizes := map[string]int{} // of the files and of the folders
	total := 0
	for _, f := range c.all {
		if info, err := os.Stat(f); err == nil {
			sizes[f] = int(info.Size())
		}
		if project.IsTest(f) {
			sizes[f] += 16 << 10 // it has to run too
		}
		sizes[filepath.Dir(f)] += sizes[f]
		total += sizes[f]
	}
	units := map[string][]string{}
	for _, f := range c.all {
		unit := filepath.Dir(f)
		if sizes[unit] > total/int(4*c.parts) {
			unit = f
		}
		units[unit] = append(units[unit], f)
	}
	c.files = nil
	for _, unit := range share(c, slices.Sorted(maps.Keys(units)), func(unit string) int { return sizes[unit] }) {
		c.files = append(c.files, units[unit]...)
	}
	slices.Sort(c.files)
}

func (c *corpus) hash(path string) uint32 {
	h := fnv.New32a()
	h.Write([]byte(c.rel(path)))
	return h.Sum32()
}

// share returns the jobs of this part when they are divided by how much work each one is.
func share[T any](c *corpus, jobs []T, work func(T) int) (own []T) {
	type job struct{ n, work int }
	list := make([]job, len(jobs))
	for i, j := range jobs {
		list[i] = job{i, work(j)}
	}
	slices.SortStableFunc(list, func(a, b job) int { return b.work - a.work })
	load := make([]int, c.parts)
	var mine []int
	for _, j := range list {
		least := slices.Index(load, slices.Min(load))
		load[least] += j.work
		if least == int(c.part) {
			mine = append(mine, j.n)
		}
	}
	slices.Sort(mine)
	for _, n := range mine {
		own = append(own, jobs[n])
	}
	return own
}

func (c *corpus) rel(path string) string {
	if r, err := filepath.Rel(c.root, path); err == nil {
		return filepath.ToSlash(r)
	}
	return path
}

// each calls f for every file of the part, several at a time.
func (c *corpus) each(f func(path string)) { c.over(c.files, f) }

func (c *corpus) over(files []string, f func(path string)) {
	work := make(chan string)
	var wg sync.WaitGroup
	for range runtime.GOMAXPROCS(0) {
		wg.Go(func() {
			for p := range work {
				f(p)
			}
		})
	}
	for _, p := range files {
		work <- p
	}
	close(work)
	wg.Wait()
}

// place writes where something is as people and V count: from 1, in bytes.
func place(c *corpus, path string, l *text.Lines, off int) string {
	line, _ := l.Position(off)
	return fmt.Sprintf("%s:%d:%d", c.rel(path), line+1, off-l.Offset(line, 0)+1)
}
