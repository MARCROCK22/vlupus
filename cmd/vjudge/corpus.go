package main

import (
	"cmp"
	"fmt"
	"hash/fnv"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// corpus is the V code to check.
type corpus struct {
	root  string
	all   []string // every V file under root
	files []string // those of this part; the files of a folder are in the same one
	shard string   // as the flag has it

	part, parts uint32
}

// mine reports whether this part has to deal with what is called key.
func (c *corpus) mine(key string) bool {
	h := fnv.New32a()
	h.Write([]byte(key))
	return h.Sum32()%c.parts == c.part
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
	slices.Sort(c.all)
	for _, p := range c.all {
		if c.mine(c.rel(filepath.Dir(p))) {
			c.files = append(c.files, p)
		}
	}
	return c, err
}

// share changes the files of this part for others, for all the parts to have as much to do.
// Those of a big folder are not all in the same one.
func (c *corpus) share() {
	folders, sizes := map[string]int64{}, map[string]int64{}
	var total int64
	for _, f := range c.all {
		if info, err := os.Stat(f); err == nil {
			sizes[f] = info.Size()
		}
		if project.IsTest(f) {
			sizes[f] += 4 << 10 // it has to run too
		}
		folders[filepath.Dir(f)] += sizes[f]
		total += sizes[f]
	}
	units := map[string][]string{}
	for _, f := range c.all {
		unit := filepath.Dir(f)
		if folders[unit] > total/int64(4*c.parts) {
			unit = f
			folders[f] = sizes[f]
		}
		units[unit] = append(units[unit], f)
	}
	c.files = nil
	load := make([]int64, c.parts)
	for _, unit := range slices.SortedFunc(maps.Keys(units), func(a, b string) int {
		return cmp.Or(cmp.Compare(folders[b], folders[a]), cmp.Compare(a, b))
	}) {
		i := slices.Index(load, slices.Min(load))
		load[i] += folders[unit]
		if i == int(c.part) {
			c.files = append(c.files, units[unit]...)
		}
	}
	slices.Sort(c.files)
}

func (c *corpus) rel(path string) string {
	if r, err := filepath.Rel(c.root, path); err == nil {
		return filepath.ToSlash(r)
	}
	return path
}

// each calls f for every file of the part, several at a time.
func (c *corpus) each(f func(path string)) {
	work := make(chan string)
	var wg sync.WaitGroup
	for range runtime.GOMAXPROCS(0) {
		wg.Go(func() {
			for p := range work {
				f(p)
			}
		})
	}
	for _, p := range c.files {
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
