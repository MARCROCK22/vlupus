package main

import (
	"fmt"
	"hash/fnv"
	"io/fs"
	"path/filepath"
	"runtime"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// corpus is the V code to check.
type corpus struct {
	root  string
	all   []string // every V file under root
	files []string // those of this part; the files of a folder are in the same one
	tests []string // the .vv files of this part, which V is tested with and may be wrong
}

func open(root, shard string) (*corpus, error) {
	var part, parts uint32
	if _, err := fmt.Sscanf(shard, "%d/%d", &part, &parts); err != nil || part < 1 || part > parts {
		return nil, fmt.Errorf("bad -shard %q", shard)
	}
	c := &corpus{root: project.OnDisk(root)}
	err := filepath.WalkDir(c.root, func(p string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		h := fnv.New32a()
		h.Write([]byte(filepath.ToSlash(c.rel(filepath.Dir(p)))))
		mine := h.Sum32()%parts == part-1
		switch filepath.Ext(p) {
		case ".v", ".vsh":
			c.all = append(c.all, p)
			if mine {
				c.files = append(c.files, p)
			}
		case ".vv":
			if h.Write([]byte(filepath.Base(p))); h.Sum32()%parts == part-1 { // most are in the same folder
				c.tests = append(c.tests, p)
			}
		}
		return nil
	})
	return c, err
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
