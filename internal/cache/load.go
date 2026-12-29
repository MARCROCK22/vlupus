package cache

import (
	"io"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"unsafe"

	"github.com/MARCROCK22/vlupus/internal/project"
)

// Warm loads at once the packages that the check of a file needs: that of the file,
// builtin and what it imports. The check finds out one by one, and would wait for each.
func (s *state) Warm(path string) {
	f := s.File(path)
	if f == nil || !IsSource(path) {
		return
	}
	dir, target := filepath.Dir(path), s.target(path)
	v := view{s, target}
	load := []func(){
		func() { f.Unit() }, // nothing takes longer in a big file
		func() { s.World(target) },
		func() { home, _ := s.Spread(dir); v.Package(home) },
	}
	for _, name := range imports(f.Text()) {
		load = append(load, func() { v.Package(v.resolve(dir, name)) })
	}
	Parallel(len(load), func(i int) { load[i]() })
}

// WarmUsers gets ready to look for what a file declares or names in those below roots. When
// they are more than most, it is only for those that can use what the file declares, and for
// none if these are still too many. It asks now and then whether to go on.
func (s *Snapshot) WarmUsers(path string, roots []string, most int, goOn func() bool) {
	if !IsSource(path) || !goOn() {
		return
	}
	s.mu.Lock()
	done := s.warm[path]
	s.mu.Unlock()
	if done {
		return
	}
	w, p, _ := s.packageOf(path)
	if p == nil {
		return
	}
	w.Hidden(p.Dir)
	files := s.Sources(roots)
	if len(files) > most && !IsSource(p.Key) {
		files = s.Users(files, p.Dir)
	}
	if len(files) <= most {
		var stop atomic.Bool
		Parallel(len(files), func(i int) {
			if stop.Load() || !goOn() {
				stop.Store(true)
				return
			}
			s.info(files[i])
		})
		if stop.Load() {
			return
		}
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.warm == nil {
		s.warm = map[string]bool{}
	}
	s.warm[path] = true
}

// imports returns what the lines of a text seem to import. It does not wait for the
// tree, and to be wrong only means to load a package for nothing.
func imports(src string) (paths []string) {
	for line := range strings.Lines(src) {
		if rest, ok := strings.CutPrefix(line, "import "); ok {
			rest = strings.TrimLeft(rest, " \t")
			end := strings.IndexAny(rest, " \t\r\n{/;")
			if end < 0 {
				end = len(rest)
			}
			if end > 0 {
				paths = append(paths, rest[:end])
			}
		}
	}
	return paths
}

// heads has room for the beginning of a file, for Head.
var heads = sync.Pool{New: func() any { return new([4096]byte) }}

// Head implements project.FS. It is asked about every folder that can be imported, so
// it reads the beginning of a file and does not keep it.
func (s *state) Head(path string) project.Head {
	s.mu.Lock()
	f, known := s.files[path]
	s.mu.Unlock()
	if known {
		if f == nil {
			return project.Head{}
		}
		return project.ReadHead(f.Text())
	}
	file, err := os.Open(path)
	if err != nil {
		return project.Head{}
	}
	defer file.Close()
	b := heads.Get().(*[4096]byte)
	defer heads.Put(b)
	n, err := io.ReadFull(file, b[:])
	head := unsafe.String(&b[0], n) // not to be kept
	if err == nil {                 // there is more, and the last line may go on
		head = head[:strings.LastIndexByte(head, '\n')+1]
	}
	if h := project.ReadHead(head); h.Module != "" || err != nil {
		h.Module = strings.Clone(h.Module)
		return h
	}
	rest, _ := io.ReadAll(file)
	return project.ReadHead(string(b[:]) + string(rest))
}
