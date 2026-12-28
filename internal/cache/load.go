package cache

import (
	"bytes"
	"io"
	"os"
	"path/filepath"

	"github.com/MARCROCK22/vlupus/internal/project"
)

// Warm loads at once the packages that the check of a file needs: that of the file,
// builtin and what it imports. The check finds out one by one, and would wait for each.
func (s *Snapshot) Warm(path string) {
	f := s.File(path)
	if f == nil || !IsSource(path) {
		return
	}
	target := s.Config.Target.For(filepath.Base(path))
	v := view{s, target}
	load := []func(){
		func() { s.World(target) },
		func() { s.PackageOf(path) },
	}
	for _, im := range f.Unit().Imports {
		load = append(load, func() { v.Package(v.resolve(filepath.Dir(path), im.Path)) })
	}
	Parallel(len(load), func(i int) { load[i]() })
}

// Module implements project.FS. It is asked about every folder that can be imported, so
// it reads the beginning of a file and does not keep it.
func (s *Snapshot) Module(path string) string {
	s.mu.Lock()
	f, known := s.files[path]
	s.mu.Unlock()
	if known {
		if f == nil {
			return ""
		}
		return project.Clause(f.Src)
	}
	file, err := os.Open(path)
	if err != nil {
		return ""
	}
	defer file.Close()
	b := make([]byte, 4096)
	n, err := io.ReadFull(file, b)
	b = b[:n]
	if err != nil { // that was all
		return project.Clause(string(b))
	}
	// The last line may go on.
	if name := project.Clause(string(b[:bytes.LastIndexByte(b, '\n')+1])); name != "" {
		return name
	}
	rest, _ := io.ReadAll(file)
	return project.Clause(string(append(b, rest...)))
}
