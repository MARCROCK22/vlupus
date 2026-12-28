package cache

import "github.com/MARCROCK22/vlupus/internal/sema"

// Kept returns what Keep stored under a key, nil if nothing yet.
func (f *File) Kept(key any) any {
	v, _ := f.kept.Load(key)
	return v
}

// Keep stores something that depends only on the text of the file, for as long as this
// version of it is in use.
func (f *File) Keep(key, v any) { f.kept.Store(key, v) }

// Known returns what is known about a file, without the functions that are apart from it.
// It is the same for as long as nothing else changes that matters to it.
func (s *Snapshot) Known(path string) *sema.Info { return s.check(path) }

// Checked reports whether Check has nothing left to do for a file.
func (s *Snapshot) Checked(path string) bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	e := s.infos[path]
	return e != nil && e.done.Load()
}
