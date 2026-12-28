package cache

// Kept returns what Keep stored under a key, nil if nothing yet.
func (f *File) Kept(key any) any {
	v, _ := f.kept.Load(key)
	return v
}

// Keep stores something that depends only on the text of the file, for as long as this
// version of it is in use.
func (f *File) Keep(key, v any) { f.kept.Store(key, v) }

// Checked reports whether Check has nothing left to do for a file.
func (s *Snapshot) Checked(path string) bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	e := s.infos[path]
	return e != nil && e.done.Load()
}
