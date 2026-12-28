package cache

import (
	"slices"
	"sort"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/project"
)

// modules is what the files of a project can import.
type modules struct {
	all    []project.Module // in the order of project.Modules
	byName []project.Module // by what comes after the last dot
	names  []string         // of byName
}

// Modules lists the modules a file in dir can import.
func (s *state) Modules(dir string) []project.Module { return s.importable(dir).all }

// ModulesNamed lists those of Modules whose own name begins with prefix, by name.
func (s *state) ModulesNamed(dir, prefix string) []project.Module {
	m := s.importable(dir)
	from := sort.SearchStrings(m.names, prefix)
	to := from
	for to < len(m.names) && strings.HasPrefix(m.names[to], prefix) {
		to++
	}
	return m.byName[from:to]
}

func (s *state) importable(dir string) *modules {
	root := project.Root(s, dir)
	s.disk.mu.Lock()
	defer s.disk.mu.Unlock()
	if m, ok := s.disk.modules[root]; ok {
		return m
	}
	m := &modules{all: (&project.Resolver{Config: s.Config, FS: reader{s, s.disk}}).Modules(dir)}
	m.byName = slices.Clone(m.all)
	slices.SortStableFunc(m.byName, func(a, b project.Module) int { return strings.Compare(a.Name(), b.Name()) })
	for _, x := range m.byName {
		m.names = append(m.names, x.Name())
	}
	s.disk.modules[root] = m
	return m
}
