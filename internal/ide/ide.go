// Package ide answers the questions an editor asks about a snapshot: what is this,
// where is it declared, who uses it, what can come next.
//
// Everything here works on byte offsets and knows nothing about the protocol. The
// functions return nothing rather than guess when the analysis is not sure.
package ide

import (
	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Location is a stretch of a file.
type Location struct {
	File *cache.File
	Span syntax.Span
}

// Edit replaces a stretch of a file.
type Edit struct {
	Span syntax.Span
	New  string
}

// view is a checked file of a snapshot.
type view struct {
	s    *cache.Snapshot
	file *cache.File
	in   *sema.Info
}

func open(s *cache.Snapshot, path string) *view {
	f := s.File(path)
	if f == nil {
		return nil
	}
	in := s.Check(path)
	if in == nil {
		return nil
	}
	return &view{s, f, in}
}

// fmt writes a type the way this file would.
func (v *view) fmt(t sema.Type) string { return sema.Format(t, v.in.Pkg.Key) }

// locate returns where o is declared, false when no file declares it.
func locate(s *cache.Snapshot, o *sema.Object) (Location, bool) {
	if o == nil || o.Unit == nil || o.Magic {
		return Location{}, false
	}
	f := s.File(o.Unit.Path)
	if f == nil || int(o.Span.E) > len(f.Src) {
		return Location{}, false
	}
	return Location{f, o.Span}, true
}

func isWord(c byte) bool {
	return c == '_' || c >= '0' && c <= '9' || c|0x20 >= 'a' && c|0x20 <= 'z'
}
