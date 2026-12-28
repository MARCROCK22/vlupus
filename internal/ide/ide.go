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

// view is a checked file of a snapshot, or the code around a place in it.
type view struct {
	s    *cache.Snapshot
	file *cache.File
	in   *sema.Info
}

// open returns all of a file as it is now.
func open(s *cache.Snapshot, path string) *view {
	s = s.Exact()
	f, in := s.File(path), s.Check(path)
	if f == nil || in == nil {
		return nil
	}
	return &view{s, f, in}
}

// look returns the code around off, and which place that is in the text of its unit.
// It is all that has to be analyzed after an edit, but where things are in that text
// has to go through here.
func look(s *cache.Snapshot, path string, off int) (*view, int) {
	f := s.File(path)
	if f == nil {
		return nil, 0
	}
	in, at := s.Look(path, off)
	if in == nil {
		return nil, 0
	}
	return &view{s, f, in}, at
}

// lookAsBuilt is look, but code for another platform is read as such.
func lookAsBuilt(s *cache.Snapshot, path string, off int) (*view, int) {
	v, at := look(s, path, off)
	if v == nil {
		return nil, 0
	}
	if t, ok := v.in.Foreign(at); ok {
		if in := s.CheckFor(path, t); in != nil {
			s = s.Exact()
			return &view{s, s.File(path), in}, off
		}
	}
	return v, at
}

// near is look for what is only going to ask about the code at that place.
func near(s *cache.Snapshot, path string, off int) (*view, int) {
	v, at := look(s, path, off)
	if v != nil {
		v.in = v.in.Near(at)
	}
	return v, at
}

// here returns where a stretch of the unit is now in the file.
func (v *view) here(sp syntax.Span) syntax.Span {
	_, at, _ := v.s.Here(v.in.Unit, sp)
	return at
}

// fmt writes a type the way this file would.
func (v *view) fmt(t sema.Type) string { return sema.Format(t, v.in.Pkg) }

// locate returns where o is declared, false when no file declares it.
func locate(s *cache.Snapshot, o *sema.Object) (Location, bool) {
	if o == nil || o.Unit == nil || o.Magic {
		return Location{}, false
	}
	f, at, ok := s.Here(o.Unit, o.Span)
	return Location{f, at}, ok
}

func isWord(c byte) bool {
	return c == '_' || c >= '0' && c <= '9' || c|0x20 >= 'a' && c|0x20 <= 'z'
}
