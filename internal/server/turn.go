package server

import (
	"sync/atomic"
	"time"
)

// turn is the right to read messages, which one goroutine has at a time together with
// the state of the server that no lock guards.
//
// The one that reads a request also answers it, because to wake up another goroutine
// takes longer than most answers. But edits and cancellations must not wait for a slow
// one, so then somebody else reads on. The goroutine that is about to do something slow
// passes its turn on by itself, and a clock takes it from one that turned out to be slow.
type turn struct {
	next func() // what the goroutine that gets the turn runs, which is serve
	// n is odd while an answer is being made, by the goroutine that made it so.
	n       atomic.Uint64
	seen    atomic.Uint64 // n at the last tick
	ticking atomic.Bool
}

var variant string

// tick is how often the clock looks. An answer keeps the turn for two ticks at most.
const tick = time.Millisecond

// begin marks the beginning of an answer. The caller has the turn until pass, or until
// the clock takes it.
func (s *Server) begin() uint64 {
	n := s.turn.n.Add(1)
	if variant != "noclock" && !s.turn.ticking.Load() && !s.turn.ticking.Swap(true) {
		time.AfterFunc(tick, s.tick)
	}
	return n
}

// end marks the end of the answer that began with n, and reports whether the caller
// still has the turn.
func (s *Server) end(n uint64) bool { return s.turn.n.CompareAndSwap(n, n+1) }

// pass lets another goroutine read while the caller goes on with its answer.
func (s *Server) pass(n uint64) {
	if s.end(n) {
		s.wg.Go(s.turn.next)
	}
}

// tick runs while requests keep coming, and once more. It costs the requests nothing.
func (s *Server) tick() {
	t := &s.turn
	n := t.n.Load()
	if n == t.seen.Load() {
		if n%2 == 1 {
			s.pass(n)
		}
		t.ticking.Store(false)
		// A request that began just before may have relied on this tick to go on.
		if t.n.Load() == n || t.ticking.Swap(true) {
			return
		}
	}
	t.seen.Store(n)
	time.AfterFunc(tick, s.tick)
}
