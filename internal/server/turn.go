package server

import (
	"sync/atomic"
	"time"
)

// turn is the right to read messages, which one goroutine has at a time together with
// the state of the server that no lock guards.
//
// The one that reads a request answers it too if that is quick, because to wake up
// another goroutine takes longer. But edits and cancellations must not wait for an answer
// that turns out to be slow, so then a clock gives the turn to somebody else.
type turn struct {
	// n is odd while an answer is being made, by the goroutine that made it so.
	n       atomic.Uint64
	seen    atomic.Uint64 // n at the last tick
	ticking atomic.Bool
}

// tick is how often the clock looks. An answer keeps the turn for two ticks at most.
const tick = time.Millisecond

// begin marks the beginning of an answer. The caller has the turn until the clock takes
// it.
func (s *Server) begin() uint64 {
	n := s.turn.n.Add(1)
	if !s.turn.ticking.Load() && !s.turn.ticking.Swap(true) {
		time.AfterFunc(tick, s.tick)
	}
	return n
}

// end marks the end of the answer that began with n, and reports whether the caller
// still has the turn.
func (s *Server) end(n uint64) bool { return s.turn.n.CompareAndSwap(n, n+1) }

// tick runs while requests keep coming, and once more. It costs the requests nothing.
func (s *Server) tick() {
	t := &s.turn
	n := t.n.Load()
	if n == t.seen.Load() {
		if n%2 == 1 && s.end(n) {
			s.wg.Go(s.serve)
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
