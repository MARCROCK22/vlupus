package cache

import (
	"math/rand/v2"
	"slices"
	"testing"
)

// What is kept does not change with what is kept later, whatever its length.
func TestPieces(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	var p pieces[uint32]
	var lists, copies [][]uint32
	for range 500 {
		list := make([]uint32, r.IntN(1<<r.IntN(14)))
		for i := range list {
			list[i] = r.Uint32()
		}
		lists, copies = append(lists, list), append(copies, p.keep(list))
		if n := len(copies); n > 1 {
			_ = append(copies[n-2], 1) // not into the one that follows
		}
	}
	for i := range lists {
		if !slices.Equal(lists[i], copies[i]) {
			t.Fatalf("list %d of %d elements changed", i, len(lists[i]))
		}
	}
}
