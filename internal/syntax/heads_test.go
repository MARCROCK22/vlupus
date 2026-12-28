package syntax

import (
	"fmt"
	"math/rand/v2"
	"os"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"testing"
)

// TestHeads compares the two ways to parse a file: with the bodies of its functions
// apart, and all at once.
func TestHeads(t *testing.T) {
	files, rounds := []string{several, strings.ReplaceAll(several, "vtest", "test")}, 2000
	if os.Getenv("VROOT") != "" {
		files, rounds = append(files, corpus(t, 500)...), 60
	}
	seed, _ := strconv.Atoi(os.Getenv("STRESS"))
	bodies, apart, broken, other := 0, 0, 0, 0
	for n, src := range files {
		if why := unequal(Parse(src), whole(src)); why != "" {
			t.Fatalf("file %d: %s\n%s", n, why, src)
		}
		for _, d := range Parse(src).Decls {
			if d, ok := d.(*FnDecl); ok && d.Body != nil {
				bodies++
			}
		}
		if f := Heads(src); f.inside != nil {
			apart += len(f.inside.bodies)
		}
		r := rand.New(rand.NewPCG(uint64(seed), uint64(n)))
		for range rounds {
			from := r.IntN(len(src))
			to := min(len(src), from+r.IntN(20)*r.IntN(2))
			now := src[:from] + samples[r.IntN(len(samples))] + src[to:]
			all := whole(now)
			why := unequal(Parse(now), all)
			if len(all.Errors()) > 0 {
				// The parser may close a body early when something is wrong in it. It is
				// better to go on until the brace that closes it.
				broken++
				if why != "" {
					other++
				}
			} else if why != "" {
				t.Fatalf("file %d: %s with %q in place of %q in\n%s", n, why, now[from:from+len(now)-len(src)+to-from], src[from:to], src[max(0, from-300):min(len(src), from+300)])
			}
		}
	}
	t.Logf("%d of %d bodies were parsed apart; %d of %d broken files are read in another way", apart, bodies, other, broken)
	if apart < bodies*9/10 {
		t.Errorf("only %d of %d bodies were parsed apart", apart, bodies)
	}
	if other > broken/20 {
		t.Errorf("%d of %d broken files are read in another way", other, broken)
	}
}

func unequal(a, b *File) string {
	a.Fill()
	switch {
	case !slices.Equal(a.Comments(), b.Comments()):
		return "the comments are others"
	case a.Open != b.Open:
		return fmt.Sprintf("open at %d, not %d", a.Open, b.Open)
	case !slices.Equal(a.Errors(), b.Errors()):
		return fmt.Sprintf("the errors are %v, not %v", a.Errors(), b.Errors())
	}
	return unlike(reflect.ValueOf(a.Decls), reflect.ValueOf(b.Decls), 0)
}

func BenchmarkHeads(b *testing.B) {
	files := corpus(b, 100)
	n := 0
	for _, s := range files {
		n += len(s)
	}
	b.SetBytes(int64(n))
	b.ReportAllocs()
	for b.Loop() {
		for _, s := range files {
			Heads(s)
		}
	}
}
