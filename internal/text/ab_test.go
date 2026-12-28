package text

import (
	"math/bits"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func linesByLine(src string) *Lines {
	l := &Lines{src: src, starts: make([]int32, 1, strings.Count(src, "\n")+1), ascii: asciiLen(src) == len(src)}
	for at := 0; ; {
		i := strings.IndexByte(src[at:], '\n')
		if i < 0 {
			return l
		}
		at += i + 1
		l.starts = append(l.starts, int32(at))
	}
}

func linesNoGuess(src string) *Lines {
	starts := make([]int32, strings.Count(src, "\n")+2)
	n := 1
	var all uint64
	i := 0
	for ; i+8 <= len(src); i += 8 {
		w := word(src[i:])
		all |= w
		w ^= '\n' * (tops >> 7)
		ends := ^((w&^tops + ^uint64(tops)) | w) & tops
		starts[n] = int32(i + bits.TrailingZeros64(ends)/8 + 1)
		n += int((ends | -ends) >> 63)
		for ends &= ends - 1; ends != 0; ends &= ends - 1 {
			starts[n] = int32(i + bits.TrailingZeros64(ends)/8 + 1)
			n++
		}
	}
	for ; i < len(src); i++ {
		all |= uint64(src[i])
		if src[i] == '\n' {
			starts[n] = int32(i + 1)
			n++
		}
	}
	return &Lines{src: src, starts: starts[:n], ascii: all&tops == 0}
}

func BenchmarkAB(b *testing.B) {
	raw, err := os.ReadFile(filepath.Join(os.Getenv("PROJECT"), os.Getenv("FILE")))
	if err != nil {
		b.Skip("PROJECT and FILE are not set")
	}
	src := string(raw)
	for _, v := range []struct {
		name string
		f    func(string) *Lines
	}{{"byline", linesByLine}, {"onepass", NewLines}, {"noguess", linesNoGuess}} {
		if got, want := v.f(src), linesByLine(src); !slices.Equal(got.starts, want.starts) || got.ascii != want.ascii {
			b.Fatal(v.name, "is wrong")
		}
		b.Run(v.name, func(b *testing.B) {
			for b.Loop() {
				v.f(src)
			}
		})
	}
}
