// Package text converts between byte offsets and the line and UTF-16 column
// positions of the Language Server Protocol.
package text

import (
	"sort"
	"unicode/utf8"
)

// Lines indexes the lines of a source.
type Lines struct {
	src    string
	starts []int32
	ascii  bool
}

// NewLines indexes src.
func NewLines(src string) *Lines {
	l := &Lines{src: src, starts: make([]int32, 1, len(src)/32+1), ascii: true}
	for i := 0; i < len(src); i++ {
		if src[i] == '\n' {
			l.starts = append(l.starts, int32(i+1))
		} else if src[i] >= utf8.RuneSelf {
			l.ascii = false
		}
	}
	return l
}

// Position returns the zero-based line and UTF-16 column of a byte offset.
func (l *Lines) Position(off int) (line, col uint32) {
	off = max(0, min(off, len(l.src)))
	i := sort.Search(len(l.starts), func(i int) bool { return int(l.starts[i]) > off }) - 1
	start := int(l.starts[i])
	if l.ascii {
		return uint32(i), uint32(off - start)
	}
	n := 0
	for _, r := range l.src[start:off] {
		n += utf16Len(r)
	}
	return uint32(i), uint32(n)
}

func utf16Len(r rune) int {
	if r >= 0x10000 {
		return 2
	}
	return 1
}

// Offset returns the byte offset of a position. Positions past the end of a line
// or of the file are moved back to it, as the protocol asks.
func (l *Lines) Offset(line, col uint32) int {
	if int(line) >= len(l.starts) {
		return len(l.src)
	}
	start, end := int(l.starts[line]), len(l.src)
	if int(line)+1 < len(l.starts) {
		end = int(l.starts[line+1]) - 1
		if end > start && l.src[end-1] == '\r' {
			end--
		}
	}
	if l.ascii {
		return min(start+int(col), end)
	}
	n := 0
	for i, r := range l.src[start:end] {
		if n >= int(col) {
			return start + i
		}
		n += utf16Len(r)
	}
	return end
}
