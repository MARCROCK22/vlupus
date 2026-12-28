// Package text converts between byte offsets and the line and UTF-16 column
// positions of the Language Server Protocol.
package text

import (
	"math/bits"
	"strings"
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
	l := &Lines{src: src, starts: make([]int32, 1, strings.Count(src, "\n")+1)}
	var all uint64 // the bytes of src, eight at a time and one over another
	i := 0
	for ; i+8 <= len(src); i += 8 {
		w := word(src[i:])
		all |= w
		// Only the bytes that are a line feed get their top bit.
		w ^= '\n' * (tops >> 7)
		for ends := ^((w&^tops + ^uint64(tops)) | w) & tops; ends != 0; ends &= ends - 1 {
			l.starts = append(l.starts, int32(i+bits.TrailingZeros64(ends)/8+1))
		}
	}
	for ; i < len(src); i++ {
		all |= uint64(src[i])
		if src[i] == '\n' {
			l.starts = append(l.starts, int32(i+1))
		}
	}
	l.ascii = all&tops == 0
	return l
}

// tops has the top bit of each byte, which no ASCII character has.
const tops = 0x8080808080808080

// word returns the first eight bytes of s, the first one in the lowest bits.
func word(s string) uint64 {
	b := s[:8]
	return uint64(b[0]) | uint64(b[1])<<8 | uint64(b[2])<<16 | uint64(b[3])<<24 |
		uint64(b[4])<<32 | uint64(b[5])<<40 | uint64(b[6])<<48 | uint64(b[7])<<56
}

// Source returns the text that l indexes.
func (l *Lines) Source() string { return l.src }

// Edit returns the index of the text with another stretch in the place of the one between
// two offsets. The lines around it are not searched again.
func (l *Lines) Edit(from, to int, with string) *Lines {
	before := l.starts[:l.search(0, len(l.starts), from)+1]
	after := l.starts[l.search(0, len(l.starts), to)+1:]
	n := &Lines{
		src:    l.src[:from] + with + l.src[to:],
		starts: make([]int32, 0, len(before)+strings.Count(with, "\n")+len(after)),
		ascii:  l.ascii && asciiLen(with) == len(with),
	}
	n.starts = append(n.starts, before...)
	for i := range len(with) {
		if with[i] == '\n' {
			n.starts = append(n.starts, int32(from+i+1))
		}
	}
	for _, s := range after {
		n.starts = append(n.starts, s+int32(len(with)-(to-from)))
	}
	return n
}

// asciiLen returns the length of an ASCII prefix of s, which is all of it when s is
// ASCII and may be shorter than the longest one otherwise.
func asciiLen(s string) int {
	i := 0
	for ; i+8 <= len(s); i += 8 {
		if word(s[i:])&tops != 0 {
			return i
		}
	}
	for ; i < len(s) && s[i] < utf8.RuneSelf; i++ {
	}
	return i
}

// Position returns the zero-based line and UTF-16 column of a byte offset.
func (l *Lines) Position(off int) (line, col uint32) {
	off = max(0, min(off, len(l.src)))
	i := l.search(0, len(l.starts), off)
	start := int(l.starts[i])
	if l.ascii {
		return uint32(i), uint32(off - start)
	}
	return uint32(i), uint32(units(l.src[start:off]))
}

// search returns the line of off, which is one of those from lo to hi-1.
func (l *Lines) search(lo, hi, off int) int {
	for hi-lo > 1 {
		mid := int(uint(lo+hi) / 2)
		if int(l.starts[mid]) <= off {
			lo = mid
		} else {
			hi = mid
		}
	}
	return lo
}

// units returns the length of s in UTF-16.
func units(s string) int {
	n := asciiLen(s)
	for _, r := range s[n:] {
		n += utf16Len(r)
	}
	return n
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
	text := l.src[start:end]
	n := asciiLen(text)
	if int(col) <= n {
		return start + int(col)
	}
	start += n
	for i, r := range text[n:] {
		if n >= int(col) {
			return start + i
		}
		n += utf16Len(r)
	}
	return end
}

// Cursor is a faster Position for offsets that are near each other, such as those of
// a list in order. It belongs to one goroutine.
type Cursor struct {
	l    *Lines
	line int // of the last offset
	// Where the last column was counted up to, and that column. Lines can be long.
	off, col int
}

// Cursor returns a cursor at the beginning.
func (l *Lines) Cursor() Cursor { return Cursor{l: l} }

// Position returns the same as that of Lines.
func (c *Cursor) Position(off int) (line, col uint32) {
	l := c.l
	off = max(0, min(off, len(l.src)))
	if i := c.near(off); i != c.line || off < c.off {
		c.line, c.off, c.col = i, int(l.starts[i]), 0
	}
	if l.ascii {
		return uint32(c.line), uint32(off - int(l.starts[c.line]))
	}
	n := c.col + units(l.src[c.off:off])
	if off == len(l.src) || utf8.RuneStart(l.src[off]) { // half a character counts by itself
		c.off, c.col = off, n
	}
	return uint32(c.line), uint32(n)
}

// near finds the line of off in steps that double, from the last line.
func (c *Cursor) near(off int) int {
	starts := c.l.starts
	lo, hi := c.line, c.line+1
	for step := 1; hi < len(starts) && int(starts[hi]) <= off; step *= 2 {
		lo, hi = hi, hi+step
	}
	for step := 1; int(starts[lo]) > off; step *= 2 { // the first line starts at 0
		lo, hi = max(0, lo-step), lo
	}
	return c.l.search(lo, min(hi, len(starts)), off)
}
