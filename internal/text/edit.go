package text

import "slices"

// Edit returns the lines of the text after what is between from and to becomes added.
// src is that new text. l cannot be Patched.
func (l *Lines) Edit(src string, from, to int, added string) *Lines {
	n := NewLines(added)
	line, _ := slices.BinarySearch(l.starts, int32(from)+1) // the first line that begins after from
	next, _ := slices.BinarySearch(l.starts, int32(to)+1)
	out := &Lines{src: src, starts: make([]int32, 0, line+len(n.starts)-1+len(l.starts)-next), ascii: l.ascii && n.ascii}
	out.starts = append(out.starts, l.starts[:line]...)
	for _, at := range n.starts[1:] {
		out.starts = append(out.starts, at+int32(from))
	}
	by := int32(len(src) - len(l.src))
	for _, at := range l.starts[next:] {
		out.starts = append(out.starts, at+by)
	}
	return out
}

// Patch is a stretch of a text that has something else in its place. Both begin at the
// beginning of a line, and end at the end of one.
type Patch struct {
	From, To int // in the text
	Lines    *Lines
}

// patch is where a Patch is in the new text.
type patch struct {
	lines *Lines
	at    int // where it begins
	end   int
	line  uint32 // the first of its lines
	shift int    // how much what follows has moved
	moved uint32 // the same in lines
}

// Patched returns the lines of the text with some stretches of it changed, which come
// in order. It only looks at those. l cannot be Patched.
func (l *Lines) Patched(list []Patch) *Lines {
	out := &Lines{base: l, patches: make([]patch, len(list))}
	shift, moved := 0, uint32(0)
	for i, p := range list {
		first, _ := l.Position(p.From)
		last, _ := l.Position(p.To)
		x := patch{lines: p.Lines, at: p.From + shift, line: first + moved}
		x.end = x.at + len(p.Lines.src)
		shift = x.end - p.To
		moved += uint32(len(p.Lines.starts)-1) - (last - first)
		x.shift, x.moved = shift, moved
		out.patches[i] = x
	}
	return out
}

func (l *Lines) patchedPosition(off int) (line, col uint32) {
	if n := len(l.patches); n > 0 {
		off = min(off, len(l.base.src)+l.patches[n-1].shift)
	}
	for i := range slices.Backward(l.patches) {
		p := &l.patches[i]
		if off == p.end+1 && l.base.src[p.end-p.shift] == '\r' { // it is still on the last line of the patch
			line, col = p.lines.Position(p.end - p.at)
			return line + p.line, col + 1
		} else if off > p.end {
			line, col = l.base.Position(off - p.shift)
			return line + p.moved, col
		} else if off >= p.at {
			line, col = p.lines.Position(off - p.at)
			return line + p.line, col
		}
	}
	return l.base.Position(off)
}

func (l *Lines) patchedOffset(line, col uint32) int {
	for i := range slices.Backward(l.patches) {
		p := &l.patches[i]
		if line >= p.line+uint32(len(p.lines.starts)) {
			return l.base.Offset(line-p.moved, col) + p.shift
		} else if line >= p.line {
			return p.lines.Offset(line-p.line, col) + p.at
		}
	}
	return l.base.Offset(line, col)
}
