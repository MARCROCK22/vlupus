package text

import "slices"

// Edit returns the lines of the text after what is between from and to becomes added.
// src is that new text.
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
