package main

import (
	"bufio"
	"fmt"
	"os"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/MARCROCK22/vlupus/internal/lsp"
)

// listed is what the parser of V says that a file has. Places are in bytes.
type listed struct {
	path, module string
	wrong        string // why V does not accept its syntax
	src          string
	starts       []int // of its lines
	decls        []*decl
	brackets     []span // those of attributes, and the others that take several lines
	strings      []span // that take several lines
	comments     []span
	imports      []span
}

type span struct{ from, to int }

// decl is a declaration.
type decl struct {
	kind     string // as symbols/parser.v calls it
	at       span
	name     span
	end      int    // of the signature
	typ      string // of a field, or of the receiver of a method
	children []*decl
}

// readListing reads what symbols/parser.v prints.
func readListing(path string) (map[string]*listed, error) {
	in, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer in.Close()
	files := map[string]*listed{}
	var f *listed
	lines := bufio.NewScanner(in)
	lines.Buffer(nil, 1<<24)
	for lines.Scan() {
		row := strings.Split(lines.Text(), "\t")
		var n [8]int
		for i := range min(len(row), len(n)) {
			n[i], _ = strconv.Atoi(row[i])
		}
		switch row[0] {
		case "F":
			src, err := os.ReadFile(row[1])
			if err != nil {
				return nil, err
			}
			f = &listed{path: row[1], wrong: row[2], src: string(src), module: "main", starts: []int{0}}
			for i := range len(f.src) {
				if f.src[i] == '\n' {
					f.starts = append(f.starts, i+1)
				}
			}
			files[f.path] = f
		case "M":
			f.module = strings.TrimPrefix(row[1], "@")
		case "B":
			f.brackets = append(f.brackets, span{n[1], n[2]})
		case "S":
			f.strings = append(f.strings, span{n[1], n[2]})
		case "C":
			f.comments = append(f.comments, span{n[1], n[2]})
		case "I":
			f.imports = append(f.imports, span{n[1], f.tight(n[1], n[2])})
		case "D":
			d := &decl{kind: row[2], at: span{n[3], n[4]}, end: n[6], typ: row[7]}
			d.at.to = f.tight(d.at.from, d.at.to)
			switch at := n[5]; d.kind {
			case "struct", "union", "interface": // the place is that of the keyword
				d.name = f.word(at + len(d.kind))
			case "foreign", "type", "const", "global", "embed":
				d.name = f.word(at)
			default:
				d.name = f.one(at)
			}
			if n[1] == 0 {
				f.decls = append(f.decls, d)
			} else {
				up := f.decls[len(f.decls)-1]
				up.children = append(up.children, d)
			}
		default:
			return nil, fmt.Errorf("%s: strange line %q", path, lines.Text())
		}
	}
	for _, f := range files {
		slices.SortFunc(f.brackets, func(a, b span) int { return a.from - b.from })
	}
	return files, lines.Err()
}

func (f *listed) text(s span) string { return f.src[s.from:s.to] }

// blank reports whether there is nothing but white space, semicolons and comments.
func (f *listed) blank(from, to int) bool { return f.tight(from, to) == from }

// tight returns where a stretch ends without the blanks at its end.
func (f *listed) tight(from, to int) int {
	for {
		to = from + len(strings.TrimRight(f.src[from:to], " \t\r\n;"))
		i, _ := slices.BinarySearchFunc(f.comments, to, func(c span, to int) int { return c.from - to })
		if i == 0 || f.comments[i-1].from < from || f.comments[i-1].to < to {
			return to
		}
		to = f.comments[i-1].from
	}
}

// one returns the name or the operator at a place.
func (f *listed) one(at int) span {
	to := at
	for to < len(f.src) && isNamePart(f.src[to]) {
		to++
	}
	if to > at {
		return span{at, to}
	}
	end := strings.IndexAny(f.src[at:], "( \t") // of an operator
	if f.src[at] == '[' {
		end = strings.IndexByte(f.src[at:], '(')
	}
	return span{at, at + len(strings.TrimRight(f.src[at:at+max(end, 0)], " \t"))}
}

// word returns the last part of the name with dots that follows a place, as that of C.foo.
func (f *listed) word(at int) span {
	for f.src[at] == ' ' || f.src[at] == '\t' {
		at++
	}
	s := f.one(at)
	for s.to < len(f.src) && f.src[s.to] == '.' {
		s = f.one(s.to + 1)
	}
	return s
}

func isNamePart(c byte) bool {
	return c == '_' || c == '@' || c >= '0' && c <= '9' || c|0x20 >= 'a' && c|0x20 <= 'z' || c >= utf8.RuneSelf
}

// position counts as the protocol does.
func (f *listed) position(off int) lsp.Position {
	line, found := slices.BinarySearch(f.starts, off)
	if !found {
		line--
	}
	col := 0
	for _, r := range f.src[f.starts[line]:off] {
		if col++; r > 0xffff {
			col++
		}
	}
	return lsp.Position{Line: uint32(line), Character: uint32(col)}
}

func (f *listed) rangeOf(s span) lsp.Range {
	return lsp.Range{Start: f.position(s.from), End: f.position(s.to)}
}

func (f *listed) line(off int) int { return int(f.position(off).Line) }
