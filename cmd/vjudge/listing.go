package main

import (
	"bufio"
	"bytes"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"unicode/utf8"

	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/syntax"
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
	names        []name
}

// name is one of those in the code.
type name struct {
	span
	kind string // of what it declares there, "" if nothing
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

// listing returns what $LISTER, which symbols.sh builds, says about some files.
func listing(paths []string, what ...string) (map[string]*listed, error) {
	parts := make([]map[string]*listed, runtime.GOMAXPROCS(0))
	errs := make([]error, len(parts))
	var wg sync.WaitGroup
	for i := range parts {
		wg.Go(func() {
			var mine []string
			for n := i; n < len(paths); n += len(parts) {
				mine = append(mine, paths[n])
			}
			names := filepath.Join(os.TempDir(), fmt.Sprintf("files%d%s.txt", i, strings.Join(what, "")))
			if errs[i] = os.WriteFile(names, []byte(strings.Join(mine, "\n")), 0o644); errs[i] != nil {
				return
			}
			cmd := exec.Command(os.Getenv("LISTER"), append([]string{names}, what...)...)
			cmd.Stderr = os.Stderr
			out, err := cmd.Output()
			if err != nil {
				errs[i] = err
				return
			}
			parts[i], errs[i] = readListing(out)
		})
	}
	wg.Wait()
	files := map[string]*listed{}
	for i := range parts {
		if errs[i] != nil {
			return nil, errs[i]
		}
		maps.Copy(files, parts[i])
	}
	if len(files) != len(paths) {
		return nil, fmt.Errorf("the listing has %d files, not %d", len(files), len(paths))
	}
	return files, nil
}

// readListing reads what symbols/parser.v prints.
func readListing(out []byte) (map[string]*listed, error) {
	files := map[string]*listed{}
	var f *listed
	lines := bufio.NewScanner(bytes.NewReader(out))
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
		case "N":
			f.names = append(f.names, name{span{n[1], n[2]}, row[3]})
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
			return nil, fmt.Errorf("strange line %q in the listing", lines.Text())
		}
	}
	for _, f := range files {
		slices.SortFunc(f.brackets, func(a, b span) int { return a.from - b.from })
		f.guards()
	}
	return files, lines.Err()
}

// guards adds what the conditions of a dynamic query declare, { if name := filter.name { ... } },
// that the parser of V keeps in another way: its checker finds there what the uses name.
func (f *listed) guards() {
	if len(f.names) == 0 || !strings.Contains(f.src, "dynamic") {
		return
	}
	in := 0 // where the last of these conditions ends
	for _, d := range syntax.Parse(f.src).Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.MapLit:
				if n.Orm {
					in = n.End()
				}
			case *syntax.Guard:
				for _, v := range n.Vars {
					if i := slices.IndexFunc(f.names, func(n name) bool { return n.from == v.Pos() }); i >= 0 && v.Pos() < in {
						f.names[i].kind = "variable"
					}
				}
			}
			return true
		})
	}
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
