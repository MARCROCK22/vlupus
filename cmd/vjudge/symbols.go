package main

import (
	"cmp"
	"fmt"
	"regexp"
	"runtime"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/lsp"
)

// symbols checks what lists or paints what a file has, against the parser of V.
func init() {
	tracks["symbols"] = func(c *corpus, r *report) error {
		files, err := listing(c.all)
		if err != nil {
			return err
		}
		j := &judge{c: c, r: r, files: files}
		g := j.globals()
		// Each server answers one quick request at a time.
		sessions := make(chan *session, runtime.GOMAXPROCS(0))
		for range cap(sessions) {
			s, err := newSession(c.root, nil)
			if err != nil {
				return err
			}
			j.whileLoading(s, g)
			sessions <- s
		}
		c.each(func(path string) {
			f := files[path]
			if f.wrong != "" {
				r.skip("files whose syntax V does not accept", 1)
				return
			}
			s := <-sessions
			defer func() { sessions <- s }()
			j.documentSymbols(s, f)
			j.folds(s, f)
		})
		j.workspaceSymbols(sessions, g)
		return nil
	}
}

type judge struct {
	c     *corpus
	r     *report
	files map[string]*listed
	apart string // the flags that V had for the file and vlupus does not know of
}

func (j *judge) bad(group, where, format string, args ...any) {
	if j.apart != "" {
		j.r.skip("not the same, but V was asked with other flags: "+j.apart, 1)
	} else {
		j.r.bad(group, where, format, args...)
	}
}

func (j *judge) at(f *listed, p lsp.Position) string {
	return fmt.Sprintf("%s:%d:%d", j.c.rel(f.path), p.Line+1, p.Character+1)
}

// kindNumbers has the numbers of the protocol.
var kindNumbers = map[string]int{
	"fn": 12, "foreign": 12, "method": 6, "static": 6, "required": 6, "struct": 23, "union": 23, "interface": 11, "enum": 10,
	"type": 26, "const": 14, "global": 13, "field": 8, "embed": 8, "value": 22,
}

// spaced returns code with one space for all its blanks.
func spaced(code string) string { return strings.Join(strings.Fields(code), " ") }

func packed(code string) string { return strings.Join(strings.Fields(code), "") }

// name returns how a declaration is listed: with the type of a method before.
func (f *listed) name(d *decl) string {
	name := f.text(d.name)
	switch d.kind {
	case "method", "static":
		return strings.TrimPrefix(strings.TrimPrefix(d.typ, "shared "), "&") + "." + name
	case "foreign":
		return d.typ + "." + name
	case "struct", "union", "interface", "type", "const", "global":
		for _, lang := range []string{"C.", "JS.", "WASM."} {
			if strings.HasSuffix(f.src[:d.name.from], lang) {
				return lang + name
			}
		}
	}
	return name
}

func (f *listed) detail(d *decl) string {
	switch d.kind {
	case "fn", "foreign", "method", "static", "required":
		return "fn " + spaced(f.code(d.name.to, f.tight(d.name.to, d.end)))
	case "embed":
		to := d.name.to
		if f.src[to] == '[' {
			to = f.balanced(to)
		}
		return f.src[d.at.from:to]
	case "field":
		for _, kind := range []string{"Struct", "Union"} {
			if i := strings.Index(d.typ, "Anon"+kind+"_"); i >= 0 { // V gives it a name
				from := d.name.to + strings.Index(f.src[d.name.to:], strings.ToLower(kind))
				return d.typ[:i] + f.code(from, f.balanced(from))
			}
		}
		return d.typ
	case "value":
		return ""
	case "global":
		return "__global"
	}
	return d.kind
}

// code returns a stretch of the file without its comments.
func (f *listed) code(from, to int) string {
	if !strings.Contains(f.src[from:to], "/") {
		return f.src[from:to]
	}
	var b strings.Builder
	for _, c := range f.comments {
		if c.from >= from && c.to <= to {
			b.WriteString(f.src[from:c.from] + " ")
			from = c.to
		}
	}
	return b.String() + f.src[from:to]
}

// balanced returns where the pair of brackets that opens at a place ends.
func (f *listed) balanced(at int) int {
	depth := 0
	for i := at; i < len(f.src); i++ {
		switch f.src[i] {
		case '{', '[':
			depth++
		case '}', ']':
			if depth--; depth == 0 {
				return i + 1
			}
		}
	}
	return at
}

// begin returns where a field begins with the attributes in the lines before it.
func (f *listed) begin(at int) int {
	for i := len(f.brackets) - 1; i >= 0; i-- {
		if b := f.brackets[i]; b.from < at && f.src[b.from] == '@' && b.to <= at && f.leads(b) && f.blank(b.to, at) {
			at = b.from
		}
	}
	return at
}

// shown is a symbol of a file with the one that it is in.
type shown struct {
	lsp.DocumentSymbol
	in string
}

func flatten(list []lsp.DocumentSymbol, in string) (out []shown) {
	for _, s := range list {
		out = append(append(out, shown{s, in}), flatten(s.Children, s.Name)...)
	}
	return out
}

func (j *judge) documentSymbols(s *session, f *listed) {
	var list []lsp.DocumentSymbol
	if err := s.about("textDocument/documentSymbol", f.path, &list); err != nil {
		j.r.bad("documentSymbol: fails", j.c.rel(f.path), "%v", err)
		return
	}
	got := map[lsp.Position]shown{}
	last := lsp.Position{}
	for _, x := range flatten(list, "") {
		at := x.SelectionRange.Start
		if _, twice := got[at]; twice {
			j.r.bad("documentSymbol: twice", j.at(f, at), "%s", x.Name)
		}
		if at.Line < last.Line || at.Line == last.Line && at.Character < last.Character {
			j.r.bad("documentSymbol: not in order", j.at(f, at), "%s", x.Name)
		}
		got[at], last = x, at
	}
	right := 0
	var check func(list []*decl, in string)
	check = func(list []*decl, in string) {
		for _, d := range list {
			kind, name, whole := d.kind, f.name(d), d.at
			if in != "" {
				whole.from = f.begin(whole.from)
			}
			at := f.position(d.name.from)
			x, ok := got[at]
			delete(got, at)
			if !ok {
				j.r.bad("documentSymbol: no "+kind, j.at(f, at), "%s", name)
				continue
			}
			wrong := func(what string, got, want any) {
				j.r.bad("documentSymbol: another "+what+" for "+kind, j.at(f, at), "%s: got %v, want %v", name, got, want)
				ok = false
			}
			if packed(x.Name) != packed(name) {
				wrong("name", x.Name, name)
			}
			if x.Kind != kindNumbers[kind] {
				wrong("kind", x.Kind, kindNumbers[kind])
			}
			if detail := f.detail(d); packed(x.Detail) != packed(detail) {
				wrong("detail", x.Detail, detail)
			}
			if x.in != in {
				wrong("parent", x.in, in)
			}
			if r := f.rangeOf(whole); x.Range.Start != r.Start {
				wrong("start", x.Range.Start, r.Start)
			} else if x.Range.End != r.End {
				wrong("end", x.Range.End, r.End)
			}
			if r := f.rangeOf(d.name); x.SelectionRange != r {
				wrong("selection", x.SelectionRange, r)
			}
			if ok {
				right++
			}
			check(d.children, name)
		}
	}
	check(f.decls, "")
	for at, x := range got {
		j.r.bad("documentSymbol: not a declaration", j.at(f, at), "%s", x.Name)
	}
	j.r.ok("documentSymbol: declarations", right)
}

var (
	index = regexp.MustCompile("[\\w)\\]}'\"`]$")        // what is before the bracket of an index
	fixed = regexp.MustCompile(`\][&?]*[A-Za-z][\w.]*$`) // and before that of [2]int[1, 2]
)

// folds checks that everything of several lines can be hidden, but for its last line when
// it only closes the rest.
func (j *judge) folds(s *session, f *listed) {
	var list []lsp.FoldingRange
	if err := s.about("textDocument/foldingRange", f.path, &list); err != nil {
		j.r.bad("foldingRange: fails", j.c.rel(f.path), "%v", err)
		return
	}
	type fold struct {
		to         int
		kind, what string
	}
	want := map[int]fold{} // by the first line, of which editors only show one
	add := func(s span, last int, kind, what string) {
		from, to := f.line(s.from), f.line(s.to)-last
		if to > from && to > want[from].to {
			want[from] = fold{to, kind, what}
		}
	}
	for _, b := range f.brackets {
		switch before := strings.TrimRight(f.src[:b.from], " \t"); f.src[b.from] {
		case '{':
			add(b, 1, "", "block")
		case '[':
			if line := f.src[f.starts[f.line(b.from)]:b.from]; !index.MatchString(line) || fixed.MatchString(line) {
				add(b, 1, "", "list")
			}
		case '(':
			if word := f.src[f.wordBefore(len(before)):len(before)]; word == "const" || word == "__global" {
				add(b, 1, "", "group")
			}
		}
	}
	for _, b := range f.strings {
		add(b, 1, "", "string")
	}
	run := func(list []span, kind string, joined func(a, b span) bool) {
		for i := 0; i < len(list); {
			n := i + 1
			for n < len(list) && joined(list[n-1], list[n]) {
				n++
			}
			add(span{list[i].from, f.tight0(list[n-1])}, 0, kind, kind)
			i = n
		}
	}
	run(f.imports, "imports", func(a, b span) bool { return f.blank(a.to, b.from) })
	run(f.comments, "comment", func(a, b span) bool {
		return strings.TrimSpace(f.src[a.to:b.from]) == "" && strings.Count(f.src[a.to:b.from], "\n") <= 1 && f.leads(a) && f.leads(b)
	})
	got := map[int]bool{}
	place := func(line int) string { return j.at(f, lsp.Position{Line: uint32(line)}) }
	text := func(line int) string {
		code, _, _ := strings.Cut(f.src[f.starts[line]:], "\n")
		return strings.TrimSpace(code)
	}
	right := 0
	for _, x := range list {
		from, to := int(x.StartLine), int(x.EndLine)
		w, ok := want[from]
		switch {
		case got[from]:
			j.r.bad("foldingRange: twice", place(from), "%s", text(from))
		case !ok:
			j.r.bad("foldingRange: nothing to hide", place(from), "%s", text(from))
		case to != w.to:
			j.r.bad("foldingRange: another end for "+w.what, place(from), "%s: got %d, want %d", text(from), to+1, w.to+1)
		case x.Kind != w.kind:
			j.r.bad("foldingRange: another kind", place(from), "%s: got %q, want %q", text(from), x.Kind, w.kind)
		default:
			right++
		}
		got[from] = true
	}
	for from, w := range want {
		if !got[from] {
			j.r.bad("foldingRange: no "+w.what, place(from), "%s", text(from))
		}
	}
	slices.SortFunc(list, func(a, b lsp.FoldingRange) int {
		return cmp.Or(cmp.Compare(a.StartLine, b.StartLine), cmp.Compare(b.EndLine, a.EndLine))
	})
	var open []lsp.FoldingRange
	for _, x := range list {
		for len(open) > 0 && open[len(open)-1].EndLine < x.StartLine {
			open = open[:len(open)-1]
		}
		if len(open) > 0 && open[len(open)-1].EndLine < x.EndLine {
			j.r.bad("foldingRange: overlaps another", place(int(x.StartLine)), "%s", text(int(x.StartLine)))
		}
		open = append(open, x)
	}
	j.r.ok("foldingRange: ranges", right)
}

// leads reports whether there is no code before something in its line.
func (f *listed) leads(s span) bool { return f.blank(f.starts[f.line(s.from)], s.from) }

// wordBefore returns where the word that ends at a place begins.
func (f *listed) wordBefore(at int) int {
	for at > 0 && isNamePart(f.src[at-1]) {
		at--
	}
	return at
}

// tight0 returns where a comment or an import ends without the line break.
func (f *listed) tight0(s span) int {
	return s.from + len(strings.TrimRight(f.text(s), "\r\n"))
}
