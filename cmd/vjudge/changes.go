package main

import (
	"bytes"
	"cmp"
	"fmt"
	"hash/fnv"
	"os"
	"os/exec"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// tokens-changes takes the code of each file with one token less, with one twice or with
// two in the other order, and compares what vlupus and V make of it. Every separator is
// taken out; of the other tokens, some of each declaration are changed, and those that are
// in a place where no other has been.
func init() {
	tracks["tokens-changes"] = func(c *corpus, r *report) error {
		j := &changer{report: r, c: c, places: map[string]int{}, done: map[uint64]bool{}}
		start := time.Now()
		c.each(j.file)
		fixtures, err := open(c.root, c.shard, ".vv")
		if err != nil {
			return err
		}
		fixtures.each(j.mend)
		fmt.Printf("the parsers take %v\n", time.Since(start).Round(time.Second))
		return j.ask()
	}
}

type changer struct {
	*report
	c      *corpus
	mu     sync.Mutex
	places map[string]int  // how many changes there are in each kind of place
	done   map[uint64]bool // the changes of the same text that there are already
	doubts []*doubtful
	whole  []*doubtful // each has one, that no copy can have
}

// patch is some text instead of another.
type patch struct {
	what    string // the change, the token and what it belongs to
	at, end int
	text    string
}

// lexeme is a token and the node that it belongs to.
type lexeme struct {
	pos, end int
	kind     syntax.Kind
	in       string
}

func (j *changer) file(path string) {
	src, err := os.ReadFile(path)
	if err != nil {
		j.bad("unreadable", j.c.rel(path), "%v", err)
		return
	}
	f := syntax.Parse(string(src))
	if len(f.Errors()) > 0 {
		j.mend(path)
		return
	}
	b := &batch{changer: j, path: path, src: f.Src, at: text.NewLines(f.Src), asked: map[string]int{}, doubts: doubtful{path: path, src: f.Src, cut: len(f.Src)}}
	if i := slices.IndexFunc(f.Decls, isStatement); i >= 0 {
		b.doubts.cut = f.Decls[i].Pos()
	}
	if f.Module != nil {
		b.head = f.Module.Text(f.Src) + "\n\n"
	}
	for _, d := range f.Decls {
		switch d.(type) {
		case *syntax.ModuleDecl, *syntax.HashStmt, *syntax.EmptyStmt:
			continue
		}
		b.decl(d)
	}
	b.judge()
	if len(b.doubts.list) > 0 {
		j.mu.Lock()
		j.doubts = append(j.doubts, &b.doubts)
		j.mu.Unlock()
	}
}

// isStatement reports whether what is at the top level of a file is a statement of a script.
func isStatement(s syntax.Stmt) bool {
	switch s.(type) {
	case *syntax.ModuleDecl, *syntax.ImportDecl, *syntax.FnDecl, *syntax.StructDecl, *syntax.InterfaceDecl, *syntax.EnumDecl, *syntax.TypeDecl,
		*syntax.ConstDecl, *syntax.GlobalDecl, *syntax.ComptimeIfDecl, *syntax.HashStmt, *syntax.EmptyStmt:
		return false
	}
	return true
}

// inMatch is why nothing about a `$match` is judged.
const inMatch = "in a `$match`, of which V does not read the branches that it does not take"

// decl chooses the changes in a declaration.
func (b *batch) decl(d syntax.Stmt) {
	list := lexemes(b.src, d)
	pick := func(kind string) int {
		h := fnv.New32a()
		h.Write([]byte(kind + b.src[d.Pos():d.End()]))
		return int(h.Sum32() % uint32(len(list)))
	}
	less, twice, swapped := pick("less"), pick("twice"), pick("swapped")
	for i, t := range list {
		around := t.kind.String() + " in " + t.in
		key := around
		if i > 0 {
			key = list[i-1].kind.String() + " " + key
		}
		if i+1 < len(list) {
			key += " " + list[i+1].kind.String()
		}
		separates := t.kind == syntax.Comma || t.kind == syntax.Colon || t.kind == syntax.Semi
		if separates || i == less || b.few(3, "less "+key) {
			b.add(d, patch{"without " + around, t.pos, t.end, joined(b.src, t.pos, "", t.end)})
		}
		word := b.src[t.pos:t.end]
		if i == twice || b.few(3, "twice "+key) {
			b.add(d, patch{"twice " + around, t.pos, t.end, joined(b.src, t.pos, word+" "+word, t.end)})
		}
		if i+1 == len(list) || list[i+1].pos < t.end {
			continue
		}
		if n := list[i+1]; i == swapped || b.few(3, "swapped "+key) {
			mid := b.src[n.pos:n.end] + cmp.Or(b.src[t.end:n.pos], " ") + word
			b.add(d, patch{n.kind.String() + " before " + around, t.pos, n.end, joined(b.src, t.pos, mid, n.end)})
		}
	}
}

// few reports whether there are less than n changes yet in such a place, and counts another.
func (j *changer) few(n int, place string) bool {
	j.mu.Lock()
	defer j.mu.Unlock()
	j.places[place]++
	return j.places[place] <= n
}

// joined returns mid with blanks where it would make one word with the text before from or
// after to.
func joined(src string, from int, mid string, to int) string {
	word := func(s string) bool {
		b := s[0]
		return b == '_' || b == '@' || b == '\'' || b == '"' || b == '`' || b >= 0x80 || b >= '0' && b <= '9' || b|0x20 >= 'a' && b|0x20 <= 'z'
	}
	if after := src[to:]; mid != "" && after != "" && word(mid[len(mid)-1:]) && word(after) {
		mid += " "
	} else if mid == "" && from > 0 && after != "" && word(src[from-1:]) && word(after) {
		return " "
	}
	if mid != "" && from > 0 && word(src[from-1:]) && word(mid) {
		mid = " " + mid
	}
	return mid
}

// lexemes lists the tokens of a declaration, and those that are inside of its strings.
func lexemes(src string, d syntax.Node) (out []lexeme) {
	add := func(from, to int) {
		toks, _, _ := syntax.Tokens(src, from, to)
		for _, t := range toks {
			out = append(out, lexeme{int(t.Pos), int(t.End), t.Kind, "File"})
		}
	}
	add(d.Pos(), d.End())
	syntax.Walk(d, func(n syntax.Node) bool {
		if s, ok := n.(*syntax.StringLit); ok {
			for _, x := range s.Parts {
				add(x.Pos(), x.End())
			}
		}
		return true
	})
	slices.SortStableFunc(out, func(a, b lexeme) int { return cmp.Compare(a.pos, b.pos) })
	var visit func(n syntax.Node, list []lexeme)
	visit = func(n syntax.Node, list []lexeme) {
		kind := reflect.TypeOf(n).Elem().Name()
		for i := range list {
			list[i].in = kind
		}
		syntax.Children(n, func(c syntax.Node) {
			from, _ := slices.BinarySearchFunc(list, c.Pos(), func(t lexeme, off int) int { return t.pos - off })
			to, _ := slices.BinarySearchFunc(list, c.End(), func(t lexeme, off int) int { return t.pos - off })
			if from < to {
				visit(c, list[from:to])
			}
		})
	}
	visit(d, out)
	return out
}

// batch is the changes in a file, which V reads together.
type batch struct {
	*changer
	path, src string
	at        *text.Lines
	head      string // what goes before each piece
	asked     map[string]int
	texts     []string
	pairs     []pair
	doubts    doubtful
}

// pair is a piece of code and the same with a change.
type pair struct {
	patch
	d           syntax.Stmt
	before, now int // in texts
	whole       bool
}

// add takes the declaration with a change, without what is far from it.
func (b *batch) add(d syntax.Stmt, ch patch) {
	b.cut(d, ch, false)
	if len(b.texts) > 1000 { // V keeps too much of each one
		b.judge()
	}
}

func (b *batch) cut(d syntax.Stmt, ch patch, whole bool) {
	var cuts []patch
	syntax.Walk(d, func(n syntax.Node) bool {
		f, ok := n.(*syntax.FnDecl)
		if ok {
			for _, a := range f.Attrs {
				if conditional(b.src, a) && (ch.at >= a.End() || ch.end <= a.Pos()) {
					cuts = append(cuts, patch{at: a.Pos(), end: a.End()}) // V would not read the body
				}
			}
		}
		return !ok
	})
	if !whole {
		trim(d, ch.at, ch.end, func(from, to int) { cuts = append(cuts, patch{at: from, end: to}) })
	}
	before := b.head + apply(b.src, d, cuts) + "\n"
	cuts = append(cuts, ch)
	now := b.head + apply(b.src, d, cuts) + "\n"
	h := fnv.New64a()
	h.Write([]byte(before + "\x00" + now))
	b.mu.Lock()
	seen := b.done[h.Sum64()]
	b.done[h.Sum64()] = true
	b.mu.Unlock()
	if seen {
		b.ok("the same change in the same text", 1)
		return
	}
	b.pairs = append(b.pairs, pair{ch, d, b.ask(before), b.ask(now), whole})
}

func conditional(src string, a *syntax.Attr) bool {
	return strings.HasPrefix(src[a.Pos()+1:], "[if ")
}

func (b *batch) ask(text string) int {
	i, there := b.asked[text]
	if !there {
		i = len(b.texts)
		b.asked[text] = i
		b.texts = append(b.texts, text)
	}
	return i
}

func apply(src string, d syntax.Node, list []patch) string {
	slices.SortFunc(list, func(a, b patch) int { return cmp.Or(a.at-b.at, b.end-a.end) })
	var out strings.Builder
	at := d.Pos()
	for _, c := range list {
		if c.at < at { // in the last one
			continue
		}
		out.WriteString(src[at:c.at])
		out.WriteString(c.text)
		at = c.end
	}
	out.WriteString(src[at:d.End()])
	return out.String()
}

// items returns the nodes of a list that n is.
func items(n syntax.Node) (out []syntax.Node) {
	switch n := n.(type) {
	case *syntax.MapLit:
		for _, k := range n.Keys {
			out = append(out, k)
		}
		return out
	case *syntax.Block, *syntax.ArrayLit, *syntax.StructLit, *syntax.Call, *syntax.EnumDecl, *syntax.StructDecl,
		*syntax.InterfaceDecl, *syntax.ConstDecl, *syntax.GlobalDecl, *syntax.Match, *syntax.Select:
		var first syntax.Node
		switch n := n.(type) {
		case *syntax.StructLit:
			first = n.Type
		case *syntax.Call:
			first = n.Fn
		case *syntax.Match:
			first = n.Subject
		}
		syntax.Children(n, func(c syntax.Node) {
			switch c.(type) {
			case *syntax.Attr, *syntax.Ident:
				return
			}
			if c != first {
				out = append(out, c)
			}
		})
	}
	return out
}

// trim calls cut with the items of lists that are not near what is between from and to.
func trim(n syntax.Node, from, to int, cut func(from, to int)) {
	list := items(n)
	near := -1
	for i, x := range list {
		if x.Pos() <= from {
			near = i
		}
	}
	kept := func(i int) bool { return i == 0 || i == len(list)-1 || near >= 0 && i >= near-1 && i <= near+2 }
	if len(list) > 0 && (from < list[0].Pos()-1 || from > list[len(list)-1].End()+2) { // it is not in the list
		kept = func(i int) bool { return i == 0 || i == len(list)-1 }
	}
	var gone []syntax.Span
	for i := 0; i < len(list); i++ {
		if kept(i) {
			continue
		}
		k := i
		for !kept(k) {
			k++
		}
		if a, b := list[i].Pos(), list[k].Pos(); b <= from || a >= to {
			cut(a, b)
			gone = append(gone, syntax.Span{P: int32(a), E: int32(b)})
		}
		i = k
	}
	syntax.Children(n, func(c syntax.Node) {
		if c.End()-c.Pos() > 80 && !slices.ContainsFunc(gone, func(s syntax.Span) bool { return s.Pos() <= c.Pos() && c.Pos() < s.End() }) {
			trim(c, from, to, cut)
		}
	})
}

// verdict of V about a text.
type parsed struct {
	tree string
	line int // of the first error, or 0
	msg  string
	gone bool // V does not come back from it
}

// judge compares what V and vlupus make of what there is in the batch.
func (b *batch) judge() {
	for len(b.pairs) > 0 {
		pairs, texts := b.pairs, b.texts
		b.pairs, b.texts = nil, nil
		clear(b.asked)
		says, err := b.v(texts)
		if err != nil {
			b.bad("V does not answer", b.c.rel(b.path), "%v", err)
			return
		}
		ours := make([]*ours, len(texts))
		for _, p := range pairs {
			for _, i := range []int{p.before, p.now} {
				if ours[i] == nil {
					ours[i] = read(texts[i])
				}
			}
			b.compare(p, ours[p.before], ours[p.now], says[p.before], says[p.now])
		}
	}
}

// ours is what vlupus makes of a text.
type ours struct {
	text string
	msg  string // of the first error
	tree string
}

func read(text string) *ours {
	f := syntax.Parse(text)
	o := &ours{text: text, tree: skeleton(f, true)}
	if errs := f.Errors(); len(errs) > 0 {
		o.msg = errs[0].Msg
	}
	return o
}

func (b *batch) compare(p pair, was, is *ours, before, now parsed) {
	if before.gone || now.gone {
		return // it is counted already
	}
	if before.line > 0 || was.msg != "" {
		if !p.whole {
			b.cut(p.d, p.patch, true)
			return
		}
		b.skip("in a declaration that V or vlupus does not take alone", 1)
		return
	}
	place := place(b.c, b.path, b.at, p.at)
	same, msg := was.tree == is.tree, different.ReplaceAllString(is.msg, "_")
	switch alike := before.tree == now.tree; {
	case now.line > 0 && msg != "":
		b.ok("both refuse it", 1)
	case now.line > 0:
		b.miss(p.what+": "+different.ReplaceAllString(now.msg, "_"), place, "%s", marked(p, b.src))
	case alike && (msg != "" || !same) && decided(p.d, p.at):
		b.skip(inMatch, 1)
	case alike && msg != "":
		b.bad("V reads the same "+p.what+": "+msg, place, "%s", marked(p, b.src))
	case alike && !same && skeleton(syntax.Parse(was.text), false) == skeleton(syntax.Parse(is.text), false):
		b.skip("in a struct without a name, which the tree of V has only as a name", 1)
	case alike && !same:
		b.bad("another tree "+p.what, place, "%s", marked(p, b.src))
	case alike:
		b.ok("both read the same "+p.what, 1)
	default:
		x := &doubt{patch: p.patch, d: p.d, place: place, shown: marked(p, b.src)}
		if msg != "" {
			x.group = p.what + ": " + msg
		}
		if _, ok := copyOf(b.src, p.d, p.patch, 0); ok {
			b.doubts.list = append(b.doubts.list, x)
		} else if msg != "" && b.few(3, "whole "+x.group) {
			x.whole = true
			b.mu.Lock()
			b.changer.whole = append(b.changer.whole, b.doubts.with([]*doubt{x}))
			b.mu.Unlock()
		} else if msg != "" {
			b.skip("the parser of V reads something else, and its checker is only asked about a few of each kind: "+x.group, 1)
		} else {
			b.ok("the parsers of both read something else", 1)
		}
	}
}

// decided reports whether an offset is in a `$match`.
func decided(d syntax.Node, off int) (yes bool) {
	syntax.Walk(d, func(n syntax.Node) bool {
		in := n.Pos() <= off && off < n.End()
		m, ok := n.(*syntax.Match)
		yes = yes || in && ok && m.Comptime
		return in || n == d
	})
	return yes
}

// marked is the line of a change.
func marked(p pair, src string) string {
	from := strings.LastIndexByte(src[:p.at], '\n') + 1
	to := p.end
	if i := strings.IndexByte(src[to:], '\n'); i >= 0 {
		to += i
	}
	return strings.TrimSpace(src[from:p.at] + "«" + p.text + "»" + src[p.end:to])
}

// limited runs a program that may never end, or ask for all of the memory before it does.
const limited = `ulimit -t 5 && ulimit -v 2000000 && exec "$VCHANGES" "$0"`

// v lets V read some texts.
func (b *batch) v(texts []string) (out []parsed, err error) {
	for len(out) < len(texts) {
		first := len(out)
		f, err := os.CreateTemp("", "changes")
		if err != nil {
			return nil, err
		}
		for _, t := range texts[len(out):] {
			fmt.Fprintf(f, "%d\n%s", len(t), t)
		}
		f.Close()
		text, err := exec.Command("sh", "-c", limited, f.Name()).Output()
		os.Remove(f.Name())
		for line := range bytes.Lines(text) {
			tree, rest, _ := strings.Cut(strings.TrimSuffix(string(line), "\n"), " ")
			number, msg, ok := strings.Cut(rest, " ")
			n, err := strconv.Atoi(number)
			if !ok || err != nil {
				return nil, fmt.Errorf("it says %q", line)
			}
			out = append(out, parsed{tree: tree, line: n, msg: msg})
		}
		if len(out) == first { // this one is too much for it, and not all of those before
			b.skip("V does not come back: "+fmt.Sprint(err), 1)
			out = append(out, parsed{gone: true})
		}
	}
	return out, nil
}

// skeleton writes a tree without the places, and perhaps without the fields of structs that
// have no name.
func skeleton(f *syntax.File, all bool) string {
	var out bytes.Buffer
	var write func(n syntax.Node)
	write = func(n syntax.Node) {
		v := reflect.ValueOf(n).Elem()
		from := out.Len()
		if u, ok := n.(*syntax.Unary); ok && u.Op == syntax.Power { // the same as `* *`
			for range 2 {
				fmt.Fprint(&out, "(Unary ", uint8(syntax.Star), " false")
			}
			write(u.X)
			out.WriteString("))")
			return
		}
		out.WriteByte('(')
		out.WriteString(v.Type().Name())
		switch n := n.(type) {
		case *syntax.StringLit: // without what is interpolated
			at := n.Pos()
			for _, x := range n.Parts {
				out.WriteString(f.Src[at:x.Pos()])
				at = x.End()
			}
			out.WriteString(f.Src[at:n.End()])
		case *syntax.TupleType:
			if len(n.Elems) == 1 { // for V (T) is T
				out.Truncate(from)
				write(n.Elems[0])
				return
			}
		case *syntax.Attr:
			if !conditional(f.Src, n) { // V only keeps what the condition gives
				toks, _, _ := syntax.Tokens(f.Src, n.Pos(), n.End())
				for _, t := range toks { // and nothing of the marks
					if t.Kind.IsKeyword() || t.Kind >= syntax.Name && t.Kind <= syntax.Rune {
						out.WriteByte(' ')
						out.WriteString(f.Src[t.Pos:t.End])
					}
				}
			}
		case *syntax.StructType:
			if !all {
				return
			}
		case *syntax.HashStmt: // the scanner of V goes over `# #`
			out.WriteString(strings.TrimLeft(n.Text(f.Src), "# "))
		case *syntax.Asm:
			out.WriteString(n.Text(f.Src))
		case *syntax.FnDecl:
			if n.Receiver != nil && n.Receiver.Name == nil {
				n.Receiver.Name = &syntax.Ident{Name: "_"}
			}
		case *syntax.Sql: // not how it is parted
			out.WriteString(strings.Join(strings.Fields(n.Text(f.Src)), ""))
		}
		for _, x := range v.Fields() {
			switch x.Kind() {
			case reflect.String:
				out.WriteByte(' ')
				out.WriteString(x.String())
			case reflect.Bool:
				fmt.Fprint(&out, " ", x.Bool())
			case reflect.Uint8:
				fmt.Fprint(&out, " ", x.Uint())
			case reflect.Slice:
				fmt.Fprint(&out, " ", x.Len())
			case reflect.Pointer, reflect.Interface:
				fmt.Fprint(&out, " ", x.IsNil())
			}
		}
		syntax.Children(n, write)
		if q, ok := n.(*syntax.Param); ok && q.Type != nil && q.Type.Pos() > q.End() { // `a` of `a, b int`
			write(q.Type)
		}
		out.WriteByte(')')
	}
	for _, d := range f.Decls {
		write(d)
	}
	return out.String()
}
