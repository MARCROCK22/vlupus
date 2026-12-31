package syntax

import (
	"fmt"
	"runtime"
	"runtime/debug"
	"slices"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
)

// Most of a file is what its functions do, and what other files need of it is only what
// it declares. So a file is parsed in two steps: Heads goes over the bodies of its
// functions without looking at them, and Fill parses them, each by itself. FillIn only
// parses those of some declaration.

// inside is what a file has in the bodies that Heads went over.
type inside struct {
	once   sync.Once
	bodies []hollow // in order
	// all is what there is in the whole file, once it is known.
	all atomic.Pointer[found]
}

// hollow is the body of a function.
type hollow struct {
	block *Block
	once  sync.Once
	found *found // nil if there is nothing
}

// found is what there is in a file or in a body, besides its statements.
type found struct {
	comments []Comment // by position
	errors   []Error   // by position
}

// Heads parses a file without what is inside of its functions, until Fill is called.
func Heads(src string) *File {
	l := newLexer(src, 0, len(src)/8)
	l.skips = skipsFunctions
	l.run(0, func() bool { return false })
	if f, sure := l.file(); sure {
		return f
	}
	return whole(src)
}

// file parses the tokens, which others can use from then on. It is false if the lexer took
// something for the body of a function that is not one, or perhaps only a part of it.
func (l *lexer) file() (f *File, sure bool) {
	f = &File{Src: l.src, comments: l.comments, Open: l.open}
	p := &parser{src: l.src, toks: l.toks, lexed: l.errs, skipped: l.skipped}
	p.file(f)
	f.errors, f.Generated, f.Translated = p.errors(), p.generated, p.translated
	l.free()
	if len(p.hollow) > 0 && l.skips == skipsFunctions {
		f.inside = &inside{bodies: make([]hollow, len(p.hollow))}
		for i, b := range p.hollow {
			f.inside.bodies[i].block = b
		}
	}
	return f, len(p.hollow) == len(l.skipped) && (!p.stray || len(p.hollow) == 0)
}

// whole parses a file in one step.
func whole(src string) *File {
	l := newLexer(src, 0, len(src)/4)
	l.run(0, func() bool { return false })
	f, _ := l.file()
	return f
}

// Fill parses what Heads left out. It only does something the first time.
func (f *File) Fill() {
	if f.inside != nil {
		f.inside.once.Do(f.fill)
	}
}

// FillIn is Fill for who only needs what is between two places.
func (f *File) FillIn(sp Span) {
	if bodies := f.touching(sp); len(bodies) < 2 || len(bodies) < len(f.inside.bodies) {
		for i := range bodies {
			f.parse(&bodies[i])
		}
		return
	}
	f.Fill()
}

// touching returns the bodies with something in a stretch of the file, or at its edge.
func (f *File) touching(sp Span) []hollow {
	if f.inside == nil {
		return nil
	}
	all := f.inside.bodies
	from := sort.Search(len(all), func(i int) bool { return all[i].block.E >= sp.P })
	to := from
	for to < len(all) && all[to].block.P <= sp.E {
		to++
	}
	return all[from:to]
}

// rest returns what there is in the file besides its statements, without what is in the
// bodies until Fill.
func (f *File) rest() found {
	if f.inside != nil {
		if all := f.inside.all.Load(); all != nil {
			return *all
		}
	}
	return found{f.comments, f.errors}
}

// batch is how much text is worth a goroutine.
const batch = 16 << 10

func (f *File) fill() {
	bodies := f.inside.bodies
	size := 0
	for i := range bodies {
		size += int(bodies[i].block.E - bodies[i].block.P)
	}
	var next atomic.Int64
	var failure atomic.Value
	work := func() {
		defer func() {
			if r := recover(); r != nil {
				failure.CompareAndSwap(nil, fmt.Sprintf("%v\n%s", r, debug.Stack()))
			}
		}()
		for i := next.Add(1) - 1; i < int64(len(bodies)); i = next.Add(1) - 1 {
			f.parse(&bodies[i])
		}
	}
	var wg sync.WaitGroup
	for range min(size/batch, len(bodies)-1, runtime.GOMAXPROCS(0)-1) {
		wg.Go(work)
	}
	work()
	wg.Wait()
	if r := failure.Load(); r != nil {
		panic(r) // where the caller can recover
	}

	all := found{f.comments, f.errors}
	comments, errors := len(f.comments), len(f.errors)
	for i := range bodies {
		if x := bodies[i].found; x != nil {
			comments, errors = comments+len(x.comments), errors+len(x.errors)
		}
	}
	if comments > len(f.comments) {
		all.comments = make([]Comment, 0, comments)
		rest := f.comments
		for i := range bodies {
			x := bodies[i].found
			if x == nil {
				continue
			}
			n := 0
			for n < len(rest) && rest[n].Pos < bodies[i].block.P {
				n++
			}
			all.comments = append(append(all.comments, rest[:n]...), x.comments...)
			rest = rest[n:]
		}
		all.comments = append(all.comments, rest...)
	}
	if errors > len(f.errors) {
		all.errors = append(make([]Error, 0, errors), f.errors...)
		for i := range bodies {
			if x := bodies[i].found; x != nil {
				all.errors = append(all.errors, x.errors...)
			}
		}
		slices.SortStableFunc(all.errors, func(a, b Error) int { return int(a.Pos - b.Pos) })
	}
	f.inside.all.Store(&all)
}

// parse parses what is between the braces of a function, if nobody has.
func (f *File) parse(b *hollow) {
	b.once.Do(func() {
		from, to := int(b.block.P), int(b.block.E)
		l := newLexer(f.Src[:to], from, (to-from)/4)
		l.run(from, func() bool { return false })
		p := &parser{src: f.Src, toks: l.toks, lexed: l.errs, generated: f.Generated, translated: f.Translated}
		b.block.Stmts = p.between(b.block.P)
		b.block.Types = p.types
		l.free()
		if errs := p.errors(); len(l.comments) > 0 || len(errs) > 0 {
			b.found = &found{l.comments, errs}
		}
	})
}

// between parses the statements from the brace that is the first token to that which is
// the last. Whatever is wrong with them, they all belong there.
func (p *parser) between(open int32) (out []Stmt) {
	last := len(p.toks) - 2 // the end of the text comes after
	p.next()
	for {
		p.skipSemis()
		if p.i >= last {
			if p.i > last { // it was taken for that of something inside
				p.errorAt(open, open+1, "this `{` is never closed")
			}
			return out
		}
		before := p.i
		if p.k() != RBrace {
			out = append(out, p.stmt())
			p.apart()
		}
		if p.i == before {
			t := p.next()
			p.errorAt(t.Pos, t.End, "unexpected `"+p.describe(t)+"`")
		}
	}
}

// hollowed takes the braces of a body that the lexer went over. It returns nil if what
// comes next is something else.
func (p *parser) hollowed() *Block {
	if n := len(p.hollow); n == len(p.skipped) || p.skipped[n] != p.pos() {
		return nil
	}
	b := &Block{RBrace: p.peek(1).Pos}
	b.P = p.pos()
	p.i += 2
	b.Span = p.span(b.P)
	p.hollow = append(p.hollow, b)
	if !p.border(0) && p.k() != EOF && p.spare() {
		p.stray = true // what lacks a brace inside of the body would take one of those after it
	}
	return b
}

// skips is what a lexer goes over without looking.
type skips uint8

const (
	skipsNothing   skips = iota
	skipsFunctions       // what is inside of them
	skipsAll             // the same, and what is inside of the types, and the comments
)

// skipping follows the tokens outside of functions, to know which brace opens the body
// of one.
type skipping struct {
	what   skips
	depth  int  // of the parentheses and brackets that are open
	begins bool // a declaration begins with the next token
	of     Kind // the declaration whose body the next brace opens, if it is one to skip
	body   bool
}

// opens reports whether the token opens the body of a function, or of a type. nl tells if it is
// the first of its line, and column0 if nothing is before it there.
func (s *skipping) opens(k Kind, nl, column0 bool) bool {
	if column0 && s.depth != 0 && mayBorder(k) {
		s.depth = 0 // what the declaration before has not closed is of no concern to this one
	}
	switch {
	case k == LParen || k == LBrack || k == HashLBrack || k == AttrOpen:
		s.depth++
	case k == RParen || k == RBrack:
		s.depth--
	case s.depth > 0:
	case k == LBrace && s.body:
		s.body = false
		return true
	case nl && k != LBrace || s.begins:
		s.of = k
		switch k {
		case KwFn:
			s.body = true
		case KwStruct, KwUnion, KwInterface, KwEnum:
			s.body = s.what == skipsAll
		default:
			s.body = false
		}
		s.begins = k == KwPub
	}
	return false
}

// packs reports whether the braces that hold rest are those of a packed array, as in
// `fn f() [8]u7{packed: true} {`, and not of a body.
func packs(rest string) bool {
	rest = strings.TrimLeft(rest, " \t\r\n")
	v, is := strings.CutPrefix(rest, "packed")
	if !is {
		if v, is = strings.CutPrefix(rest, "len"); !is {
			return false
		}
	}
	if v, is = strings.CutPrefix(strings.TrimLeft(v, " \t"), ":"); !is {
		return false
	}
	v = strings.TrimLeft(v, " \t")
	return v != "" && isDigit(v[0]) || strings.HasPrefix(v, "true")
}

// dull has the characters that a body can be skipped over without looking.
var dull = func() (t [256]bool) {
	for c := range t {
		switch c {
		case '\n', '(', ')', '{', '}', '[', ']', '/', '#', '$', '`', '\'', '"':
		default:
			t[c] = true
		}
	}
	return t
}()

// maxNested is how many brackets may be open in a body to skip.
const maxNested = 100

// bodyEnd returns where the brace is that closes the one before i. It is false when it
// is not sure that the lexer and the parser would take the same one, because the code
// is broken or unusual.
func bodyEnd(s string, i int) (int, bool) {
	var open [maxNested]int32 // where the brackets are
	n := 0
	for i < len(s) {
		c := s[i]
		if dull[c] {
			i++
			continue
		}
		switch c {
		case '\n':
			i++
			if i < len(s) && declares(s[i:]) { // a brace is missing
				return 0, false
			}
		case '(', '[', '{':
			if n == len(open) {
				return 0, false
			}
			open[n] = int32(i)
			n++
			i++
		case ')', ']', '}':
			if n == 0 {
				return i, c == '}'
			}
			// In ASCII, [ and { are two before ] and }.
			if o := s[open[n-1]]; o == '(' && c != ')' || o != '(' && c != o+2 {
				return 0, false
			}
			n--
			i++
		case '/':
			switch {
			case i+1 < len(s) && s[i+1] == '/':
				i = lineEnd(s, i)
			case i+1 < len(s) && s[i+1] == '*':
				end, ok := blockCommentEnd(s, i)
				if !ok {
					return 0, false
				}
				i = end
			default:
				i++
			}
		case '#':
			if i+1 < len(s) && s[i+1] == '[' {
				i++
			} else {
				i = lineEnd(s, i)
			}
		case '$':
			i++
			if s[i-2] != '.' && (i == len(s) || !isLetter(s[i])) { // the parser skips the rest of the line
				return 0, false
			}
		case '`':
			end, ok := runeEnd(s, i)
			if !ok {
				return 0, false
			}
			i = end
		default: // a quote
			if s[i-1] == 'r' && isDigit(s[i-2]) || c == '\'' && mayBeLifetime(s, i, n > 0 && generic(s, int(open[n-1]))) {
				return 0, false
			}
			end, ok := stringEnd(s, i, c, prefixAt(s, i), 0)
			if !ok {
				return 0, false
			}
			i = end
		}
	}
	return 0, false
}

// declares reports whether a line may start a declaration, or something else that the
// parser does not look for the end of a body beyond.
func declares(line string) bool {
	if !isLetter(line[0]) {
		return line[0] == '[' || line[0] == '@'
	}
	n := 0
	for n < len(line) && isIdent(line[n]) {
		n++
	}
	switch keyword(line[:n]) {
	case KwFn, KwPub, KwConst, KwInterface, KwImport, KwModule, KwGlobal, KwStruct, KwEnum, KwUnion, KwType:
		return true
	}
	return false
}

// generic is inGenericList for when only the place of the bracket is known.
func generic(s string, bracket int) bool {
	return s[bracket] == '[' && (isIdent(s[bracket-1]) || strings.HasSuffix(strings.TrimRight(s[:bracket], " \t\r\n"), "fn"))
}

// mayBeLifetime is scanLifetime for when the tokens before the quote are not known, only
// whether it is in a generic list. It is also true for a few strings.
func mayBeLifetime(s string, i int, generic bool) bool {
	end := i + 1
	if end == len(s) || !isLetter(s[end]) {
		return false
	}
	for end < len(s) && isIdent(s[end]) {
		end++
	}
	if end == len(s) || s[end] == '\'' {
		return false
	}
	next := end
	for next < len(s) && s[next] == ' ' {
		next++
	}
	if next == len(s) {
		return false
	}
	before := strings.TrimRight(s[:i], " \t\r\n\f\v")
	if strings.HasSuffix(before, "&") || strings.HasSuffix(before, "mut") {
		return next > end && (isLetter(s[next]) || s[next] == '[' || s[next] == '&' || s[next] == '?')
	}
	return generic && (strings.HasSuffix(before, "[") || strings.HasSuffix(before, ",")) &&
		(s[next] == ']' || s[next] == ',')
}
