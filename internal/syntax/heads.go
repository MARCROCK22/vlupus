package syntax

import (
	"fmt"
	"runtime"
	"runtime/debug"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
)

// Most of a file is what its functions do, and what other files need of it is only what
// it declares. So a file is parsed in two steps: Heads goes over the bodies of its
// functions without looking at them, and Fill parses them, each by itself.

// inside is what a file has in the bodies that Heads went over.
type inside struct {
	once   sync.Once
	bodies []*Block // in order
	// all has the comments of the whole file, once they are known.
	all atomic.Pointer[[]Comment]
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
// something for the body of a function that is not one.
func (l *lexer) file() (f *File, sure bool) {
	f = &File{Src: l.src, comments: l.comments, Open: l.open}
	p := &parser{src: l.src, toks: l.toks, lexed: l.errs, skipped: l.skipped}
	p.file(f)
	f.errors, f.Generated = p.errors(), p.generated
	l.free()
	if len(p.hollow) > 0 && l.skips == skipsFunctions {
		f.inside = &inside{bodies: p.hollow}
	}
	return f, len(p.hollow) == len(l.skipped)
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

// batch is how much text is worth a goroutine.
const batch = 16 << 10

func (f *File) fill() {
	bodies := f.inside.bodies
	found := make([]found, len(bodies))
	size := 0
	for _, b := range bodies {
		size += int(b.E - b.P)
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
			found[i] = f.body(bodies[i])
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

	comments, errors := len(f.comments), len(f.errors)
	for _, x := range found {
		comments, errors = comments+len(x.comments), errors+len(x.errors)
	}
	if comments > len(f.comments) {
		all := make([]Comment, 0, comments)
		rest := f.comments
		for i, x := range found {
			n := 0
			for n < len(rest) && rest[n].Pos < bodies[i].P {
				n++
			}
			all = append(append(all, rest[:n]...), x.comments...)
			rest = rest[n:]
		}
		all = append(all, rest...)
		f.inside.all.Store(&all)
	}
	if errors > len(f.errors) {
		all := slices.Grow(slices.Clip(f.errors), errors)
		for _, x := range found {
			all = append(all, x.errors...)
		}
		slices.SortStableFunc(all, func(a, b Error) int { return int(a.Pos - b.Pos) })
		f.errors = all
	}
}

// found is what there is in a body, besides its statements.
type found struct {
	comments []Comment
	errors   []Error
}

// body parses what is between the braces of a function.
func (f *File) body(b *Block) found {
	l := newLexer(f.Src[:b.E], int(b.P), int(b.E-b.P)/4)
	l.run(int(b.P), func() bool { return false })
	p := &parser{src: f.Src, toks: l.toks, lexed: l.errs, generated: f.Generated}
	b.Stmts = p.between(b.P)
	b.Types = p.types
	l.free()
	return found{l.comments, p.errors()}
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

// opens reports whether the token opens the body of a function, or of a type.
func (s *skipping) opens(k Kind, nl bool) bool {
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

// dull has the characters that a body can be skipped over without looking.
var dull = func() (t [256]bool) {
	for c := range t {
		switch c {
		case '\n', '(', ')', '{', '}', '[', ']', '/', '#', '`', '\'', '"':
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
		case '`':
			end, ok := runeEnd(s, i)
			if !ok {
				return 0, false
			}
			i = end
		default: // a quote
			raw := s[i-1] == 'r' && !isIdent(s[i-2]) && s[i-2] != '@'
			if s[i-1] == 'r' && isDigit(s[i-2]) || c == '\'' && mayBeLifetime(s, i, n > 0 && generic(s, int(open[n-1]))) {
				return 0, false
			}
			end, ok := stringEnd(s, i, c, raw, 0)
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
	switch keywords[line[:n]] {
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
