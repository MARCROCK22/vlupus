package syntax

import (
	"strings"
	"sync"
)

// Skim parses the declarations of a file without its comments and what is inside of the
// functions and types: their braces are there, with nothing between them. It takes a
// fraction of the time of Parse. Where it cannot be sure of the end of a body, because
// the code is broken or unusual, it leaves the file to Parse. In broken code a declaration
// may end at another place.
func Skim(src string) *File {
	toks := tokens.Get().(*[]Token)
	defer tokens.Put(toks)
	l := &lexer{src: src, toks: (*toks)[:0]}
	ok := l.skim()
	*toks = l.toks
	if ok {
		f := &File{Src: src}
		p := &parser{src: src, toks: l.toks}
		p.file(f)
		if len(p.errs) == 0 {
			return f
		}
	}
	return Parse(src)
}

// tokens has the space of lists that are not needed any more.
var tokens = sync.Pool{New: func() any { return new([]Token) }}

// Imports parses only what a file imports, which is almost always at its beginning.
func Imports(src string) []*ImportDecl {
	l := &lexer{src: src}
	if end, ok := l.header(); ok && !hasWord(src[end:], "import") {
		f := &File{Src: src}
		p := &parser{src: src, toks: l.toks}
		p.file(f)
		if len(p.errs) == 0 {
			return f.Imports
		}
	}
	return Skim(src).Imports
}

// header is lex until the first declaration that is not a module or an import. It returns
// where that is, and false if it is not sure.
func (l *lexer) header() (end int, ok bool) {
	l.begin()
	depth, attrs := 0, -1 // attrs is the first token of the attributes before a declaration
	for {
		nl := l.skipSpace()
		pos := l.off
		k := EOF
		if pos < len(l.src) {
			k = l.scan()
		}
		if len(l.errs) > 0 {
			return 0, false
		}
		n := len(l.toks)
		if depth == 0 && (nl || n == 0 || k == EOF) {
			switch k {
			case AttrOpen:
				if attrs < 0 {
					attrs = n
				}
			case KwModule, KwImport:
				attrs = -1
			case KwFn, KwPub, KwStruct, KwUnion, KwEnum, KwInterface, KwConst, KwType, KwGlobal, Dollar, Hash, Name, EOF:
				if n > 0 && l.toks[n-1].Kind != Name && l.toks[n-1].Kind != RBrace && l.toks[n-1].Kind != RBrack {
					return 0, false
				}
				if attrs >= 0 {
					pos = int(l.toks[attrs].Pos)
					l.toks = l.toks[:attrs]
				}
				l.toks = append(l.toks, Token{int32(pos), int32(pos), EOF, true})
				return pos, true
			default:
				return 0, false
			}
		}
		switch k {
		case EOF:
			return 0, false
		case LBrace, LBrack, LParen, AttrOpen:
			depth++
		case RBrace, RBrack, RParen:
			depth--
		}
		l.toks = append(l.toks, Token{int32(pos), int32(l.off), k, nl || n == 0})
	}
}

func hasWord(s, word string) bool {
	for {
		i := strings.Index(s, word)
		if i < 0 {
			return false
		}
		if end := i + len(word); (i == 0 || !isIdent(s[i-1])) && (end == len(s) || !isIdent(s[end])) {
			return true
		}
		s = s[i+len(word):]
	}
}

// begin skips what may come before the code.
func (l *lexer) begin() {
	if strings.HasPrefix(l.src, "\ufeff") {
		l.off = 3
	}
	if strings.HasPrefix(l.src[l.off:], "#!") {
		l.off = lineEnd(l.src, l.off)
	}
}

// skim is lex, without the tokens in the bodies of functions and types. It is false
// when it is not sure to have skipped what the parser would take for the body.
func (l *lexer) skim() bool {
	l.begin()
	var (
		depth  int  // of the parentheses and brackets that are open
		begins bool // a declaration begins with the next token
		body   bool // the next brace opens the body of a declaration
	)
	for {
		nl := l.skipSpace()
		l.comments = l.comments[:0]
		pos := l.off
		if pos >= len(l.src) {
			l.toks = append(l.toks, Token{int32(pos), int32(pos), EOF, true})
			return len(l.errs) == 0
		}
		k := l.scan()
		if len(l.errs) > 0 {
			return false
		}
		nl = nl || len(l.toks) == 0
		l.toks = append(l.toks, Token{int32(pos), int32(l.off), k, nl})
		switch {
		case k == LParen || k == LBrack || k == HashLBrack || k == AttrOpen:
			depth++
		case k == RParen || k == RBrack:
			depth--
		case depth > 0:
		case k == LBrace && body:
			if !l.skipBody() {
				return false
			}
			body = false
		case nl && k != LBrace || begins:
			body = k == KwFn || k == KwStruct || k == KwUnion || k == KwInterface || k == KwEnum
			begins = k == KwPub
		}
	}
}

// dull has the characters that a body can be skipped over without looking.
var dull = func() (t [256]bool) {
	for c := range t {
		t[c] = !strings.ContainsRune("\n(){}[]/#`'\"", rune(c))
	}
	return t
}()

// maxNested is how many brackets may be open in a body to skip.
const maxNested = 100

// skipBody goes to the brace that closes the one before the current place, or to what
// makes it unsure.
func (l *lexer) skipBody() bool {
	s := l.src
	var open [maxNested]int // where the brackets are
	n := 0
	for i := l.off; i < len(s); {
		c := s[i]
		if dull[c] {
			i++
			continue
		}
		switch c {
		case '\n':
			i++
			if declares(s[i:]) { // a brace is missing
				l.off = i
				return false
			}
		case '(', '[', '{':
			if n == len(open) {
				l.off = i
				return false
			}
			open[n] = i
			n++
			i++
		case ')', ']', '}':
			l.off = i
			if n == 0 {
				return c == '}'
			}
			if o := s[open[n-1]]; o != '(' && c != o+2 || o == '(' && c != ')' { // in ASCII, [ and { are two before ] and }
				return false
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
					l.off = i
					return false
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
			l.off = i
			l.scanRune()
			if len(l.errs) > 0 {
				return false
			}
			i = l.off
		default: // a quote
			raw := s[i-1] == 'r' && !isIdent(s[i-2]) && s[i-2] != '@'
			generic := n > 0 && s[open[n-1]] == '[' && isIdent(s[open[n-1]-1])
			end, ok := stringEnd(s, i, c, raw, 0)
			if !ok || s[i-1] == 'r' && isDigit(s[i-2]) || c == '\'' && mayBeLifetime(s, i, generic) {
				l.off = i
				return false
			}
			i = end
		}
	}
	l.off = len(s)
	return false
}

// declares reports whether a line may start a declaration, which the body of a
// function that lacks a brace does not swallow.
func declares(line string) bool {
	if line == "" || line[0] == '\t' || line[0] == ' ' || line[0] == '\n' {
		return false
	}
	if line[0] == '[' || line[0] == '@' {
		return true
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

// mayBeLifetime is scanLifetime for when the tokens before the quote are not known, only
// whether it is in brackets that follow a name. It is also true for a few strings.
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
	before := strings.TrimRight(s[:i], " \t\r\n")
	after := strings.TrimLeft(s[end:], " ")
	switch {
	case after == "":
		return false
	case strings.HasSuffix(before, "&") || strings.HasSuffix(before, "mut"):
		c := after[0]
		return len(after) < len(s)-end && (isLetter(c) || c == '[' || c == '&' || c == '?')
	case generic && (strings.HasSuffix(before, "[") || strings.HasSuffix(before, ",")):
		return after[0] == ']' || after[0] == ','
	}
	return false
}
