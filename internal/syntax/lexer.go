package syntax

import (
	"slices"
	"sync"
)

type lexer struct {
	src      string
	off      int
	toks     []Token
	comments []Comment
	errs     []Error
	open     int32 // where the first string or comment without an end begins, or -1
	// What the lexer skips only leaves its braces. skipped is where those of functions
	// begin.
	skips   skips
	skipped []int32
	from    *[]Token // what holds the tokens, to use it again
}

var tokens = sync.Pool{New: func() any { return new([]Token) }}

// newLexer returns a lexer with room for a number of tokens.
func newLexer(src string, off, room int) *lexer {
	buf := tokens.Get().(*[]Token)
	return &lexer{src: src, off: off, toks: slices.Grow((*buf)[:0], room+8), open: -1, from: buf}
}

// free lets others use the space of the tokens. Nobody can look at them after it.
func (l *lexer) free() {
	*l.from = l.toks[:0]
	tokens.Put(l.from)
	l.toks, l.from = nil, nil
}

func isLetter(c byte) bool { return c|0x20 >= 'a' && c|0x20 <= 'z' || c == '_' }
func isDigit(c byte) bool  { return c >= '0' && c <= '9' }
func isIdent(c byte) bool  { return isLetter(c) || isDigit(c) }
func isSpace(c byte) bool  { return c == ' ' || c == '\t' || c == '\n' || c == '\r' }

func (l *lexer) at(i int) byte {
	if i < len(l.src) {
		return l.src[i]
	}
	return 0
}

func (l *lexer) errorf(pos, end int, msg string) {
	l.errs = append(l.errs, Error{int32(pos), int32(end), msg})
}

// unclosed reports a string or a comment that has no end.
func (l *lexer) unclosed(pos, end int, msg string) {
	if l.open < 0 {
		l.open = int32(pos)
	}
	l.errorf(pos, end, msg)
}

// run tokenizes from from on, until the end of the text or until done says that it is
// enough. A last token tells where it stopped.
func (l *lexer) run(from int, done func() bool) {
	src := l.src
	if from == 0 && len(src) >= 3 && src[:3] == "\ufeff" {
		l.off = 3
	}
	if from == 0 && l.off+1 < len(l.src) && l.src[l.off] == '#' && l.src[l.off+1] == '!' {
		l.off = lineEnd(l.src, l.off)
	}
	pendingNL := false
	skip := skipping{what: l.skips}
	for {
		nl := l.skipSpace()
		if l.skips == skipsAll {
			l.comments = l.comments[:0]
		}
		pos := l.off
		if pos >= len(l.src) || done() {
			l.toks = append(l.toks, Token{int32(pos), int32(pos), EOF, true})
			return
		}
		k := l.scan()
		if l.off <= pos { // never stall on unexpected input
			l.off = pos + 1
		}
		if k == Unknown { // already reported
			pendingNL = pendingNL || nl
			continue
		}
		nl = nl || pendingNL || len(l.toks) == 0
		l.toks = append(l.toks, Token{int32(pos), int32(l.off), k, nl})
		pendingNL = false
		if l.skips != skipsNothing && skip.opens(k, nl) {
			if end, ok := bodyEnd(src, l.off); ok {
				if skip.of == KwFn {
					l.skipped = append(l.skipped, int32(pos))
				}
				l.toks = append(l.toks, Token{int32(end), int32(end) + 1, RBrace, true})
				l.off = end + 1
			}
		}
	}
}

func lineEnd(s string, i int) int {
	for i < len(s) && s[i] != '\n' {
		i++
	}
	return i
}

// skipSpace skips blanks and comments and reports whether it crossed a line.
func (l *lexer) skipSpace() (nl bool) {
	for l.off < len(l.src) {
		c := l.src[l.off]
		switch {
		case c == '\n':
			nl = true
			l.off++
		case c == ' ' || c == '\t' || c == '\r' || c == '\f' || c == '\v':
			l.off++
		case c == '/' && l.at(l.off+1) == '/':
			start := l.off
			l.off = lineEnd(l.src, l.off)
			end := l.off
			if end > start && l.src[end-1] == '\r' {
				end--
			}
			l.comments = append(l.comments, Comment{int32(start), int32(end)})
		case c == '/' && l.at(l.off+1) == '*':
			start := l.off
			end, ok := blockCommentEnd(l.src, l.off)
			if !ok {
				l.unclosed(start, start+2, "unterminated block comment")
			}
			for i := start; i < end; i++ {
				if l.src[i] == '\n' {
					nl = true
					break
				}
			}
			l.off = end
			l.comments = append(l.comments, Comment{int32(start), int32(end)})
		default:
			return nl
		}
	}
	return nl
}

// blockCommentEnd returns the offset after the comment at i. V comments nest,
// except that "/*/" does not open a nested comment.
func blockCommentEnd(s string, i int) (int, bool) {
	depth := 1
	i += 2
	for i < len(s) {
		if i+1 < len(s) && s[i] == '/' && s[i+1] == '*' && (i+2 >= len(s) || s[i+2] != '/') {
			depth++
			i += 2
		} else if i+1 < len(s) && s[i] == '*' && s[i+1] == '/' {
			depth--
			i += 2
			if depth == 0 {
				return i, true
			}
		} else {
			i++
		}
	}
	return len(s), false
}

func (l *lexer) prevKind() Kind {
	if len(l.toks) == 0 {
		return EOF
	}
	return l.toks[len(l.toks)-1].Kind
}

// resumes reports whether the word k that begins at start goes on with an expression
// after a dot, as in `x. in list`. The name after the dot is not written yet.
func (l *lexer) resumes(k Kind, start int) bool {
	switch k {
	case KwIn, KwIs, KwAs, KwOr:
		return int(l.toks[len(l.toks)-1].End) < start
	}
	return false
}

func (l *lexer) scan() Kind {
	c := l.src[l.off]
	switch {
	case isLetter(c) || c == '@' && isLetter(l.at(l.off+1)):
		start := l.off
		l.off++
		for l.off < len(l.src) && isIdent(l.src[l.off]) {
			l.off++
		}
		word := l.src[start:l.off]
		if q := l.at(l.off); q == '\'' || q == '"' {
			switch word {
			case "r":
				l.scanString(q, true)
				return String
			case "c", "js":
				l.scanString(q, false)
				return String
			}
		}
		if k, ok := keywords[word]; ok && (l.prevKind() != Dot || l.resumes(k, start)) {
			return k
		}
		return Name
	case isDigit(c) || c == '.' && isDigit(l.at(l.off+1)) && l.prevKind() != Dot:
		l.scanNumber()
		return Number
	case c == '\'' && l.scanLifetime():
		return Lifetime
	case c == '\'' || c == '"':
		l.scanString(c, false)
		return String
	case c == '`':
		l.scanRune()
		return Rune
	}
	return l.scanOperator(c)
}

// scanLifetime recognizes &'a T, [ 'a ] and [ 'a, T ]. A quote that closes right
// after the word is always a string.
func (l *lexer) scanLifetime() bool {
	prev := l.prevKind()
	if prev != Amp && prev != LBrack && prev != Comma && prev != KwMut {
		return false
	}
	i := l.off + 1
	if !isLetter(l.at(i)) {
		return false
	}
	for isIdent(l.at(i)) {
		i++
	}
	end := i
	if l.at(i) == '\'' {
		return false
	}
	for l.at(i) == ' ' {
		i++
	}
	c := l.at(i)
	if prev == Amp || prev == KwMut {
		if i == end || !(isLetter(c) || c == '[' || c == '&' || c == '?') {
			return false
		}
	} else {
		// A generic list is attached to a name and holds no closing quote.
		if c != ']' && c != ',' || !l.inGenericList() {
			return false
		}
		for j := i; j < len(l.src) && l.src[j] != '\n' && l.src[j] != ']'; j++ {
			if l.src[j] == '\'' && !isLetter(l.at(j+1)) {
				return false
			}
		}
	}
	l.off = end
	return true
}

// inGenericList reports whether the innermost open bracket follows a name directly.
func (l *lexer) inGenericList() bool {
	depth := 0
	for i := len(l.toks) - 1; i > 0; i-- {
		switch t := l.toks[i]; t.Kind {
		case RBrack:
			depth++
		case LBrack:
			if depth == 0 {
				q := l.toks[i-1]
				return q.Kind == Name && q.End == t.Pos || q.Kind == KwFn
			}
			depth--
		case LBrace, RBrace, LParen, Semi:
			return false
		}
	}
	return false
}

func (l *lexer) scanNumber() {
	i := l.off
	if l.src[i] == '0' && (l.at(i+1)|0x20 == 'x' || l.at(i+1)|0x20 == 'b' || l.at(i+1)|0x20 == 'o') {
		i += 2
		for isIdent(l.at(i)) {
			i++
		}
		l.off = i
		return
	}
	digits := func() {
		for isDigit(l.at(i)) || l.at(i) == '_' {
			i++
		}
	}
	// exponent returns where the digits of an exponent at i start, 0 for none.
	exponent := func(i int) int {
		if l.at(i)|0x20 != 'e' {
			return 0
		}
		i++
		if l.at(i) == '+' || l.at(i) == '-' {
			i++
		}
		if !isDigit(l.at(i)) {
			return 0
		}
		return i
	}
	digits()
	// "1..5" is a range and "1.str()" is a call, but "1.e5" is a number.
	if l.at(i) == '.' && l.at(i+1) != '.' && (!isLetter(l.at(i+1)) || exponent(i+1) > 0) {
		i++
		digits()
	}
	if j := exponent(i); j > 0 {
		i = j
		digits()
	}
	l.off = i
}

func (l *lexer) scanRune() {
	start := l.off
	end, ok := runeEnd(l.src, start)
	l.off = end
	if !ok {
		l.errorf(start, end, "unterminated rune literal")
	}
}

// runeEnd returns the offset after the rune literal at i, or that of the end of its
// line if it is not closed.
func runeEnd(s string, i int) (int, bool) {
	i++
	for i < len(s) && s[i] != '\n' {
		switch s[i] {
		case '\\':
			i++
		case '`':
			return i + 1, true
		}
		i++
	}
	return min(i, len(s)), false
}

// scanString consumes the literal whose opening quote is at l.off.
func (l *lexer) scanString(quote byte, raw bool) {
	start := l.off
	end, ok := stringEnd(l.src, start, quote, raw, 0)
	if !ok {
		// Most likely the closing quote has not been typed yet: end the literal
		// at its line, so that the rest of the file still parses.
		end = lineEnd(l.src, start)
		l.unclosed(start, end, "unterminated string literal")
	}
	l.off = end
}

// maxQuotes is how deep strings can be nested in the interpolations of others.
const maxQuotes = 50

// stringEnd returns the offset after the closing quote of the string at i, which
// lies inside of depth other strings.
func stringEnd(s string, i int, quote byte, raw bool, depth int) (int, bool) {
	if depth > maxQuotes {
		return len(s), false
	}
	i++
	for i < len(s) {
		switch c := s[i]; {
		case c == quote:
			return i + 1, true
		case c == '\\' && !raw:
			i += 2
		case c == '$' && !raw && i+1 < len(s) && s[i+1] == '{':
			end, ok := interpolationEnd(s, i+2, depth)
			if !ok {
				return len(s), false
			}
			i = end
		default:
			i++
		}
	}
	return len(s), false
}

// interpolationEnd returns the offset after the brace closing the ${ whose
// contents start at i. The string it belongs to lies inside of others.
func interpolationEnd(s string, i, strings int) (int, bool) {
	depth := 1
	for i < len(s) {
		switch c := s[i]; {
		case c == '{':
			depth++
			i++
		case c == '}':
			depth--
			i++
			if depth == 0 {
				return i, true
			}
		case c == '\'' || c == '"':
			raw := i > 0 && s[i-1] == 'r' && (i < 2 || !isIdent(s[i-2]))
			end, ok := stringEnd(s, i, c, raw, strings+1)
			if !ok {
				return len(s), false
			}
			i = end
		case c == '`':
			j := i + 1
			for j < len(s) && s[j] != '`' && s[j] != '\n' {
				if s[j] == '\\' {
					j++
				}
				j++
			}
			i = j + 1
		case c == '/' && i+1 < len(s) && s[i+1] == '*':
			i, _ = blockCommentEnd(s, i)
		default:
			i++
		}
	}
	return len(s), false
}

func (l *lexer) scanOperator(c byte) Kind {
	c1, c2, c3 := l.at(l.off+1), l.at(l.off+2), l.at(l.off+3)
	take := func(n int, k Kind) Kind { l.off += n; return k }
	switch c {
	case '(':
		return take(1, LParen)
	case ')':
		return take(1, RParen)
	case '[':
		return take(1, LBrack)
	case ']':
		return take(1, RBrack)
	case '{':
		return take(1, LBrace)
	case '}':
		return take(1, RBrace)
	case ',':
		return take(1, Comma)
	case ';':
		return take(1, Semi)
	case '?':
		return take(1, Question)
	case '$':
		return take(1, Dollar)
	case '~':
		return take(1, Tilde)
	case '@':
		if c1 == '[' {
			return take(2, AttrOpen)
		}
	case '#':
		if c1 == '[' {
			return take(2, HashLBrack)
		}
		l.off = lineEnd(l.src, l.off)
		return Hash
	case ':':
		if c1 == '=' {
			return take(2, Define)
		}
		return take(1, Colon)
	case '.':
		if c1 == '.' {
			if c2 == '.' {
				return take(3, Ellipsis)
			}
			return take(2, DotDot)
		}
		return take(1, Dot)
	case '!':
		if c1 == '=' {
			return take(2, Ne)
		}
		if c1 == 'i' && (c2 == 'n' || c2 == 's') && isSpace(c3) {
			if c2 == 'n' {
				return take(3, NotIn)
			}
			return take(3, NotIs)
		}
		return take(1, Not)
	case '=':
		if c1 == '=' {
			return take(2, Eq)
		}
		return take(1, Assign)
	case '+':
		switch c1 {
		case '+':
			return take(2, Inc)
		case '=':
			return take(2, PlusAssign)
		}
		return take(1, Plus)
	case '-':
		switch c1 {
		case '-':
			return take(2, Dec)
		case '=':
			return take(2, MinusAssign)
		}
		return take(1, Minus)
	case '*':
		if c1 == '*' {
			if c2 == '=' {
				return take(3, PowerAssign)
			}
			return take(2, Power)
		}
		if c1 == '=' {
			return take(2, StarAssign)
		}
		return take(1, Star)
	case '/':
		if c1 == '=' {
			return take(2, SlashAssign)
		}
		return take(1, Slash)
	case '%':
		if c1 == '=' {
			return take(2, PercentAssign)
		}
		return take(1, Percent)
	case '^':
		if c1 == '=' {
			return take(2, CaretAssign)
		}
		if p := l.prevKind(); (p == Amp || p == LBrack || p == Comma) && isLetter(c1) {
			l.off++
			for isIdent(l.at(l.off)) {
				l.off++
			}
			return Lifetime
		}
		return take(1, Caret)
	case '&':
		if c1 == '&' {
			if c2 == '=' {
				return take(3, AmpAssign)
			}
			return take(2, AndAnd)
		}
		if c1 == '=' {
			return take(2, AmpAssign)
		}
		return take(1, Amp)
	case '|':
		if c1 == '|' {
			if c2 == '=' {
				return take(3, PipeAssign)
			}
			return take(2, OrOr)
		}
		if c1 == '=' {
			return take(2, PipeAssign)
		}
		return take(1, Pipe)
	case '<':
		switch c1 {
		case '<':
			if c2 == '=' {
				return take(3, ShlAssign)
			}
			return take(2, Shl)
		case '=':
			return take(2, Le)
		case '-':
			return take(2, Arrow)
		}
		return take(1, Lt)
	case '>':
		if c1 == '>' {
			if c2 == '>' {
				if c3 == '=' {
					return take(4, UShrAssign)
				}
				return take(3, UShr)
			}
			if c2 == '=' {
				return take(3, ShrAssign)
			}
			return take(2, Shr)
		}
		if c1 == '=' {
			return take(2, Ge)
		}
		return take(1, Gt)
	}
	start := l.off
	l.off++
	for l.off < len(l.src) && l.src[l.off]&0xC0 == 0x80 {
		l.off++
	}
	l.errorf(start, l.off, "invalid character `"+l.src[start:l.off]+"`")
	return Unknown
}
