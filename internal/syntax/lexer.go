package syntax

import (
	"slices"
	"strconv"
	"strings"
	"sync"
	"unicode/utf8"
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
		if nl && k == Name && l.prevKind() == Dot { // it may begin another statement
			k = max(k, keyword(src[pos:l.off]))
		}
		l.toks = append(l.toks, Token{int32(pos), int32(l.off), k, nl})
		pendingNL = false
		if l.skips != skipsNothing && !(k == LBrace && packs(src[l.off:])) && skip.opens(k, nl, nl && (pos == 0 || src[pos-1] == '\n')) {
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
		case c == ' ' || c == '\t' || c == '\r':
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
			case "r", "c", "js":
				l.scanString(q, word[0])
				return String
			}
		}
		if k := keyword(word); k != 0 && (l.prevKind() != Dot || l.resumes(k, start)) {
			return k
		}
		return Name
	case isDigit(c) || c == '.' && isDigit(l.at(l.off+1)) && l.prevKind() != Dot:
		l.scanNumber()
		return Number
	case c == '\'' && l.scanLifetime():
		return Lifetime
	case c == '\'' || c == '"':
		l.scanString(c, 0)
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
	start := l.off
	if l.src[start] == '0' {
		switch l.at(start+1) | 0x20 {
		case 'x':
			l.scanDigits(16, "hexadecimal")
			return
		case 'b':
			l.scanDigits(2, "binary")
			return
		case 'o':
			l.scanDigits(8, "octal")
			return
		}
	}
	i := l.decimals(start)
	point := false
	// "1..5" is a range and "1.str()" is a call, but "1.e5" is a number.
	if l.at(i) == '.' {
		switch c := l.at(i + 1); {
		case isDigit(c) || c|0x20 == 'e':
			i, point = l.decimals(i+1), true
		case i+1 == len(l.src) || isSpace(c) || c == ',' || c == ';' || c == ')' || c == ']' || c == '}':
			i, point = i+1, true
		}
	}
	exponent, digits := l.at(i)|0x20 == 'e', true
	if exponent {
		i++
		if l.at(i) == '+' || l.at(i) == '-' {
			i++
		}
		from := i
		i = l.decimals(i)
		digits = i > from
	}
	if (point || exponent) && l.at(i) == '.' && isDigit(l.at(i+1)) {
		msg := "a number has only one decimal point"
		if exponent {
			msg = "an exponent has no decimal point"
		}
		l.errorf(i, i+1, msg)
		i = l.decimals(i + 1)
	}
	if isLetter(l.at(i)) {
		for isIdent(l.at(i)) {
			i++
		}
		l.errorf(start, i, "`"+l.src[start:i]+"` is not a number, and a name cannot begin with a digit")
	} else if !digits {
		l.errorf(start, i, "the exponent of this number has no digits")
	}
	l.off = i
}

// decimals returns where the digits that begin at i end.
func (l *lexer) decimals(i int) int {
	from := i
	for isDigit(l.at(i)) || l.at(i) == '_' {
		if l.src[i] == '_' && (i == from || !isDigit(l.at(i+1))) {
			l.misplaced(i)
		}
		i++
	}
	return i
}

func (l *lexer) misplaced(i int) {
	l.errorf(i, i+1, "`_` can only be between two digits of a number")
}

// scanDigits consumes a number such as 0xff.
func (l *lexer) scanDigits(base byte, name string) {
	start := l.off
	i := start + 2
	for l.off = i; isIdent(l.at(l.off)); l.off++ {
	}
	if i == l.off {
		l.errorf(start, i, "this "+name+" number has no digits")
	}
	for from := i; i < l.off; i++ {
		c := l.src[i]
		value := c - '0'
		if c >= 'A' {
			value = c | 0x20 - 'a' + 10
		}
		if c == '_' {
			if i == from || i+1 == l.off || l.src[i+1] == '_' {
				l.misplaced(i)
				return
			}
		} else if value >= base {
			l.errorf(i, i+1, "`"+l.src[i:i+1]+"` is not a digit of a "+name+" number")
			return
		}
	}
}

func (l *lexer) scanRune() {
	start := l.off
	end, ok := runeEnd(l.src, start)
	l.off = end
	if !ok {
		l.errorf(start, end, "unterminated rune literal")
		return
	}
	if strings.IndexByte(l.src[start:end], '\n') >= 0 {
		l.errorf(start, end, "a rune literal goes in one line; the end of a line is `\\n`")
		return
	}
	n := 0
	for i := start + 1; i < end-1; n++ {
		if l.src[i] == '\\' {
			to := l.escape(i)
			if to < 0 {
				return
			}
			i = bytesEnd(l.src[:end-1], i, to)
			continue
		}
		_, size := utf8.DecodeRuneInString(l.src[i:])
		i += size
	}
	if n == 0 {
		l.errorf(start, end, "empty rune literal")
	} else if n > 1 {
		l.errorf(start, end, "a rune literal has only one character; use quotes for a string")
	}
}

// escape reports what is wrong with the escape at i and returns where it ends, or -1.
func (l *lexer) escape(i int) int {
	digits := 0
	switch c := l.at(i + 1); c {
	case 'x':
		digits = 2
	case 'u':
		digits = 4
	case 'U':
		digits = 8
	case 'e', 'n', 'r', 't', 'v', 'a', 'f', 'b', '\\', '`', '$', '@', '?', '{', '}', '\'', '"', '\n', '\r':
		return i + 2
	default:
		if isDigit(c) {
			if n := i + 4; n <= len(l.src) && strings.Trim(l.src[i+1:n], "01234567") == "" {
				if c > '3' {
					l.errorf(i, n, "`"+l.src[i:n]+"` is more than a byte holds: the last one is `\\377`")
				}
				return n
			}
			return i + 2
		}
		_, size := utf8.DecodeRuneInString(l.src[i+1:])
		l.errorf(i, i+1+size, "unknown escape `"+l.src[i:i+1+size]+"`")
		return -1
	}
	end := min(i+2+digits, len(l.src))
	text := l.src[i+2 : end]
	n, err := strconv.ParseUint(text, 16, 32)
	switch {
	case err != nil || len(text) < digits:
		l.errorf(i, i+2, "`"+l.src[i:i+2]+"` needs "+strconv.Itoa(digits)+" hexadecimal digits")
		return -1
	case digits > 2 && !utf8.ValidRune(rune(n)):
		l.errorf(i, end, "`"+l.src[i:end]+"` is not a character")
		return -1
	}
	return end
}

// bytesEnd returns where the character ends whose first byte is the escape between two
// places of s, `\xe2\x98\x85`: the others follow it.
func bytesEnd(s string, from, to int) int {
	var text []byte
	for i, end := from, to; end <= len(s) && end-i == 4 && len(text) < utf8.UTFMax; i, end = end, end+4 {
		if s[i] != '\\' {
			break
		}
		digits, base := s[i+1:end], 8
		if digits[0] == 'x' {
			digits, base = digits[1:], 16
		}
		b, err := strconv.ParseUint(digits, base, 8)
		if err != nil {
			break
		}
		text = append(text, byte(b))
		if r, size := utf8.DecodeRune(text); r != utf8.RuneError || size > 1 {
			return end
		}
	}
	return to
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

// scanString consumes the literal whose opening quote is at l.off, after its prefix.
func (l *lexer) scanString(quote, prefix byte) {
	start := l.off
	end, ok := stringEnd(l.src, start, quote, prefix, 0)
	if !ok {
		// Most likely the closing quote has not been typed yet: end the literal
		// at its line, so that the rest of the file still parses.
		end = lineEnd(l.src, start)
		l.unclosed(start, end, "unterminated string literal")
	} else if prefix != 'r' && prefix != 'c' && strings.Contains(l.src[start:end], `\`) {
		l.escapes(start+1, end-1)
	}
	l.off = end
}

// escapes looks at the escapes of a string, but not at those of the strings inside of
// its interpolations.
func (l *lexer) escapes(i, end int) {
	for i < end {
		switch {
		case l.src[i] == '\\':
			i = max(i+2, l.escape(i))
		case l.src[i] == '$' && l.src[i+1] == '{':
			i, _ = interpolationEnd(l.src, i+2, 0)
		default:
			i++
		}
	}
}

// maxQuotes is how deep strings can be nested in the interpolations of others.
const maxQuotes = 50

// stringEnd returns the offset after the closing quote of the string at i, which
// lies inside of depth other strings. Only without the prefix c does V interpolate.
func stringEnd(s string, i int, quote, prefix byte, depth int) (int, bool) {
	if depth > maxQuotes {
		return len(s), false
	}
	i++
	for i < len(s) {
		switch c := s[i]; {
		case c == quote:
			return i + 1, true
		case c == '\\' && prefix != 'r':
			i += 2
		case c == '$' && prefix != 'r' && prefix != 'c' && i+1 < len(s) && s[i+1] == '{':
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

// prefixAt returns the r or the c that is the prefix of the string at i, 0 if there is
// none.
func prefixAt(s string, i int) byte {
	if i == 0 || s[i-1] != 'r' && s[i-1] != 'c' || i > 1 && (isIdent(s[i-2]) || s[i-2] == '@') {
		return 0
	}
	return s[i-1]
}

// interpolationEnd returns the offset after the brace closing the ${ whose
// contents start at i. The string it belongs to lies inside of others.
func interpolationEnd(s string, i, outer int) (int, bool) {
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
			end, ok := stringEnd(s, i, c, prefixAt(s, i), outer+1)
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
		if c1 == 'i' && (c2 == 'n' || c2 == 's') && (c3 == ' ' || c3 == '\t') {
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
		return take(1, Caret)
	case '&':
		if c1 == '&' {
			if c2 == '=' {
				return take(3, AndAssign)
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
				return take(3, OrAssign)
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
