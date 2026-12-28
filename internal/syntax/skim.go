package syntax

import "strings"

// Skim parses what a file declares, without its comments and without what is inside of
// its functions and types: their braces have nothing between them, and nothing fills them
// later. In broken code a declaration may end at another place than for Parse.
func Skim(src string) *File {
	l := newLexer(src, 0, len(src)/16)
	l.skips = skipsAll
	l.run(0, func() bool { return false })
	f, sure := l.file()
	if !sure || len(f.errors) > 0 {
		return Heads(src)
	}
	return f
}

// Imports parses only what a file imports, which is almost always at its beginning.
func Imports(src string) []*ImportDecl {
	l := newLexer(src, 0, 64)
	l.skips = skipsAll
	attrs := -1 // the first token of those that may be the attributes of a declaration
	l.run(0, func() bool {
		if l.off > 0 && src[l.off-1] != '\n' {
			return false
		}
		word := src[l.off:]
		n := 0
		for n < len(word) && isIdent(word[n]) {
			n++
		}
		switch keywords[word[:n]] {
		case KwModule, KwImport:
			attrs = -1
			return false
		}
		if attrs < 0 && (word[0] == '@' || word[0] == '[') {
			attrs = len(l.toks)
		}
		return n > 0
	})
	end := l.toks[len(l.toks)-1]
	if attrs >= 0 && attrs < len(l.toks) {
		l.toks = append(l.toks[:attrs], Token{end.Pos, end.Pos, EOF, true})
	}
	rest := src[end.Pos:]
	f, _ := l.file()
	if len(f.errors) > 0 || hasWord(rest, "import") {
		return Skim(src).Imports
	}
	return f.Imports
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
