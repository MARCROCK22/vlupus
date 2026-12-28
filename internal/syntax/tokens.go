package syntax

import "strings"

// Tokens returns the tokens between two places of src as the parser reads them, the
// comments between them and what is wrong with them.
func Tokens(src string, from, to int) ([]Token, []Comment, []Error) {
	l := newLexer(src[:to], from, (to-from)/4)
	l.run(from, func() bool { return false })
	return l.toks[:len(l.toks)-1], l.comments, l.errs
}

// Interpolations calls f with where what is inside of each ${ } of a string literal
// begins and ends, counted from the beginning of the literal.
func Interpolations(lit string, f func(from, to int)) {
	i := 0
	if lit[0] != '\'' && lit[0] != '"' {
		if lit[0] != 'j' { // js'a'; the others have none
			return
		}
		i = len("js")
	}
	if !strings.Contains(lit, "${") {
		return
	}
	quote := lit[i]
	for i++; i < len(lit); {
		switch {
		case lit[i] == '\\':
			i += 2
		case lit[i] == quote:
			return
		case lit[i] == '$' && i+1 < len(lit) && lit[i+1] == '{':
			end, ok := interpolationEnd(lit, i+2, 0)
			if !ok {
				return
			}
			f(i+2, end-1)
			i = end
		default:
			i++
		}
	}
}
