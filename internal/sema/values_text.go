package sema

import (
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// shown looks at x, of type t, where a string shows it: `${x}` or `${x:08.2f}`.
func (c *checker) shown(x syntax.Expr, t Type) {
	if !known(t) {
		return
	}
	if c.under(t) == Char {
		c.mistake(x, "format", "a `char` cannot go in a string: convert it, as in `u8("+c.source(x)+").ascii_str()`")
		return
	}
	c.callsNothing(x, t, nil)
	src, at := c.unit.File.Src, x.End()
	for at < len(src) && (src[at] == ' ' || src[at] == '\t') {
		at++
	}
	if at >= len(src) || src[at] != ':' {
		return
	}
	at++
	var letter byte
	place, depth, plus, point := at, 0, false, false
	for i := at; i < len(src); i++ {
		b := src[i]
		switch {
		case b == '(':
			depth++
		case b == ')' && depth > 0:
			depth--
		case b == '}' && depth > 0:
			c.formatError(at, i, "the `(` of this format is not closed")
			return
		case depth > 0 || b == ' ' || b == '-' || isDigit(b):
		case b == '+':
			plus = true
		case b == '.':
			point = true
		case b|0x20 >= 'a' && b|0x20 <= 'z':
			if letter != 0 {
				c.formatError(place, i+1, "only one letter goes in a format")
				return
			}
			letter, place = b, i
		case b == '}':
			if letter != 0 {
				c.lettered(x, t, letter, place, plus, point)
			}
			return
		default:
			c.formatError(i, i+1, "`"+string(rune(b))+"` means nothing in a format: only a width, a precision and a letter go there, as in `08.2f`")
			return
		}
	}
}

func isDigit(b byte) bool { return '0' <= b && b <= '9' }

func (c *checker) formatError(from, to int, msg string) {
	c.mistake(syntax.Span{P: int32(from), E: int32(to)}, "format", msg)
}

// lettered looks at the letter of a format, which is at a place.
func (c *checker) lettered(x syntax.Expr, t Type, letter byte, at int, plus, point bool) {
	if !strings.ContainsRune("duxXobcsSeEfFgGrRp", rune(letter)) {
		c.formatError(at, at+1, "`"+string(rune(letter))+"` is not the letter of a format: use one such as `d`, `x`, `f`, `s` or `p`")
		return
	}
	if plus && strings.ContainsRune("boxX", rune(letter)) {
		c.formatError(at, at+1, "`+` does not go with `"+string(rune(letter))+"`: only decimal numbers show their sign")
		return
	}
	u := c.under(t)
	p, isPointer := u.(*Pointer)
	switch {
	case u == Voidptr || u == Byteptr || u == Charptr || u == Nil:
		if isPointer = true; u == Byteptr && letter != 'p' {
			u = U8
		}
	case isPointer && letter != 'p':
		u = c.under(p.Elem)
	}
	var letters string
	class, _ := numeric(u)
	switch {
	case u == nil:
		return
	case isFloat(u):
		letters = "eEfFgG"
	case point:
		c.formatError(at, at+1, "only a decimal number has a precision, and this is `"+c.fmt(settle(t))+"`")
		return
	case u == String:
		letters = "sSrR"
	case class == unsigned && u != Rune && u != Char:
		letters = "uxXobc"
	case class != notNumber && u != Char:
		letters = "dxXobc"
	default:
		letters = "sS"
	}
	n, isNamed := t.(*Named)
	switch {
	case strings.ContainsRune(letters, rune(letter)),
		letter == 'p' && (isPointer || c.isReference(x) || c.fromInterface(x)),
		letter|0x20 == 's' && (isPointer || isNamed && c.isAlias(n)),
		letter|0x20 == 'x' && u == Voidptr:
		return
	}
	c.formatError(at, at+1, "`"+string(rune(letter))+"` is not how `"+c.fmt(settle(t))+"` is shown: use `"+letters[:1]+"`")
}
