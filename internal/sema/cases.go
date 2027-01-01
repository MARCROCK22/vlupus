package sema

import (
	"math"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of what the branches of a `match` are for, and of the ends of a range.

// cases follows what the branches of a `match` are for.
type cases struct {
	numbers map[int64]bool
	ranges  [][2]int64
	others  map[string]bool // types, and the rest as it is written
}

// afterElse reports the branches of a `match` that come after its `else`.
func (c *checker) afterElse(x *syntax.Match) {
	for i, b := range x.Branches {
		if b.Else && i+1 < len(x.Branches) {
			msg := "`else` must be the last branch of a `match`"
			if x.Branches[i+1].Else {
				msg = "a `match` has only one `else`"
			}
			c.rule(syntax.Span{P: b.P, E: b.P + int32(len("else"))}, Error, "exhaustive", msg)
			return
		}
	}
}

// cannotMatch reports x, of type t, if a `match` cannot be of it, or if the branches ask an option
// for something else than `none`. It is true then.
func (c *checker) cannotMatch(x *syntax.Match, t Type) bool {
	if isNone(bare(x.Subject)) {
		c.rule(x.Subject, Error, "condition", "`none` is always the same: there is nothing to match")
		return true
	}
	if _, ok := c.option(t).(*Option); !ok || !c.ruled() || len(c.tparams) > 0 {
		return false
	}
	for _, b := range x.Branches {
		for _, cond := range b.Conds {
			if !isNone(cond) {
				c.errorf(cond, "mismatch", "an option can only be compared with `none` here: unwrap it first, for example with `"+c.text(x.Subject)+"?`")
				return true
			}
		}
	}
	return false
}

// givesAlways reports x, which gives several values, if it is a `match` of a number or a string without
// an `else`. V takes a 0 for what nothing matches, but not where there are several.
func (c *checker) givesAlways(x syntax.Expr) {
	m, ok := bare(x).(*syntax.Match)
	if !ok || slices.ContainsFunc(m.Branches, func(b *syntax.MatchBranch) bool { return b.Else }) {
		return
	}
	if b, ok := c.under(c.info.typeOf(m.Subject)).(*Basic); ok && b != Bool {
		c.rule(syntax.Span{P: m.P, E: m.P + int32(len("match"))}, Error, "exhaustive", "this `match` gives several values, and needs an `else` for the rest")
	}
}

// matchesType reports x, a match that is not decided while the program is compiled, if it is about a type.
func (c *checker) matchesType(x *syntax.Match) {
	switch at := bare(x.Subject).(type) {
	case *syntax.Ident, *syntax.PrefixType, *syntax.ArrayType, *syntax.MapType:
		c.errorf(at, "undefined", "`"+c.text(at)+"` is a type, not a value: only `$match` asks which one it is")
	}
}

// notByType reports the type v that a branch is for where what is matched, of type t, can only be
// of one.
func (c *checker) notByType(x syntax.Expr, subject syntax.Expr, t, v Type) {
	if !known(t) || v == nil || !c.ruled() || len(c.tparams) > 0 {
		return
	}
	if n, ok := t.(*Named); ok && c.isAlias(n) && !c.isSum(t) {
		c.errorf(x, "variant", "`"+c.fmt(t)+"` is an alias, and always a `"+c.fmt(c.under(t))+"`: match its value")
		return
	}
	of := c.under(deref(t))
	if n, ok := of.(*Named); ok {
		o := c.w.decl(c.pkg, n)
		if n.foreign() || o == nil || o.Kind == SumObj || o.Kind == InterfaceObj {
			return
		}
	}
	if _, isID := subject.(*syntax.Ident); isID {
		if whole := c.whole(subject); !known(whole) || c.isSum(deref(whole)) || c.isInterface(deref(whole)) {
			return // the type that it is known to have
		}
	}
	c.errorf(x, "variant", "`"+c.text(subject)+"` is always a `"+c.fmt(deref(t))+"`: only a sum type or an interface can be matched by type")
}

// takenCase reports x, what a branch is for, if one before it is for that too. v is the type that it
// names, if it does.
func (c *checker) takenCase(x syntax.Expr, subject, v Type, seen *cases) {
	if c.silent() {
		return
	}
	again := func(what string) { c.errorf(x, "duplicate", "`"+what+"` is already handled above") }
	if seen.numbers == nil {
		seen.numbers, seen.others = map[int64]bool{}, map[string]bool{}
	}
	if r, ok := x.(*syntax.Range); ok {
		if r.Lo == nil || r.Hi == nil {
			return
		}
		low, ok := c.caseNumber(r.Lo, subject)
		high, both := c.caseNumber(r.Hi, subject)
		if !ok || !both || low > high {
			return
		}
		first, found := high, false
		for n := range seen.numbers {
			if low <= n && n <= first {
				first, found = n, true
			}
		}
		for _, s := range seen.ranges {
			if n := max(low, s[0]); n <= min(high, s[1]) && n <= first {
				first, found = n, true
			}
		}
		if found {
			again(strconv.FormatInt(first, 10))
		}
		seen.ranges = append(seen.ranges, [2]int64{low, high})
		return
	}
	if n, ok := c.caseNumber(x, subject); ok && isSpelled(x) {
		found := seen.numbers[n]
		for _, s := range seen.ranges {
			found = found || s[0] <= n && n <= s[1]
		}
		if found {
			again(c.text(x))
		}
		seen.numbers[n] = true
		return
	}
	key := c.text(x)
	if known(v) {
		key = "type " + c.fmt(v)
	} else if s, ok := x.(*syntax.StringLit); ok && len(s.Parts) == 0 && len(key) > 1 {
		key = "'" + strings.Trim(key, `'"`)
	}
	if seen.others[key] {
		again(c.text(x))
	}
	seen.others[key] = true
}

// isSpelled reports whether x is a number that is written there, and not a name for one.
func isSpelled(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Lit:
		return x.Kind == syntax.Number || x.Kind == syntax.Rune
	case *syntax.EnumVal:
		return true
	case *syntax.Paren:
		return isSpelled(x.X)
	case *syntax.Unary:
		return isSpelled(x.X)
	case *syntax.Call:
		return len(x.Args) == 1 && isSpelled(x.Args[0].X)
	}
	return false
}

// caseNumber returns the integer that x is, if V knows it while it compiles. of is the type of what
// it is compared with.
func (c *checker) caseNumber(x syntax.Expr, of Type) (int64, bool) {
	if y, ok := x.(*syntax.EnumVal); ok {
		n, ok := deref(c.under(of)).(*Named)
		if !ok || !isEnum(c.w.decl(c.pkg, n)) || c.w.decl(c.pkg, n).HasAttr("_allow_multiple_values") {
			return 0, false
		}
		for _, f := range c.w.info(c.w.decl(c.pkg, n)).fields {
			if f.Name == Plain(y.Name.Name) {
				v := c.number(f)
				return v.n, v.ok
			}
		}
		return 0, false
	}
	c.runes = true
	defer func() { c.runes = false }()
	return c.constInt(x)
}

// runeOf returns the character that a literal such as `a` or `\n` is.
func runeOf(text string) (rune, bool) {
	text = strings.Trim(text, "`")
	if text == "" {
		return '`', false
	}
	if text[0] != '\\' {
		r, size := utf8.DecodeRuneInString(text)
		return r, size == len(text)
	}
	if len(text) < 2 {
		return 0, false
	}
	switch text[1] {
	case 'x', 'u', 'U':
		n, err := strconv.ParseInt(strings.Trim(text[2:], "{}"), 16, 32)
		return rune(n), err == nil
	case 'n':
		return '\n', true
	case 't':
		return '\t', true
	case 'r':
		return '\r', true
	case 'e':
		return 27, true
	case 'a':
		return 7, true
	case 'b':
		return 8, true
	case 'f':
		return 12, true
	case 'v':
		return 11, true
	}
	if '0' <= text[1] && text[1] <= '7' {
		n, err := strconv.ParseInt(text[1:], 8, 32)
		return rune(n), err == nil
	}
	return rune(text[1]), len(text) == 2
}

// rangeCase reports the range x of a branch if what is matched, of type t, cannot be in it.
func (c *checker) rangeCase(x *syntax.Range, t Type) {
	if c.silent() || len(c.tparams) > 0 || x.Lo == nil || x.Hi == nil {
		return
	}
	lo, hi := c.info.typeOf(x.Lo), c.info.typeOf(x.Hi)
	if !known(lo) || !known(hi) {
		return
	}
	a, b := settle(c.under(lo)), settle(c.under(hi))
	integer := func(t Type) bool { return isNumber(t) && !isFloat(t) }
	written, writtenToo := isSpelled(x.Lo) && integer(a), isSpelled(x.Hi) && integer(b)
	of := a
	switch {
	case identical(a, b):
	case !integer(a) || !integer(b) || !written && !writtenToo:
		c.errorf(x, "mismatch", "the ends of this range are not alike: `"+c.fmt(settle(lo))+"` and `"+c.fmt(settle(hi))+"`")
		return
	case !written:
	case !writtenToo, b == Rune:
		of = b
	}
	if s := settle(c.under(deref(t))); known(s) && !identical(s, of) && !(of == Rune && (s == U8 || s == Char)) &&
		!(written && writtenToo && of != Rune && (integer(s) || c.isKind(s, EnumObj))) {
		c.errorf(x, "mismatch", "a range of `"+c.fmt(of)+"` cannot have a `"+c.fmt(settle(t))+"` in it")
		return
	}
	for _, e := range []syntax.Expr{x.Lo, x.Hi} {
		if _, ok := c.caseNumber(e, t); !ok {
			c.errorf(e, "range", "the ends of this range have to be known while the code is compiled: write a number, a constant or a value of an enum")
			return
		}
	}
	c.upwards(x, t)
}

// upwards reports a range whose first end is after the other.
func (c *checker) upwards(x *syntax.Range, t Type) {
	low, ok := c.caseNumber(x.Lo, t)
	high, both := c.caseNumber(x.Hi, t)
	if ok && both && low > high {
		c.errorf(x, "range", "there is nothing between "+strconv.FormatInt(low, 10)+" and "+strconv.FormatInt(high, 10)+": the first has to be the lower one")
	}
}

// countsOver reports the range x of a loop, whose ends are of types lo and hi, if it has nothing or
// if its variable never gets to the end.
func (c *checker) countsOver(x *syntax.Range, lo, hi Type) {
	if c.silent() || len(c.tparams) > 0 || x.Lo == nil || x.Hi == nil || !known(lo) || !known(hi) {
		return
	}
	for _, e := range []syntax.Expr{x.Lo, x.Hi} {
		if isNone(bare(e)) {
			c.errorf(e, "range", "a range goes from an integer to another, and this is `none`")
			return
		}
	}
	if w, ok := writtenIn(x.Hi); ok && !w.minus && (w.huge || w.n > math.MaxInt64) {
		c.errorf(x.Hi, "range", "a range does not get to this number: the last one is "+strconv.Itoa(math.MaxInt64))
		return
	}
	u := c.under(lo)
	num, size := numeric(u)
	if (num == signed || num == unsigned) && size < 64 && lo != IntLit && u != Rune && settle(c.under(hi)) == Int {
		most := int64(1)<<size - 1
		if num == signed {
			most >>= 1
		}
		if n, ok := c.caseNumber(x.Hi, nil); ok && n > most {
			c.errorf(x, "range", "a `"+c.fmt(lo)+"` is never "+c.text(x.Hi)+", so this loop would not end: it goes up to "+strconv.FormatInt(most, 10))
			return
		}
	}
	c.upwards(x, nil)
}

// counted reports a guard that names more values than there are, or less. t is the type of them.
func (c *checker) counted(g *syntax.Guard, t Type, wrapped bool) {
	_, index := g.X.(*syntax.Index)
	if c.silent() || !known(t) || isVoid(t) || !wrapped && !index {
		return
	}
	n := 1
	if tup, ok := t.(*Tuple); ok {
		n = len(tup.Elems)
	}
	if n != len(g.Vars) {
		c.errorf(g.Vars[0], "count", "`"+c.text(g.X)+"` gives "+count(n, "value")+", and there is "+count(len(g.Vars), "variable"))
	}
}

// neverMatches reports whether subject, of type t, can never be what a branch of its `match` asks for: cond, of type of.
func (c *checker) neverMatches(subject, cond syntax.Expr, t, of Type) bool {
	if p, ok := c.under(t).(*Pointer); ok && !isA[*syntax.Ident](bare(subject)) { // V looks at what it refers to
		if t = p.Elem; t != nil && of == IntLit {
			of = Int
		}
	}
	if !known(t) || !known(of) || c.unit.File.Translated {
		return false
	}
	a, b := c.under(t), c.under(of)
	switch {
	case c.unmixable(t, of):
		return false
	case of == None:
		return !isOption(c.option(t)) && !isAddress(a) && !c.isIError(t)
	case a == Voidptr || b == Voidptr || b == Nil:
		return !isAddress(a) && !isA[*Fn](a)
	case isAddress(b) && !isAddress(a) && !c.isInterface(t):
		return true
	case a == Rune && isFloat(b) || b == Rune && isFloat(a):
		return true
	}
	if list, ok := bare(cond).(*syntax.ArrayLit); ok && elemOf(a) != nil { // V reads it without a thought for the other
		if len(list.Elems) == 0 || c.info == nil {
			return false
		}
		e := settle(c.info.typeOf(list.Elems[0]))
		return known(e) && known(elemOf(a)) && !identical(c.under(e), c.under(elemOf(a)))
	}
	return !c.assignable(t, of) && !c.assignable(of, t)
}
