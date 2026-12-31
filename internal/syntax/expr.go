package syntax

import (
	"slices"
	"strings"
)

func (p *parser) expr(prec int) Expr { return p.exprFrom(p.unary(), prec, false) }

// exprFrom continues an expression whose first operand is x. With appends set,
// `<<` takes the whole rest of the statement: `list << a & b`.
func (p *parser) exprFrom(x Expr, prec int, appends bool) Expr {
	p.depth++
	if p.depth <= maxDepth {
		x = p.exprRest(x, prec, appends)
	}
	p.depth--
	return x
}

func (p *parser) exprRest(x Expr, prec int, appends bool) Expr {
	start := int32(x.Pos())
	for n := 0; ; n++ {
		if n == maxChain { // every step makes the tree one level deeper
			p.unexpected("a simpler expression")
			return x
		}
		k := p.k()
		if !goesOn[k] {
			return x
		}
		if p.nl() && !p.continues(x, prec) {
			return x
		}
		switch {
		case k == Dot:
			// In a blank-separated list, a detached `.name` is the next enum value.
			if p.inList && !p.attached() {
				return x
			}
			x = p.selector(x)
			continue
		case k == LParen:
			if q, ok := x.(*Postfix); ok && (q.Op == Inc || q.Op == Dec) {
				return x
			}
			x = p.call(x)
			continue
		case (k == LBrack || k == HashLBrack) && !p.nl():
			x = p.index(x)
			continue
		case k == LBrace && p.startsStructLit(x):
			x = p.structLit(x)
			continue
		case p.inArrow && (k == KwOr || k == Not || k == Question):
			return x // `<-ch or {}` handles the receive
		case k == KwOr:
			if p.hdr != noHeader && p.peek(1).Kind != LBrace && !p.spare() {
				return x
			}
			p.next()
			var body *Block
			body = p.block()
			x = &OrExpr{exprNode{p.span(start)}, x, body}
			continue
		case k == Inc || k == Dec || k == Not || k == Question:
			if q, ok := x.(*Postfix); ok && k != Inc && k != Dec && (q.Op == Not || q.Op == Question) {
				p.forgive()
			}
			sign := p.next()
			if (k == Inc || k == Dec) && p.k() == Dollar && p.attached() { // `x++$` in translated C
				p.next()
			}
			if _, isIndex := x.(*Index); k == Question && isIndex {
				p.errorAt(sign.Pos, sign.End, "an index gives its error with `!`, not with `?`")
			} else if id, ok := x.(*Ident); ok && k == Question && p.k() == LParen && !p.nl() {
				p.errorAt(id.P, id.E, "a name with `?` cannot be called")
			} else if p.defers > 0 && (k == Question || k == Not) {
				p.errorAt(sign.Pos, sign.End, "`defer` runs when the function has already returned, so it cannot return an error")
			}
			x = &Postfix{exprNode{p.span(start)}, k, x}
			continue
		case k == KwAs:
			p.next()
			n := len(p.loose)
			t := p.typ()
			if _, missing := t.(*BadExpr); missing && len(p.loose) > n { // V looks for it, although only in its checker
				p.loose = p.loose[:n]
			}
			x = &AsExpr{exprNode{p.span(start)}, x, t}
			continue
		case k == Ellipsis && p.inIndex && p.attached(): // a[b...c], where the name after b. is not written yet
			p.unexpected("a name after `.`")
			dot := p.next().Pos + 1
			x = &Selector{exprNode{Span{start, dot}}, x, &Ident{exprNode{Span{dot, dot}}, ""}}
			var hi Expr
			if p.startsExpr() {
				hi = p.expr(precOr)
			}
			x = &Range{exprNode{p.span(start)}, x, hi}
			continue
		case k == DotDot || k == Ellipsis && prec <= precLowest && p.hdr >= strictHeader:
			if prec > precLowest {
				return x
			}
			if p.hdr == noHeader && !p.inIndex && !p.inList {
				p.forgive()
			}
			p.next()
			var hi Expr
			if p.startsExpr() || p.inIndex && p.nl() && p.k() != RBrack && p.k() != RBrace && p.k() != EOF && !p.startsDecl() {
				hi = p.expr(precOr)
			}
			x = &Range{exprNode{p.span(start)}, x, hi}
			continue
		case k == Arrow:
			if prec > precLowest || p.inIndex {
				return x
			}
			pos := p.next().Pos
			y := p.expr(precLowest)
			x = &Binary{exprNode{p.span(start)}, k, pos, x, y}
			continue
		case k == Shl && appends && !isCall(x):
			pos := p.next().Pos
			y := p.expr(precLowest)
			x = &Binary{exprNode{p.span(start)}, k, pos, x, y}
			continue
		}
		q := k.precedence()
		if k == Semi && p.goesOver(x) {
			p.skip()
			continue
		}
		if q == precLowest || q < prec {
			return x
		}
		if p.inList && !p.attached() && (k == Minus || k == Star || k == Amp) && p.peek(1).Pos == p.tok().End {
			return x // [1 -2]
		}
		pos := p.next().Pos
		sign := p.tok()
		var y Expr
		switch k {
		case KwIs, NotIs:
			y = p.isType()
		case KwIn, NotIn:
			y = p.expr(precSum)
			if p.k() == DotDot {
				p.next()
				hi := p.expr(precSum)
				y = &Range{exprNode{p.span(int32(y.Pos()))}, y, hi}
			}
		case Power:
			y = p.expr(precPower)
		default:
			y = p.expr(q + 1)
			if k == Minus && !p.translated && negatedTwice(y) {
				p.errorAt(sign.Pos, sign.End, "there are too many `-` here")
			}
		}
		x = &Binary{exprNode{p.span(start)}, k, pos, x, y}
		appends = false
	}
}

// negatedTwice reports whether x is a `-` before a literal that already has another, or
// parentheses: V does not subtract them.
func negatedTwice(x Expr) bool {
	negated := func(x Expr) Expr {
		if u, ok := x.(*Unary); ok && u.Op == Minus {
			return u.X
		}
		return nil
	}
	in := negated(x)
	if q, ok := in.(*Paren); ok {
		for ok {
			in = q.X
			q, ok = in.(*Paren)
		}
		if isLit(in) {
			return true
		}
	}
	lit, ok := negated(in).(*Lit)
	return ok && lit.Kind == Number
}

func isLit(x Expr) bool {
	switch x := x.(type) {
	case *Lit:
		return x.Kind != KwNone && x.Kind != KwNil
	case *StringLit:
		return len(x.Parts) == 0
	}
	return false
}

func isCall(x Expr) bool { _, ok := x.(*Call); return ok }

// goesOn has the tokens that can go on with an expression, which ends before any other.
var goesOn = func() (t [256]bool) {
	for k := range t {
		t[k] = Kind(k).precedence() != precLowest
	}
	for _, k := range []Kind{Dot, LParen, LBrack, HashLBrack, LBrace, Inc, Dec, Not, Question, DotDot, Ellipsis, Arrow, Semi, KwOr, KwAs} {
		t[k] = true
	}
	return t
}()

// isType parses the right side of `is`, which may list types: `x is A | B`.
func (p *parser) isType() Expr { return p.typ() }

// goesOver reports whether V does not see the `;` that comes next, because of what is after it.
func (p *parser) goesOver(x Expr) bool {
	switch k := p.peek(1).Kind; k {
	case Dot:
		return !p.inMap
	case Star, Amp, Arrow:
		return false
	case Plus, Minus:
		return p.indent(p.peek(1).Pos) > p.indent(int32(x.Pos()))
	default:
		return (k == KwAs || k.precedence() != precLowest) && (!k.IsKeyword() || !p.inInit && !p.inEnum)
	}
}

// continues reports whether the token on a new line belongs to expression x.
func (p *parser) continues(x Expr, prec int) bool {
	k := p.k()
	if k.IsKeyword() && (p.inEnum || p.inInit || p.peek(1).Kind == Colon) {
		return false
	}
	switch k {
	case Not, Question:
		return !p.lineEnds()
	case Dot:
		if !p.lineEnds() {
			return true
		}
		// `.name:` starts the next entry of a map keyed by enum values.
		if p.peek(2).Kind == Colon {
			return false
		}
		// `.name {` and `.name,` start the next branch of a match.
		return !(p.hdr >= strictHeader)
	case KwOr:
		return p.peek(1).Kind == LBrace
	case KwAs:
		return true
	case Star, Amp, Arrow:
		return false
	case Plus, Minus:
		return p.indent(p.pos()) > p.indent(int32(x.Pos()))
	case LParen: // the arguments may be one level deeper below the name
		switch x.(type) {
		case *Ident, *Selector:
			return prec == precLowest && p.indent(p.pos()) > p.indent(int32(x.Pos()))
		}
		return false
	case LBrace: // the fields may start on the next line
		return p.hdr == noHeader && typeLike(x) && p.looksStructLit()
	}
	return k.precedence() != precLowest
}

func (p *parser) startsExpr() bool { return startsWith(p.tok()) }

// startsWith reports whether an expression may begin with the token, in the line of the one
// before it.
func startsWith(t Token) bool {
	if t.NL {
		return false
	}
	switch t.Kind {
	case EOF, RParen, RBrack, RBrace, LBrace, Comma, Semi, Colon, Assign, Define:
		return false
	}
	return true
}

// typeLike reports whether x can name a struct type.
func typeLike(x Expr) bool {
	switch x := x.(type) {
	case *Ident:
		return isTypeName(x.Name)
	case *Selector:
		if id, ok := x.X.(*Ident); ok && (id.Name == "C" || id.Name == "JS") {
			return true
		}
		_, simple := x.X.(*Ident)
		return simple && isTypeName(x.Sel.Name)
	case *Index:
		return typeLike(x.X)
	case *Lit, *ArrayType, *MapType, *ChanType:
		return false
	}
	return false
}

func (p *parser) startsStructLit(x Expr) bool {
	if !typeLike(x) {
		// Lowercase struct names appear in translated C, and &int{5} allocates.
		id, ok := x.(*Ident)
		if ok && isBasic(id.Name) {
			return p.hdr == noHeader && p.attached() && !p.inIndex
		}
		if s, isSel := x.(*Selector); isSel {
			_, ok = s.X.(*Ident)
			id = s.Sel
		}
		if ix, isIndex := x.(*Index); isIndex { // name[int]{ a: 1 }
			return p.hdr == noHeader && p.attached() && p.peek(1).Kind != RBrace && p.looksStructLit() && path(ix.X)
		}
		return ok && id.Name != "" && p.hdr == noHeader && p.attached() && p.looksStructLit()
	}
	if s, ok := x.(*Selector); ok {
		if id, _ := s.X.(*Ident); id != nil && id.Name == "C" && strings.ToUpper(s.Sel.Name) == s.Sel.Name {
			return p.attached() && p.looksStructLit() || p.hdr == noHeader && p.looksStructLit()
		}
	}
	switch p.hdr {
	case strictHeader, branchHeader:
		return p.attached()
	case ifHeader:
		return p.attached() || p.peek(1).Kind != RBrace && p.looksStructLit()
	}
	return true
}

// path reports whether x is a name or mod.name.
func path(x Expr) bool {
	if s, ok := x.(*Selector); ok {
		x = s.X
	}
	_, ok := x.(*Ident)
	return ok
}

// looksStructLit reports whether the `{` at the cursor opens field values.
func (p *parser) looksStructLit() bool {
	a, b := p.peek(1), p.peek(2)
	switch {
	case a.Kind == RBrace || a.Kind == Ellipsis:
		return true
	case a.Kind == Name || a.Kind.IsKeyword():
		return b.Kind == Colon && p.peek(3).Kind != KwFor
	}
	return false
}

func (p *parser) structLit(typ Expr) Expr {
	s, open := &StructLit{Type: typ, LBrace: p.pos()}, p.i
	p.opens()
	p.within(func() {
		p.list(RBrace, func() {
			p.attrs()
			if p.k() == Ellipsis && len(s.Fields) > 0 {
				p.errorAt(p.pos(), p.tok().End, "`...` goes before the fields")
			}
			if len(s.Fields) > 0 && s.Fields[0].Spread && p.lacksColon() {
				a := &Arg{Name: p.ident()}
				p.forgive()
				a.X = p.expr(precLowest)
				a.Span = p.span(a.Name.P)
				s.Fields = append(s.Fields, a)
			} else {
				let, last := len(p.loose), p.toks[max(p.i-1, 0)].Kind
				sure := last == LBrace || last == Comma || endsLine(last) // or V goes on with the value before
				a := p.arg()
				s.Fields = append(s.Fields, a)
				if _, isMap := typ.(*MapType); p.k() == Colon && !p.nl() && sure && len(p.loose) == let && a.Name == nil && !s.Fields[0].Spread && !isMap {
					p.unexpected("`,`")
					p.next()
					p.expr(precLowest)
				}
			}
			p.comma()
			if s.Fields[len(s.Fields)-1].Spread && p.k() == Comma {
				p.skip()
			}
		})
	})
	if _, isArray := typ.(*ArrayType); !isArray {
		p.severalSince(open)
	}
	s.Span = p.span(int32(typ.Pos()))
	p.checkLit(s)
	return s
}

// lacksColon reports whether a field comes next without the `:` before its value, which V does
// not ask for after `...`.
func (p *parser) lacksColon() bool {
	n := p.peek(1)
	return (p.k() == Name || p.k().IsKeyword()) && (startsWith(n) || n.Kind == LBrace && !n.NL)
}

// checkLit looks at what arrays and channels do not have.
func (p *parser) checkLit(s *StructLit) {
	field := func(name string) *Ident {
		for _, a := range s.Fields {
			if a.Name != nil && a.Name.Name == name {
				return a.Name
			}
		}
		return nil
	}
	switch t := s.Type.(type) {
	case *Ident:
		if t.Name == "chan" {
			p.errorAt(t.P, t.E, "a channel needs the type of what it carries: `chan int{}`")
		}
	case *ArrayType:
		for _, a := range s.Fields {
			if a.Name == nil {
				p.errorAt(a.P, a.E, "the elements of an array go in brackets, and only `len`, `cap` and `init` in braces")
				break
			}
		}
		if id := field("packed"); id != nil && t.Len == nil {
			p.errorAt(id.P, id.E, "a packed array is `[]T{len: 8, packed: true}`, with a number for its length and nothing else")
		} else if id != nil {
			p.errorAt(id.P, id.E, "a packed array is `[8]T{packed: true}`, with nothing else in the braces")
		}
		if t.Len != nil && !isCounted(t) {
			for _, name := range []string{"len", "cap"} {
				if id := field(name); id != nil {
					p.errorAt(id.P, id.E, "the length of this array is in its type, so it has no `"+name+"`")
				}
			}
		} else if id := field("init"); id != nil && t.Len == nil && field("len") == nil {
			p.errorAt(id.P, id.E, "`init` needs `len`, the number of elements")
		}
	}
}

// arg parses a call argument or a struct field value.
func (p *parser) arg() *Arg {
	a := &Arg{}
	start := p.pos()
	if k := p.k(); (k == Name || k.IsKeyword()) && p.peek(1).Kind == Colon {
		a.Name = p.ident()
		p.next()
		if p.k() == Comma || p.k() == RBrace || p.k() == RParen || p.k() == EOF {
			a.X = p.bad("a value")
			a.Span = p.span(start)
			return a
		}
	}
	if p.k() == Ellipsis {
		p.next()
		a.Spread = true
	}
	for k := p.k(); k == KwMut || k == KwShared && (p.peek(1).Kind == Name || p.peek(1).Kind == KwShared) && !p.peek(1).NL; k = p.k() {
		if a.Mut {
			p.forgive()
		}
		p.next()
		a.Mut = true
	}
	a.X = p.expr(precLowest)
	a.Span = p.span(start)
	return a
}

func (p *parser) call(fn Expr) Expr { return p.callOf(fn, Casts(fn) || p.castsToC(fn)) }

// castsToC reports whether what comes next is the rest of `&C.name(x)`. It is also a cast for V,
// but may be the address of what a function returns, which takes any number of values.
func (p *parser) castsToC(fn Expr) bool {
	s, ok := fn.(*Selector)
	if !ok {
		return false
	}
	x, ok := s.X.(*Ident)
	if !ok || x.Name != "C" || x.P == 0 || p.src[x.P-1] != '&' {
		return false
	}
	end := p.closing(0)
	for i := 1; i < end; i++ {
		switch p.peek(i).Kind {
		case Comma:
			return false
		case LParen, LBrack, LBrace:
			i = max(i, p.closing(i))
		}
	}
	return end != 1
}

// Casts reports whether fn(x) is x as another type. V takes only one value there, and does
// not ask for the parenthesis that closes it.
func Casts(fn Expr) bool {
	capital := func(s string) bool { return s != "" && s[0] >= 'A' && s[0] <= 'Z' }
	if ix, ok := fn.(*Index); ok { // Tree[int](x)
		fn = ix.X
		if id, ok := fn.(*Ident); ok && isBasic(id.Name) {
			return false
		}
	}
	switch fn := fn.(type) {
	case *Ident: // the last two are structs of builtin
		return isBasic(fn.Name) || capital(fn.Name) || fn.Name == "array" || fn.Name == "mapnode"
	case *Selector:
		x, ok := fn.X.(*Ident)
		return ok && x.Name != "C" && capital(fn.Sel.Name)
	case *PrefixType, *ArrayType, *MapType:
		return true
	}
	return false
}

func (p *parser) callOf(fn Expr, cast bool) *Call {
	c := &Call{Fn: fn, LParen: p.pos(), RParen: -1}
	open, casts := p.i, p.casts
	if p.next(); cast {
		p.casts++
	}
	p.within(func() {
		p.inCall = !cast
		for {
			p.skipSemis()
			if p.k() == RParen {
				if c.RParen = p.pos(); cast {
					p.empty = p.i
				} else if p.empty > open && p.casts == 0 {
					p.checkLast(c)
				}
				p.next()
				return
			}
			if p.k() == EOF || p.k() == RBrace || p.startsDecl() {
				p.unexpected("`)`")
				return
			}
			before := p.i
			if cast {
				x := p.expr(precLowest)
				c.Args = append(c.Args, &Arg{Span: p.span(p.toks[before].Pos), X: x})
				for p.k() == Comma && p.closed(open) && p.allClosed(open) {
					if p.next(); p.k() == RParen {
						p.forgive()
						break
					}
					p.several = p.i
					c.Args = append(c.Args, p.arg())
				}
				if p.k() == RParen {
					c.RParen = p.pos()
				}
				p.mark(RParen)
				return
			}
			c.Args = append(c.Args, p.arg())
			if p.k() == Comma {
				p.next()
				continue
			}
			if p.i > before && !p.nl() && (p.startsExpr() || p.k() == LBrace && p.isArg() || p.k() != RParen && p.isEmpty()) { // V does not ask for the comma
				p.forgive()
				continue
			}
			if p.k() != RParen && !p.nl() && p.k() != EOF {
				p.unexpected("`,` or `)`")
				if p.k() == LBrace || p.k() == RBrack {
					return
				}
			} else if p.k() != RParen && p.nl() {
				// Arguments may be separated by line breaks, but a statement on
				// the next line means that the parenthesis is still missing.
				a := c.Args[len(c.Args)-1]
				if a.Name == nil && !a.Spread && p.indent(p.pos()) <= p.indent(c.LParen) && !p.closed(open) {
					p.unexpected("`)`")
					return
				}
			}
			if p.i == before {
				t := p.next()
				p.errorAt(t.Pos, t.End, "unexpected `"+p.describe(t)+"`")
			}
		}
	})
	p.casts = min(p.casts, casts)
	c.Span = p.span(int32(fn.Pos()))
	return c
}

// checkLast puts a BadExpr in a cast without a value that is at the end of what a call takes, where
// it needs one: V takes the `)` of the cast for its value and the next one for its end, so that the
// call has none.
func (p *parser) checkLast(c *Call) {
	if len(c.Args) == 0 {
		return
	}
	x := emptyCast(c.Args[len(c.Args)-1].X)
	if x == nil || strings.ContainsAny(p.src[x.RParen:c.RParen], "\n,") { // any of them ends the cast
		return
	}
	for i := 1; p.peek(i).Kind == RParen; i++ {
		if !slices.Contains(p.pairs()[p.decl:p.i], int32(p.i+i)) { // it closes nothing but this
			p.forgive()
			return
		}
	}
	at := Span{x.RParen, x.RParen}
	x.Args = []*Arg{{Span: at, X: &BadExpr{exprNode: exprNode{at}}}}
}

// emptyCast returns the cast without a value whose end for V is that of x.
func emptyCast(x Expr) *Call {
	switch x := x.(type) {
	case *Call:
		if n := len(x.Args); n > 0 {
			if c := emptyCast(x.Args[n-1].X); c != nil {
				return c
			}
		} else if Casts(x.Fn) {
			return x
		}
		return emptyCast(x.Fn)
	case *Paren:
		return emptyCast(x.X)
	case *Unary:
		return emptyCast(x.X)
	case *Selector:
		return emptyCast(x.X)
	case *Binary:
		if c := emptyCast(x.X); c != nil {
			return c
		}
		return emptyCast(x.Y)
	}
	return nil
}

// afterCast returns what V takes for other statements in x, a statement with a cast whose last
// value, that is not the only one, is at the given place: the cast ends at the comma, and then its
// `)` closes the call that it is in.
func afterCast(x Expr, at int32) []Expr {
	switch x := x.(type) {
	case *Call:
		if at < x.LParen {
			return afterCast(x.Fn, at)
		}
		cast := Casts(x.Fn)
		for i, a := range x.Args {
			if cast && i > 0 || a.P > at {
				var rest []Expr
				for _, a := range x.Args[i:] {
					rest = append(rest, a.X)
				}
				return rest
			}
		}
	case *Selector:
		return afterCast(x.X, at)
	case *Postfix:
		return afterCast(x.X, at)
	case *Unary:
		return afterCast(x.X, at)
	case *OrExpr:
		return afterCast(x.X, at)
	case *Binary:
		if int(at) < x.Y.Pos() {
			return afterCast(x.X, at)
		}
		return afterCast(x.Y, at)
	}
	return nil
}

// isUnused reports whether V refuses x as a statement, as it does nothing.
func isUnused(x Expr) bool {
	switch x := x.(type) {
	case *Paren:
		return isUnused(x.X)
	case *Call:
		return Casts(x.Fn)
	case *Selector: // of C, V does not know what it is
		c, ok := x.X.(*Ident)
		return !ok || c.Name != "C"
	case *Ident, *Index, *Lit, *StringLit, *StructLit, *ArrayLit, *MapLit, *EnumVal:
		return true
	case *Unary:
		return x.Op != Arrow
	case *Binary:
		return x.Op != Shl && x.Op != Shr && x.Op != UShr && x.Op != Arrow
	}
	return false
}

// severalSince notes that V takes a cast with several values that is after the token i: for it the
// second one is another element, or the message of an `assert`.
func (p *parser) severalSince(i int) {
	if p.several > i {
		p.forgive()
	}
}

// isArg reports whether the brace at the cursor opens a map that is an argument, not the
// body of `if f(a {`.
func (p *parser) isArg() bool {
	n := p.closing(0)
	return p.looksMapLit() || n > 0 && (p.peek(n+1).Kind == RParen || p.peek(n+1).Kind == Comma)
}

// closed reports whether the parenthesis that is the token i has one that closes it.
func (p *parser) closed(i int) bool {
	n := p.closing(i - p.i)
	return n > 0 && p.peek(n).Kind == RParen
}

// allClosed reports whether something closes each of the parentheses that the token i can be in.
func (p *parser) allClosed(i int) bool {
	for i--; i >= p.decl; i-- {
		switch at := p.pairs()[i]; p.toks[i].Kind {
		case LParen:
			if at == 0 {
				return p.closed(i)
			}
		case LBrace, LBrack:
			if at == 0 || int(at) > p.i {
				return true
			}
		}
	}
	return true
}

func (p *parser) index(x Expr) Expr {
	lifetimes := false
	ix := &Index{X: x, Gated: p.next().Kind == HashLBrack}
	p.within(func() {
		p.inIndex = true
		for p.k() != RBrack && p.k() != EOF && !p.startsDecl() {
			before := p.i
			if p.k() == DotDot {
				start := p.next().Pos
				r := &Range{}
				if p.k() != RBrack && p.k() != Comma {
					r.Hi = p.expr(precOr)
				}
				r.Span = p.span(start)
				ix.Args = append(ix.Args, r)
			} else if p.k() == Lifetime {
				p.next()
				lifetimes = true
			} else if k := p.k(); k == KwFn || (k == KwShared || k == KwAtomic) && p.peek(1).Kind == KwFn ||
				(k == Amp || k == AndAnd || k == Not) && p.namesTypeAt(1) || k == Question && p.startsTypeAt(1) { // for V it is only a type
				ix.Args = append(ix.Args, p.typ())
			} else {
				ix.Args = append(ix.Args, p.expr(precLowest))
				if t, ok := x.(*Ident); ok && p.k() == Comma && len(ix.Args) == 1 && isTypeName(t.Name) {
					if a, ok := ix.Args[0].(*Ident); ok && !isTypeName(a.Name) && !isBasic(a.Name) {
						p.unexpected("`]`")
					}
				}
			}
			if n := p.peek(1).Kind; p.k() == Name && !p.nl() && (n == RBrack || n == Comma) && typeLike(x) {
				p.skip() // V goes on after the first of two names
			}
			if !p.got(Comma) || p.i == before {
				break
			}
			for typeLike(x) && p.k() == Comma {
				p.skip()
			}
		}
	})
	if len(ix.Args) == 0 && !lifetimes {
		p.unexpected("an index")
	}
	p.mark(RBrack)
	ix.Span = p.span(int32(x.Pos()))
	return ix
}

func (p *parser) selector(x Expr) Expr {
	start := int32(x.Pos())
	p.next() // .
	if p.k() == Dollar && !p.nl() {
		p.next()
		s := &ComptimeSelector{X: x}
		if p.k() == LParen {
			p.next()
			p.within(func() { s.Name = p.expr(precLowest) })
			p.mark(RParen)
		} else {
			s.Name = p.name("a compile-time name")
		}
		s.Span = p.span(start)
		return s
	}
	if p.k() == Name && !p.nl() || p.nl() && (p.k() == Name || p.k().IsKeyword()) && p.nameBelow(start == p.left) {
		sel := p.ident()
		return &Selector{exprNode{p.span(start)}, x, sel}
	}
	p.unexpected("a name after `.`")
	id := &Ident{exprNode{p.missing(p.prevEnd())}, ""}
	return &Selector{exprNode{p.span(start)}, x, id}
}

// nameBelow reports whether the word that begins the line after a dot is the name after the
// dot. It is for V whenever it can be, so only what cannot is left for another statement. An
// operand that is on the left of its statement can be assigned.
func (p *parser) nameBelow(left bool) bool {
	n := p.peek(1)
	if p.k() == KwElse || p.startsDecl() {
		return false
	}
	if p.k() != Name && !n.NL {
		switch n.Kind { // `return a`, `if a`, `mut a`, `unsafe {`
		case Name, Number, String, Rune, Dollar, Dot:
			return false
		case LBrace:
			return p.hdr != noHeader
		}
		if n.Kind.IsKeyword() && n.Kind.precedence() == precLowest && n.Kind != KwAs && n.Kind != KwOr {
			return false
		}
	}
	for j := 1; ; j++ {
		switch t := p.peek(j); {
		case t.NL || t.Kind == Semi || t.Kind == EOF:
			return true
		case t.Kind.IsAssign():
			return left && t.Kind != Define
		case t.Kind == LParen || t.Kind == LBrack || t.Kind == LBrace || t.Kind == HashLBrack:
			if j = p.closing(j); j < 0 {
				return true
			}
		}
	}
}

func (p *parser) unary() Expr {
	p.depth++
	x := p.anyUnary()
	p.depth--
	return x
}

func (p *parser) anyUnary() Expr {
	start := p.pos()
	if p.depth > maxDepth {
		x := p.bad("a simpler expression")
		p.next()
		return x
	}
	switch k := p.k(); k {
	case Name:
		return p.nameExpr()
	case Number, Rune, KwTrue, KwFalse, KwNone, KwNil:
		t := p.next()
		return &Lit{exprNode{Span{t.Pos, t.End}}, k, p.text(t)}
	case String:
		return p.stringLit()
	case Minus, Not, Tilde, Star, Amp, AndAnd, Arrow, Plus, Power:
		p.next()
		if k == Not && (p.nl() || p.k() == EOF) { // V ends the line after it
			return &Unary{exprNode{p.span(start)}, k, p.missingExpr()}
		}
		if p.nl() && (p.k() == RBrace || p.k() == EOF || p.startsDecl()) {
			return &Unary{exprNode{p.span(start)}, k, p.bad("an expression")}
		}
		if p.k() == Lifetime {
			return p.typeExpr(p.typ())
		}
		if n := p.k(); k == Amp && (n == RParen || n == RBrack || n == Comma || n == Semi) && !p.isEmpty() {
			return &Unary{exprNode{p.span(start)}, k, p.bad("an expression")}
		}
		if k == Amp || k == AndAnd {
			if c := p.pointerCast(); c != nil {
				return c
			}
		}
		if k == Amp && p.k() == Amp { // V forgets the second one of `& &x`
			if p.skip(); p.namesType() && (p.peek(1).Kind != Dot || p.peek(3).Kind == LParen) {
				p.i--
			}
		}
		if k == Minus && p.k() == Number { // -1.str() is (-1).str()
			x := p.unary()
			return &Unary{exprNode{p.span(start)}, k, x}
		}
		arrow := p.inArrow
		p.inArrow = k == Arrow
		x := p.operand()
		p.inArrow = arrow
		s := p.span(start)
		if k == AndAnd {
			return &Unary{exprNode{s}, Amp, &Unary{exprNode{Span{start + 1, s.E}}, Amp, x}}
		}
		return &Unary{exprNode{s}, k, x}
	case LParen:
		p.next()
		q := &Paren{}
		p.within(func() {
			p.skipSemis()
			q.X = p.unclosed()
			p.skipSemis()
		})
		p.mark(RParen)
		q.Span = p.span(start)
		return q
	case LBrack, HashLBrack:
		return p.arrayExpr()
	case LBrace:
		if p.hdr == branchHeader {
			return p.bad("a value")
		}
		return p.mapLit()
	case Dot:
		p.next()
		if p.k() == Name && !p.nl() ||
			p.nl() && (p.k() == Name || p.k().IsKeyword()) && p.peek(1).Kind != LParen && p.peek(1).Kind != Dot && p.nameBelow(false) {
			id := p.ident()
			return &EnumVal{exprNode{p.span(start)}, id}
		}
		if p.k() == LBrace && !p.nl() && p.hdr == branchHeader { // V takes the brace for its name, and does not ask for another
			return &EnumVal{exprNode{p.span(start)}, &Ident{exprNode{p.missing(p.prevEnd())}, ""}}
		}
		n := p.peek(1) // for V too, `.== x` is an error: two values in a row
		isLeft := (p.k() == Eq || p.k() == Ne || p.k() == Pipe) && n.Kind == Name && !n.NL && !p.inCall && !p.inList
		if k := p.k(); !p.nl() && !isLeft && (k == String || k == Number || k == Rune || k == LBrack || k != RParen && k != RBrack && p.isEmpty()) {
			t := p.tok() // V takes any of them for its name
			p.skip()
			return &EnumVal{exprNode{p.span(start)}, &Ident{exprNode{Span{t.Pos, t.End}}, p.text(t)}}
		}
		p.unexpected("an enum value")
		id := &Ident{exprNode{p.missing(p.prevEnd())}, ""}
		return &EnumVal{exprNode{p.span(start)}, id}
	case Question, Ellipsis:
		if k == Ellipsis {
			p.next()
			x := p.expr(precLowest)
			return &Unary{exprNode{p.span(start)}, k, x}
		}
		if n := p.peek(1); n.Kind == RBrack && !n.NL && !p.inList {
			p.next()
			p.skip()
			return &BadExpr{exprNode: exprNode{p.span(start)}}
		} else if n.NL || !p.startsTypeAt(1) {
			p.unexpected("an expression")
		}
		return p.typeExpr(p.typ())
	case Pipe, OrOr:
		return p.lambda()
	case Dollar:
		return p.comptimeExpr()
	case KwIf:
		return p.ifExpr(false, p.block)
	case KwMatch:
		if n := p.peek(1); n.Pos == p.tok().End && (n.Kind == LBrack || n.Kind == LParen && p.peek(p.closing(1)+1).Kind != LBrace) {
			return p.ident()
		}
		return p.matchExpr(false, p.block)
	case KwSelect:
		if n := p.peek(1); n.Kind == LParen || n.Kind == LBrack || n.Kind != LBrace && !p.borrows() {
			return p.ident()
		}
		return p.selectExpr()
	case KwFn:
		return p.fnLit()
	case KwUnsafe:
		p.next()
		p.unsafes++
		b := p.block()
		p.unsafes--
		if p.unsafes > 0 && !endsInNil(b) {
			p.errorAt(start, start+6, "this is already inside of an `unsafe` block")
		}
		return &Unsafe{exprNode{p.span(start)}, b}
	case KwLock, KwRLock:
		if n := p.peek(1); n.Kind == Dot || n.Kind.IsAssign() || n.Kind == RParen || n.Kind == Comma || n.Kind == LBrack ||
			n.Kind == LParen && n.Pos == p.tok().End { // a function called `lock`
			if n.Kind.IsAssign() {
				p.errorAt(n.Pos, n.End, "expected the names of what is locked")
			}
			return p.ident()
		}
		p.next()
		l := &Lock{}
		if p.k() != LBrace {
			p.withHeader(strictHeader, func() { l.Exprs = p.exprList() })
		}
		for p.k() == Semi && (p.peek(1).Kind == KwLock || p.peek(1).Kind == KwRLock) { // lock a; rlock b {
			if p.i += 2; p.k() != LBrace {
				p.withHeader(strictHeader, func() { l.Exprs = append(l.Exprs, p.exprList()...) })
			}
		}
		l.Body = p.block()
		l.Span = p.span(start)
		return l
	case KwGo, KwSpawn:
		p.next()
		x := p.expr(precLowest)
		return &Spawn{exprNode{p.span(start)}, x}
	case KwMut:
		if n := p.peek(1); n.Kind != Name && n.Kind != KwType {
			p.unexpected("an expression")
		}
		p.next()
		x := p.unary()
		return &MutExpr{exprNode{p.span(start)}, k, x}
	case KwShared, KwAtomic, KwStatic, KwVolatile:
		if n := p.peek(1); n.Kind == k && !n.NL {
			p.skip()
			return p.unary()
		} else if (n.Kind == Name || n.Kind == Amp || n.Kind == LBrack && n.Pos > p.tok().End) && !n.NL {
			return p.typeExpr(p.typ())
		}
		return p.ident()
	case KwSizeOf, KwTypeOf, KwIsRefType, KwOffsetOf, KwDump, KwLikely, KwUnlikely:
		if n := p.peek(1); n.Kind != LParen && n.Kind != LBrack && !(n.NL && (n.Kind == LBrace || n.Kind == Question)) &&
			(n.Kind == Dot || n.Kind.IsAssign() || !startsWith(n)) {
			return p.ident()
		}
		return p.builtinExpr()
	case KwStruct, KwUnion:
		if n := p.peek(1); n.Kind == LBrace || p.spare() {
			first := 1
			if n.Kind == LBrace {
				first = 2
			}
			if p.anonStructValue(first) {
				t := p.next()
				return p.structLit(&StructType{exprNode: exprNode{Span{t.Pos, t.End}}, Union: t.Kind == KwUnion})
			}
			return p.typeExpr(p.typ())
		}
	}
	if k := p.k(); k == KwModule || k == KwType {
		p.beforeString()
		return p.ident()
	}
	t := p.tok()
	if p.isEmpty() {
		if t.Kind == RParen && p.inCall && p.casts > 0 { // that of the cast
			p.casts--
		}
		p.skip()
		return &BadExpr{exprNode: exprNode{p.span(start)}}
	}
	if t.NL && t.Kind != EOF && start == p.left { // nothing is missing in the line before
		p.errorAt(t.Pos, t.End, "unexpected `"+p.describe(t)+"`")
		return p.missingExpr()
	}
	return p.bad("an expression")
}

// unclosed parses what is between parentheses that V does not ask to be closed.
func (p *parser) unclosed() Expr {
	casts := p.casts
	p.casts++
	x := p.expr(precLowest)
	p.casts = min(p.casts, casts)
	return x
}

// isEmpty reports whether V takes the mark at the cursor for a value that is empty, and says
// nothing. It does it with almost all, but that of a list has to be there to close it.
func (p *parser) isEmpty() bool {
	switch k := p.k(); k {
	case RParen:
		return !p.inCall || p.casts > 0 || p.leftOver(LParen, RParen)
	case RBrack:
		return !p.inList || p.leftOver(LBrack, RBrack)
	case EOF: // in a binary operation at the end of the file
		p.beyond = p.beyond || p.partial
		return !p.inCall && !p.inList && p.i > 0 && p.toks[p.i-1].Kind.precedence() > precLowest
	case Unknown, Comma, LBrace, RBrace, Dec:
		return false
	default:
		return !k.IsKeyword()
	}
}

// leftOver reports whether the line closes more brackets than it opens.
func (p *parser) leftOver(open, end Kind) bool {
	n, i := 0, p.i
	for i > 0 && !p.toks[i].NL {
		i--
	}
	for ; i < len(p.toks) && (i <= p.i || !p.toks[i].NL); i++ {
		switch p.toks[i].Kind {
		case open:
			n--
		case end:
			n++
		}
	}
	p.beyond = p.beyond || p.partial && i == len(p.toks)
	return n > 0
}

func endsInNil(b *Block) bool {
	if len(b.Stmts) == 0 {
		return false
	}
	s, ok := b.Stmts[len(b.Stmts)-1].(*ExprStmt)
	if !ok {
		return false
	}
	x, ok := s.X.(*Lit)
	return ok && x.Kind == KwNil
}

// pointerCast parses the rest of &T(x), a cast to a pointer that an index or a
// field may follow. It returns nil, and reads nothing, if that is not what it is.
func (p *parser) pointerCast() Expr {
	n := 0
	for n < 8 && (p.peek(n).Kind == Amp || p.peek(n).Kind == AndAnd) {
		n++
	}
	name := p.peek(n)
	ofC := false
	if q := p.peek(n + 2); name.Kind == Name && p.peek(n+1).Kind == Dot && q.Kind == Name {
		ofC = p.text(name) == "C"
		name = q
	}
	if s := p.text(name); name.Kind != Name || !isBasic(s) && !isTypeName(s) && !ofC || p.noCasts[p.i] {
		return nil
	}
	i, errs := p.i, len(p.errs)
	p.i, p.gapAt = i-1, 0
	t := p.typ()
	if p.k() != LParen || !p.attached() || len(p.errs) != errs {
		p.beyond = p.beyond || p.partial && p.k() == EOF
		long := p.i-i > 8 || len(p.errs) != errs
		p.i, p.errs, p.gapAt = i, p.errs[:errs], 0
		if long {
			if p.noCasts == nil {
				p.noCasts = map[int]bool{}
			}
			p.noCasts[i] = true
		}
		return nil
	}
	return p.call(t)
}

// anonStructValue tells the literals `struct { a: 1 }` and `struct {}` from the type
// `struct { a int }`, by what is in the braces, which begins with the token first.
func (p *parser) anonStructValue(first int) bool {
	a, b := p.peek(first), p.peek(first+1)
	switch a.Kind {
	case RBrace:
		return b.Kind != LBrace // struct {}{}
	case Name:
		return b.Kind == Colon || b.Kind == Comma || b.Kind == LParen || b.Kind == RBrace && !isTypeName(p.text(a)) || b.Kind == LBrace
	case Number, String, Rune, KwTrue, KwFalse, Minus, Ellipsis, LBrack:
		return true
	}
	return a.Kind.IsKeyword() && b.Kind == Colon && a.Kind != KwMut && a.Kind != KwPub && a.Kind != KwGlobal
}

// operand parses what a prefix operator applies to: `-a.b()` is `-(a.b())`.
func (p *parser) operand() Expr {
	return p.exprFrom(p.unary(), precPower+1, false)
}

// beforeString looks at the name at the cursor if a string comes next.
func (p *parser) beforeString() {
	t, n := p.tok(), p.peek(1)
	if n.Kind != String || n.NL {
		return
	}
	if c := p.src[n.Pos]; c != '\'' && c != '"' && c != 'r' { // c'a' and js'a' begin with another name
		return
	}
	if s := p.text(t); s != "c" && s != "r" && s != "js" {
		p.errorAt(t.Pos, t.End, "only `c`, `r` and `js` go before a string")
	}
}

func (p *parser) nameExpr() Expr {
	t, n := p.tok(), p.peek(1)
	attached := n.Pos == t.End
	if n.Kind == String {
		p.beforeString()
	}
	switch p.text(t) {
	case "map":
		if n.Kind == LBrack && attached {
			x := p.typ()
			if m, ok := x.(*MapType); ok && p.k() == LBrace && !p.nl() {
				if a, ok := m.Val.(*ArrayType); ok && name(a.Len) != nil {
					if _, missing := a.Elem.(*BadExpr); missing { // map[string][Foo]{}
						p.errorAt(int32(a.Len.Pos()), int32(a.Len.End()), "a map has only one type of key: `map[Key]Value{}`")
					}
				}
			}
			return p.typeExpr(x)
		}
	case "chan":
		if n.Kind == Not && !n.NL && !attached && p.startsTypeAt(2) && p.peek(2).Pos == n.End {
			p.errorAt(n.Pos, n.End, "a channel cannot carry results")
			return p.typeExpr(p.typ())
		}
		if (n.Kind == Name || n.Kind == LBrack || n.Kind == Amp || n.Kind == AndAnd || n.Kind == Question || n.Kind == KwFn || n.Kind == KwMut) && !n.NL && !attached {
			return p.typeExpr(p.typ())
		}
	case "thread":
		if n.Kind == Name && !n.NL {
			return p.typeExpr(p.typ())
		}
	case "sql":
		if (n.Kind == Name || n.Kind == LParen && !attached) && !n.NL && p.sqlFollows() {
			return p.sql()
		}
	}
	return p.ident()
}

func (p *parser) sqlFollows() bool {
	for j := 1; j < 40; j++ {
		t := p.peek(j)
		if t.Kind == LBrace {
			return true
		}
		if t.NL || t.Kind == EOF || t.Kind.IsAssign() {
			return false
		}
	}
	return false
}

// typeExpr parses what may follow a type written in expression position: a
// literal body, a cast, or nothing for a generic argument.
func (p *parser) typeExpr(t Expr) Expr {
	if a, ok := t.(*ArrayType); ok && a.Packed {
		at := a.Elem.End()
		return &StructLit{exprNode: exprNode{a.Span}, Type: a, LBrace: int32(at + strings.IndexByte(p.src[at:], '{'))}
	}
	if a, ok := t.(*ArrayType); ok && (p.k() == LBrack && p.attached() || isCounted(a) && (p.nl() || p.startsExpr())) { // [3]int[1, 2, 3]
		start := p.pos()
		if p.nl() {
			start = p.prevEnd()
			p.forgive()
		} else if !p.got(LBrack) {
			p.forgive()
		}
		v := p.elements(start)
		s := p.span(int32(t.Pos()))
		return &StructLit{exprNode: exprNode{s}, Type: t, LBrace: int32(v.Pos()), Fields: []*Arg{{Span: Span{int32(v.Pos()), int32(v.End())}, X: v}}}
	}
	if p.k() != LBrace || p.nl() || p.hdr >= strictHeader && !p.attached() {
		return t
	}
	if _, isFn := t.(*FnType); isFn {
		return t
	}
	switch m := t.(type) {
	case *MapType:
		if n := p.peek(1).Kind; n != RBrace {
			lit := p.mapLit().(*MapLit)
			all := &StructLit{exprNode: exprNode{p.span(int32(m.Pos()))}, Type: m, LBrace: lit.P}
			if len(lit.Keys) > 0 || lit.Spread != nil {
				all.Fields = []*Arg{{Span: lit.Span, X: lit}}
			}
			return all
		}
	case *PrefixType:
		if m.X == nil {
			return t
		}
	}
	return p.structLit(t)
}

// isCounted reports whether the type is [..]T, which only goes before the elements. V does
// not ask for the bracket that opens them.
func isCounted(t *ArrayType) bool { _, ok := t.Len.(*Range); return ok }

func (p *parser) arrayExpr() Expr {
	start := p.pos()
	// `[]T` and `[n]T` are types; a list never has an operand attached to it.
	if end := p.matchingBracket(); end > 0 {
		n := p.peek(end + 1)
		empty := end == 1
		if empty && n.Kind == LBrack && !n.NL && p.peek(end+2).Kind == RBrack { // a type for V, although there is a blank
			return p.typeExpr(p.typ())
		}
		if n.Pos == p.peek(end).End && !n.NL && p.oneAtMost(end) {
			switch n.Kind {
			case AndAnd: // `a == []&& b` compares, `[]&&T` is a type
				if p.peek(end+2).Pos == n.End {
					return p.typeExpr(p.typ())
				}
			case Name, LBrack, Amp, Question, KwFn, KwShared, KwAtomic, KwStruct, KwUnion, Lifetime, KwMut:
				if empty || n.Kind != LBrack || p.typeAfterBrackets(end+1) {
					return p.typeExpr(p.typ())
				}
			case Not:
				if m := p.peek(end + 2); m.Kind == Name && m.Pos == n.End {
					p.errorAt(n.Pos, n.End, "an array cannot hold results")
					return p.typeExpr(p.typ())
				}
			case LParen, KwTypeOf:
				if empty {
					return p.typeExpr(p.typ())
				}
			}
		}
	}
	p.next()
	return p.elements(start)
}

// elements parses a list after the bracket that opens it.
func (p *parser) elements(start int32) Expr {
	a, open := &ArrayLit{}, p.i
	p.within(func() {
		p.inList = true
		for p.skipSemis(); p.k() != RBrack && p.k() != EOF && p.k() != RBrace && !p.startsDecl(); p.skipSemis() {
			before := p.i
			a.Elems = append(a.Elems, p.expr(precLowest))
			p.got(Comma)
			if p.i == before {
				break
			}
		}
	})
	p.want(RBrack)
	p.severalSince(open)
	if p.k() == Not && p.attached() {
		p.next()
		a.Fixed = true
	}
	a.Span = p.span(start)
	return a
}

// oneAtMost reports whether the brackets at the cursor, which close end tokens
// ahead, hold no list: those of `[2]T` and `[]T`.
func (p *parser) oneAtMost(end int) bool {
	for i := 1; i < end; i++ {
		switch p.peek(i).Kind {
		case Comma:
			return false
		case LBrack, LParen, LBrace, HashLBrack, AttrOpen:
			if c := p.closing(i); c > i {
				i = c
			}
		}
	}
	return true
}

// matchingBracket returns how many tokens ahead the bracket at the cursor closes.
func (p *parser) matchingBracket() int { return p.closing(0) }

// pairs returns the closing token of each opening one, or 0 if it has none.
func (p *parser) pairs() []int32 {
	if p.closes == nil {
		p.closes = make([]int32, len(p.toks))
		var open []int32
		for i, t := range p.toks {
			if t.NL && p.border(i-p.i) {
				open = open[:0]
			}
			switch t.Kind {
			case LBrack, LParen, LBrace, HashLBrack, AttrOpen:
				open = append(open, int32(i))
			case RBrack, RParen, RBrace:
				n := len(open) - 1
				if t.Kind == RBrace { // what is still open inside of the braces is not closed
					for n >= 0 && p.toks[open[n]].Kind != LBrace {
						n--
					}
				} else if n > 0 && p.toks[i-1].Kind == LBrace { // `({ )`
					n--
				}
				if n >= 0 && (t.Kind == RBrace || p.toks[open[n]].Kind != LBrace) {
					p.closes[open[n]] = int32(i)
					open = open[:n]
				}
			}
		}
	}
	return p.closes
}

// closing returns how many tokens ahead the bracket that is from tokens ahead
// closes, -1 if it does not before the next declaration.
func (p *parser) closing(from int) int {
	i := p.i + from
	if i < len(p.toks) {
		if at := p.pairs()[i]; at > 0 {
			return int(at) - p.i
		}
	}
	if p.partial { // it may be closed later, unless a declaration begins before
		for i++; i < len(p.toks) && !p.border(i-p.i); i++ {
		}
		p.beyond = p.beyond || i >= len(p.toks)
	}
	return -1
}

// typeAfterBrackets tells the type `[2][3]int` from the index `[a, b][0]`.
func (p *parser) typeAfterBrackets(j int) bool {
	for p.peek(j).Kind == LBrack {
		if p.peek(j+1).Kind == DotDot && isBasic(p.text(p.peek(j+2))) { // [..int is a type without its bracket
			return true
		}
		end := p.closing(j)
		if end < 0 || p.peek(end+1).Pos != p.peek(end).End {
			return false
		}
		j = end + 1
	}
	switch p.peek(j).Kind {
	case Name, Amp, Question, KwFn, KwShared, KwAtomic, KwStruct, KwUnion:
		return true
	}
	return false
}

func (p *parser) mapLit() Expr {
	start, errs, open := p.pos(), len(p.errs), p.i
	p.next()
	m := &MapLit{}
	p.within(func() {
		p.list(RBrace, func() {
			if p.k() == Comma {
				p.skip()
				return
			}
			if p.k() == Ellipsis {
				p.next()
				m.Spread = p.expr(precLowest)
				p.got(Comma)
				return
			}
			key := p.expr(precLowest)
			var val Expr
			_, isCond := key.(*Binary)
			_, isIf := key.(*If)
			if (isCond || isIf) && (p.nl() || p.k() == RBrace || (p.k() == Comma || isIf && p.k() == KwIf) && p.mentions("sql")) {
				val = &BadExpr{exprNode: exprNode{Span{p.prevEnd(), p.prevEnd()}}} // the conditions of a dynamic `where` have none
				m.Orm = true
			} else if colon := p.got(Colon); colon || !p.nl() && p.k() != RBrace && p.k() != Comma && p.k() != EOF || !p.nl() && p.want(Colon) {
				if !colon {
					p.forgive()
				}
				p.inMap = true
				val = p.expr(precLowest)
				p.inMap = false
			} else {
				val = p.missingExpr()
			}
			m.Keys = append(m.Keys, key)
			m.Vals = append(m.Vals, val)
			p.comma()
		})
	})
	p.severalSince(open)
	if m.Orm && len(p.errs) > errs && p.mentions("dynamic") && p.mentions("sql") { // V only keeps the words in it
		p.errs = p.errs[:errs]
		p.loose = append(p.loose, Error{Pos: start, End: p.prevEnd()})
	}
	m.Span = p.span(start)
	return m
}

func (p *parser) lambda() Expr {
	start := p.pos()
	l := &Lambda{}
	ends := false // V ends the line after the last parameter
	if p.next().Kind == Pipe {
		for p.k() != Pipe && p.k() != EOF && !p.nl() {
			if k := p.k(); k == Number || k == String || k == Rune { // for V it is a name
				p.forgive()
				t := p.next()
				at := Span{t.Pos, t.End}
				l.Params = append(l.Params, &Binding{Span: at, Name: &Ident{exprNode{at}, "_"}})
			} else {
				l.Params = append(l.Params, p.binding())
			}
			if !p.got(Comma) {
				break
			}
		}
		ends = p.k() != Pipe && p.nl()
		p.mark(Pipe)
	}
	defers := p.defers
	p.defers = 0
	if ends {
		l.Body = p.missingExpr()
	} else if p.k() == LBrace && !p.looksMapLit() {
		from := p.pos()
		b := p.block()
		l.Body = &Unsafe{exprNode{p.span(from)}, b}
	} else {
		l.Body = p.expr(precLowest)
	}
	p.defers = defers
	l.Span = p.span(start)
	return l
}

func (p *parser) fnLit() Expr {
	start := p.pos()
	p.next()
	f := &FnLit{}
	// `fn [a, mut b] (x int)` captures; `fn [T] (x T)` is generic, and `fn [a] [T] (x T)` both.
	if p.k() == LBrack {
		p.next()
		p.within(func() {
			for p.k() != RBrack && p.k() != EOF && p.k() != LBrace {
				before := p.i
				p.got(Amp)
				b := p.binding()
				if p.k() == Define || p.k() == Assign {
					p.next()
					p.expr(precLowest)
				}
				if isTypeName(b.Name.Name) {
					f.TypeParams = append(f.TypeParams, b.Name)
				} else {
					f.Captures = append(f.Captures, b)
				}
				p.got(Comma)
				if p.i == before {
					break
				}
			}
		})
		p.mark(RBrack)
		types, _ := p.typeParams()
		f.TypeParams = append(f.TypeParams, types...)
	}
	if p.k() != LParen && !p.closesParams() {
		p.unexpected("`(`")
		f.Span = p.span(start)
		return f
	}
	f.Params = p.params(false, false, false)
	f.Ret = p.result()
	p.inlineSum(f.Ret)
	if f.Ret == nil && !p.nl() {
		switch p.k() {
		case Name, LBrace, Semi, EOF:
		case String, Number, Rune:
			p.unexpected("the type that the function returns, or its body")
		default: // elsewhere it may be a type
			if p.inCall {
				p.unexpected("the type that the function returns, or its body")
			}
		}
	}
	if p.k() == LBrace {
		p.checkParams(f.Params, "")
		defers := p.defers
		p.defers = 0
		f.Body = p.block()
		p.defers = defers
		f.Span = p.span(start)
		return f
	}
	return &FnType{exprNode{p.span(start)}, f.Params, f.Ret}
}

func (p *parser) builtinExpr() *Builtin {
	start := p.pos()
	p.got(Dollar) // which changes nothing
	b := &Builtin{Kind: p.next().Kind}
	if p.k() == LBrack && (b.Kind == KwSizeOf || b.Kind == KwTypeOf || b.Kind == KwIsRefType) {
		p.next()
		b.Args = append(b.Args, p.typ())
		p.mark(RBrack)
		if p.k() == LParen && p.attached() {
			p.next()
			p.mark(RParen)
		}
	} else if k := p.k(); p.nl() && k != LParen && k != LBrace && k != Question && k != RBrace && k != EOF { // V goes on in the next line
		p.forgive()
	} else if p.startsExpr() || p.nl() && (k == LBrace || k == Question) || p.want(LParen) {
		open := p.i
		opened := p.got(LParen)
		if !opened {
			p.forgive()
		}
		p.within(func() {
			switch {
			case b.Kind == KwOffsetOf:
				b.Args = append(b.Args, p.typ())
				p.got(Comma)
				b.Args = append(b.Args, p.name("the name of a field"))
			case (b.Kind == KwSizeOf || b.Kind == KwIsRefType) && (p.measuresType() || (p.k() == Name || p.k() == LParen) && !p.closed(open)):
				b.Args = append(b.Args, p.typ())
			case p.k() != RParen && p.k() != EOF && p.k() != RBrace:
				b.Args = append(b.Args, p.unclosed())
			}
			p.skipSemis()
		})
		if opened || !p.lineEnds() { // the one of the next line is of something else
			p.mark(RParen)
		}
	}
	b.Span = p.span(start)
	return b
}

// measuresType reports whether a type comes next, and not a value, in what `sizeof` takes.
func (p *parser) measuresType() bool {
	i := 0
	for k := p.k(); k == LParen || k == Amp; k = p.peek(i).Kind {
		i++
	}
	k, n := p.peek(i).Kind, p.peek(i+1).Kind
	return k == LBrack || k == KwTypeOf || p.namesTypeAt(i) || k == Name && (n == AndAnd || n == OrOr)
}

// namesType reports whether the name of a type comes next, perhaps after that of its module.
func (p *parser) namesType() bool { return p.namesTypeAt(0) }

func (p *parser) namesTypeAt(i int) bool {
	t, n := p.peek(i), p.peek(i+2)
	s := p.text(t)
	return t.Kind == Name && (isBasic(s) || isTypeName(s) || p.peek(i+1).Kind == Dot && n.Kind == Name && isTypeName(p.text(n)))
}

func (p *parser) comptimeExpr() Expr {
	start := p.pos()
	switch p.peek(1).Kind {
	case KwIf:
		return p.ifExpr(true, p.block)
	case KwMatch:
		return p.matchExpr(true, p.block)
	case KwSizeOf, KwTypeOf, KwIsRefType, KwOffsetOf, KwDump: // the same as without the `$`
		return p.builtinExpr()
	}
	p.next()
	c := &ComptimeCall{}
	if p.k() != Name && !p.k().IsKeyword() { // V goes on in the next line, and says nothing
		c.Name = &Ident{exprNode{p.missing(p.prevEnd())}, ""}
		p.skipLine()
		c.Span = p.span(start)
		return c
	}
	c.Name = p.ident()
	switch id := c.Name; {
	case id.Name == "res" && p.defers == 0:
		p.errorAt(start, id.E, "`$res` is what the function returns, for a `defer` block")
	case id.Name == "vml":
		p.errorAt(start, id.E, "V has no `$vml` any more: `ui2 gen` writes code of V from it")
	}
	if k := p.k(); (k == Name || k == KwIf) && !p.nl() && !strings.HasPrefix(c.Name.Name, "compile_") || c.Name.Name == "else" { // V leaves out the line
		p.skipLine()
		p.forgive()
		c.Span = p.span(start)
		return c
	}
	if p.k() == LBrace && c.Name.Name == "comptime" {
		b := p.block()
		return &Unsafe{exprNode{p.span(start)}, b}
	}
	if k := p.k(); (k == LParen || k == LBrack || k == Dot) && !p.nl() && c.Runs() {
		c.Span = p.span(start)
		return c
	}
	says := strings.HasPrefix(c.Name.Name, "compile_") // and it does not need the parentheses
	if open := p.i; p.k() == LParen && p.attached() || says && !p.nl() && p.startsExpr() {
		p.got(LParen)
		p.within(func() {
			if (p.k() == LParen || p.k() == Comma) && c.Name.Name == "d" {
				p.skip()
			}
			if p.k() == String && c.Name.Name == "embed_file" {
				c.Args = append(c.Args, p.stringLit())
				p.compression(c)
				return
			}
			for p.k() != RParen && p.k() != EOF && p.k() != RBrace {
				before := p.i
				if generic := c.Name.Name == "zero" || c.Name.Name == "new"; !generic {
					c.Args = append(c.Args, p.arg().X)
				} else {
					if p.k() == LBrack {
						c.Args = append(c.Args, p.typeExpr(p.typ()))
					} else {
						c.Args = append(c.Args, p.expr(precLowest))
					}
					return // V takes only one
				}
				if !p.got(Comma) || p.i == before {
					break
				}
			}
			if p.k() != RParen && p.closed(open) { // V looks for the end
				p.forgive()
				for end := p.i + p.closing(open-p.i); p.i < end; {
					p.pass()
				}
			} else if p.k() != RParen && !p.nl() && (c.Name.Name == "d" || c.Name.Name == "env") {
				p.toParen()
			}
		})
		p.mark(RParen)
	}
	c.Span = p.span(start)
	return c
}

// Runs reports whether the name is that of a function to call, or of the module that has it.
func (x *ComptimeCall) Runs() bool {
	switch x.Name.Name {
	case "", "comptime", "d", "res", "env", "embed_file", "embed_dir", "embed_files", "vml", "zero", "new", "tmpl", "html", "veb", "vweb",
		"compile_error", "compile_warn", "compile_notice", "dbg", "pkgconfig", "else", "__offsetof":
		return false
	}
	return keyword(x.Name.Name) == 0
}

// toParen goes to the next `)`, whatever there is before it.
func (p *parser) toParen() {
	p.forgive()
	for p.k() != RParen && p.k() != EOF && !p.startsDecl() {
		p.pass()
	}
}

// compression parses what may follow the path of an embedded file, `, .zlib`. V looks for
// nothing else, and leaves out what it is not.
func (p *parser) compression(c *ComptimeCall) {
	if p.k() == RParen || p.nl() {
		return
	}
	i := 0
	for p.peek(i).Kind == Comma || p.peek(i).Kind == Dot {
		i++
	}
	if t := p.peek(i); i > 0 && (t.Kind == Name && !t.NL || t.Kind == RParen && p.peek(i-1).Kind == Dot) {
		p.i += i - 1
		start := p.next().Pos
		var id *Ident
		if t.Kind == Name {
			id = p.ident()
		} else { // it is not written yet
			id = &Ident{exprNode{p.missing(p.prevEnd())}, ""}
		}
		c.Args = append(c.Args, &EnumVal{exprNode{p.span(start)}, id})
	}
	if p.k() != RParen {
		p.toParen()
	}
}

func (p *parser) ifExpr(comptime bool, body func() *Block) *If {
	start := p.pos()
	x := &If{Comptime: comptime}
	if comptime {
		p.next()
	}
	for {
		from := p.pos()
		p.next() // if
		b := &IfBranch{}
		hdr := ifHeader
		if comptime {
			hdr = strictHeader
		}
		defers := p.defers
		if comptime { // `foo ?` is a flag
			p.defers = 0
		}
		p.withHeader(hdr, func() { b.Cond = p.condition(comptime) })
		p.defers = defers
		p.flagged = comptime
		b.Body = body()
		b.Span = p.span(from)
		x.Branches = append(x.Branches, b)

		e := 0
		if comptime {
			if p.k() != Dollar {
				break
			}
			e = 1
		}
		if p.peek(e).Kind != KwElse {
			break
		}
		p.i += e
		from = p.pos()
		p.next() // else
		if comptime && p.k() == Dollar && p.peek(1).Kind == KwIf {
			p.next()
			continue
		}
		if p.k() == KwIf && !(comptime && p.spare()) {
			continue
		}
		b = &IfBranch{Body: body()}
		b.Span = p.span(from)
		x.Branches = append(x.Branches, b)
		break
	}
	x.Span = p.span(start)
	return x
}

func (p *parser) condition(comptime bool) Expr {
	start := p.pos()
	i := 0
	for p.peek(i).Kind == LParen {
		i++
	}
	switch t := p.peek(i); {
	case comptime:
	case t.Kind == KwMatch && i == 0 && p.peek(1).Kind != Dot:
		p.errorAt(t.Pos, t.End, "the condition of an `if` cannot begin with `match`")
	case t.Kind == KwIf && !p.translated:
		p.errorAt(t.Pos, t.End, "the condition of an `if` cannot begin with another `if`")
	}
	if comptime {
		return p.flags()
	}
	if p.k() == LBrace && !p.looksMapLit() {
		return p.bad("a condition")
	}
	if p.bindingsBefore(Define) {
		g := &Guard{Vars: p.bindingList()}
		p.next()
		g.X = p.expr(precLowest)
		g.Span = p.span(start)
		x := g.X
		for {
			q, ok := x.(*Paren)
			if !ok {
				break
			}
			x = q.X
		}
		if _, isField := x.(*Selector); x != g.X && !isField {
			if u, ok := x.(*Unary); !ok || u.Op != Star {
				p.errorAt(int32(g.X.Pos()), int32(g.X.End()), "what an `if` looks at goes without parentheses here")
			}
		}
		return g
	}
	x := p.expr(precLowest)
	if p.k() != Comma && p.k() != Define {
		return x
	}
	all := &ArrayLit{Elems: []Expr{x}} // V takes any list, and what gives it a value
	for p.k() == Comma || p.k() == Define {
		p.skip()
		all.Elems = append(all.Elems, p.expr(precLowest))
	}
	all.Span = p.span(start)
	return all
}

// flags parses the condition of a `$if`. For V it is only the words before the brace.
func (p *parser) flags() Expr {
	from, errs := p.i, len(p.errs)
	x, again := p.asWords[from]
	if !again {
		if p.k() == LBrace {
			return p.missingExpr()
		}
		if x = p.expr(precLowest); p.k() == LBrace && len(p.errs) == errs {
			return x
		}
	}
	for i := from; ; i++ {
		switch t := p.toks[i]; {
		case t.Kind == LBrace:
			if p.asWords == nil {
				p.asWords = map[int]Expr{}
			}
			p.asWords[from] = x
			p.i, p.errs = i, p.errs[:errs]
			return p.words(from, x)
		case t.Kind == EOF || t.NL && i > from:
			p.beyond = p.beyond || p.partial && t.Kind == EOF
			return x
		}
	}
}

// words stands for what goes from a token up to the cursor, that V only takes as words. It
// looks like x.
func (p *parser) words(from int, x Expr) *BadExpr {
	p.forgive()
	bad := &BadExpr{exprNode: exprNode{Span{p.toks[from].Pos, p.prevEnd()}}}
	if x.End() <= bad.End() {
		bad.X = x
	}
	return bad
}

func (p *parser) matchExpr(comptime bool, body func() *Block) *Match {
	start := p.pos()
	if comptime {
		p.next()
	}
	p.next()
	m := &Match{Comptime: comptime}
	p.withHeader(strictHeader, func() {
		if p.k() == KwMut {
			p.next()
			m.Mut = true
		}
		if p.k() == LBrace && !p.looksMapLit() {
			m.Subject = p.bad("a value to match")
		} else {
			m.Subject = p.expr(precLowest)
		}
	})
	opened := !comptime && p.k() != LBrace && p.branchesFollow()
	if opened {
		p.forgive()
	} else {
		opened = p.opens()
	}
	if opened {
		p.within(func() {
			p.list(RBrace, func() {
				b := &MatchBranch{}
				from := p.pos()
				if p.k() == KwElse || p.k() == Dollar && p.peek(1).Kind == KwElse {
					p.got(Dollar)
					p.next()
					b.Else = true
				} else if comptime {
					b.Conds = p.patterns()
				} else {
					p.withHeader(branchHeader, func() {
						defer p.severalSince(p.i)
						for {
							b.Conds = append(b.Conds, p.matchCond())
							if !p.got(Comma) {
								break
							}
							if p.k() == LBrace {
								p.unexpected("another value after `,`")
								break
							}
						}
					})
				}
				if p.k() != LBrace && !p.borrows() && !p.elseAhead(0) {
					p.unexpected("`{`")
					b.Body = &Block{RBrace: -1}
					end := p.span(from).E // not where the branch before ends, if nothing is here
					b.Body.Span = Span{end, end}
				} else {
					p.branch = true
					p.heads++
					b.Body = body()
					p.heads--
				}
				b.Span = p.span(from)
				m.Branches = append(m.Branches, b)
				p.got(Comma)
			})
		})
	}
	m.Span = p.span(start)
	return m
}

// patterns parses what a branch of a `$match` is for. For V it is only the words before the
// brace.
func (p *parser) patterns() (out []Expr) {
	p.withHeader(branchHeader, func() {
		for ok := true; ok; ok = p.got(Comma) {
			from, errs := p.i, len(p.errs)
			var x Expr
			if p.k() == LBrace {
				x = p.missingExpr()
			} else {
				x = p.matchCond()
			}
			end := p.i
			for k := p.k(); k != LBrace && k != Comma && k != RBrace && k != EOF && !p.startsDecl(); k = p.k() {
				p.next()
			}
			if p.i > end || len(p.errs) > errs && p.k() == LBrace {
				p.errs = p.errs[:errs]
				x = p.words(from, x)
			}
			out = append(out, x)
		}
	})
	return out
}

// branchesFollow reports whether the brace that opens a match is missing for sure: what goes
// before the next one is the first branch, and the body of this ends in an `else`.
func (p *parser) branchesFollow() bool {
	if p.nl() {
		return false
	}
	i := 0
	for ; p.peek(i).Kind != LBrace; i++ {
		if k := p.peek(i).Kind; k == EOF || k == RBrace || i > 0 && p.peek(i).NL {
			return false
		}
	}
	return p.closing(i) > 0 && p.elseAhead(i+1)
}

// elseAhead reports whether there is an `else` that is not of an `if` after the token that is
// i ahead, before the block that it is in ends. It is that of a `match`, and V does not ask for
// the brace that closes the branch before it.
func (p *parser) elseAhead(i int) bool {
	inIf := false
	for ; !p.border(i); i++ {
		switch p.peek(i).Kind {
		case EOF, RBrace:
			return false
		case KwIf:
			inIf = true
		case KwElse:
			if !inIf {
				return true
			}
			inIf = p.peek(i+1).Kind == KwIf
		case LBrace:
			if i = p.closing(i); i < 0 {
				return false
			}
			k := p.peek(i + 1).Kind
			inIf = inIf && (k == KwElse || k == LBrace)
		}
	}
	return false
}

func (p *parser) matchCond() Expr {
	switch p.k() {
	case Amp, KwFn, Question, KwShared:
		return p.typ()
	case AndAnd:
		if p.namesTypeAt(1) {
			return p.typ()
		}
	case LBrack:
		if p.peek(1).Kind == RBrack && p.peek(2).Kind == LBrace {
			return p.typ()
		}
	case Dollar: // $int is a type, $embed_file('a').len a value
		if n := p.peek(1); n.Kind != KwIf && (p.peek(2).Kind != LParen || p.text(n) == "comptime") {
			return p.typ()
		}
	case Name:
		if p.typeBeforeBody() {
			return p.typ()
		}
	}
	x := p.expr(precLowest)
	if r, ok := x.(*Range); ok && r.Lo != nil && r.Hi != nil {
		if s := p.src[r.Lo.End():r.Hi.Pos()]; !strings.Contains(s, "...") {
			at := int32(r.Lo.End() + strings.Index(s, ".."))
			p.errorAt(at, at+2, "a branch of a `match` has `a...b`, with b too; only loops have `a..b`")
		}
	}
	return x
}

// typeBeforeBody reports whether the name of a type comes next and then the brace
// that opens the body of a branch, which is never that of a literal. V does not ask for it.
func (p *parser) typeBeforeBody() bool {
	i := 0
	for p.peek(i).Kind == Name && p.peek(i+1).Kind == Dot {
		i += 2
	}
	if t := p.peek(i); t.Kind != Name || !isTypeName(p.text(t)) {
		return false
	}
	i++
	if p.peek(i).Kind == LBrack {
		if i = p.closing(i) + 1; i == 0 {
			return false
		}
	}
	k := p.peek(i).Kind
	return k == LBrace || k != LParen && k != Comma && (p.spare() || p.elseAhead(i))
}

func (p *parser) selectExpr() Expr {
	start := p.pos()
	p.next()
	s := &Select{}
	if p.opens() {
		p.within(func() {
			p.list(RBrace, func() {
				b := &SelectBranch{}
				from := p.pos()
				if p.k() == KwElse {
					p.next()
				} else {
					p.got(Gt) // `> 5 * time.second`, as it was in older versions
					p.withHeader(strictHeader, func() { b.Comm = p.simpleStmt(false) })
				}
				p.checkSelect(s, b, from)
				switch {
				case p.k() == LBrace:
					b.Body = p.block()
				case p.k() != RBrace && p.spare():
					p.unexpected("`{`")
					b.Body = p.block()
				default: // V goes on with the next branch
					b.Body = &Block{Span: p.missing(p.prevEnd()), RBrace: -1}
				}
				b.Span = p.span(from)
				s.Branches = append(s.Branches, b)
			})
		})
	}
	s.Span = p.span(start)
	return s
}

// checkSelect looks at what a new branch waits for.
func (p *parser) checkSelect(s *Select, b *SelectBranch, from int32) {
	var rhs []Expr
	switch c := b.Comm.(type) {
	case *DefineStmt:
		rhs = c.Rhs
	case *AssignStmt:
		rhs = c.Rhs
	}
	if len(rhs) > 0 {
		if !strings.Contains(p.src[rhs[0].Pos():rhs[0].End()], "<-") {
			p.errorAt(int32(rhs[0].Pos()), int32(rhs[0].End()), "a branch of a `select` receives from a channel: `x := <-ch`")
		}
		return
	}
	// It has only one branch for when no channel is ready.
	if b.waits() && slices.ContainsFunc(s.Branches, (*SelectBranch).waits) {
		p.errorAt(from, p.prevEnd(), "a `select` has only one `else`, or one time to wait for")
	}
}

// waits reports whether the branch is `else` or how long to wait.
func (b *SelectBranch) waits() bool {
	if b.Comm == nil {
		return true
	}
	s, ok := b.Comm.(*ExprStmt)
	if !ok {
		return false
	}
	switch x := s.X.(type) {
	case *Unary:
		return x.Op != Arrow
	case *Binary:
		return x.Op != Arrow
	case *BadExpr, *OrExpr:
		return false
	}
	return true
}

// stringLit parses a string token and the expressions interpolated in it.
func (p *parser) stringLit() Expr {
	t := p.next()
	s := &StringLit{exprNode: exprNode{Span{t.Pos, t.End}}}
	lit := p.text(t)
	if lit[0] != '\'' && lit[0] != '"' {
		s.Prefix = lit[0]
	}
	Interpolations(lit, func(from, to int) {
		x, format := p.interpolation(int(t.Pos)+from, int(t.Pos)+to)
		s.Parts = append(s.Parts, x)
		s.Formats = append(s.Formats, p.computed(format, int(t.Pos)+to)...)
	})
	return s
}

// computed parses what is in parentheses in the format of an interpolation.
func (p *parser) computed(from, to int) (list []Expr) {
	for {
		i := strings.IndexByte(p.src[from:to], '(')
		if i < 0 {
			return list
		}
		l := newLexer(p.src[:to], from+i, (to-from)/4)
		l.run(from+i, func() bool { return false })
		q := &parser{src: p.src, all: p.all, toks: l.toks, inText: true, depth: p.depth, translated: p.translated, defers: p.defers, unsafes: p.unsafes}
		q.next()
		x := q.expr(precLowest)
		p.types = p.types || q.types
		if q.k() == RParen && len(q.errs) == 0 {
			list = append(list, x)
		}
		from = max(from+i+1, int(q.pos()))
		l.free()
	}
}

// interpolation parses what is inside of ${ } and tells where its format begins.
func (p *parser) interpolation(from, to int) (x Expr, format int) {
	l := newLexer(p.src[:to], from, (to-from)/4)
	l.run(from, func() bool { return false })
	defer l.free()
	q := &parser{src: p.src, all: p.all, toks: l.toks, partial: true, lends: true, inText: true, depth: p.depth, heads: p.heads, translated: p.translated, defers: p.defers, unsafes: p.unsafes}
	if q.k() == EOF {
		p.errorAt(int32(from)-2, int32(to)+1, "empty interpolation")
		return &BadExpr{exprNode: exprNode{Span{int32(from), int32(from)}}}, to
	}
	q.toks[0].NL = false
	x = q.expr(precLowest)
	p.types = p.types || q.types
	// What follows a colon is a format such as `08.2f`, not V.
	if q.k() == Colon || q.k() == EOF {
	} else if p.heads == 0 || p.inCall || p.inList {
		q.unexpected("`}`")
	} else { // for V a block begins there or after it, and that `}` ends one
		q.forgive()
	}
	for _, e := range append(l.errs, q.errs...) {
		if q.k() == Colon && e.Pos > q.pos() {
			continue
		}
		p.errorAt(e.Pos, e.End, e.Msg)
	}
	p.loose = append(p.loose, q.loose...)
	if format = to; q.k() == Colon {
		format = int(q.pos())
	}
	return x, format
}
