package syntax

import "strings"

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
			if p.inList && !p.attached() {
				return x
			}
			x = p.call(x)
			continue
		case (k == LBrack || k == HashLBrack) && !p.nl():
			if p.inList && !p.attached() {
				return x
			}
			x = p.index(x)
			continue
		case k == LBrace && p.startsStructLit(x):
			x = p.structLit(x)
			continue
		case p.inArrow && (k == KwOr || k == Not || k == Question):
			return x // `<-ch or {}` handles the receive
		case k == KwOr:
			if p.hdr != noHeader && p.peek(1).Kind != LBrace {
				return x
			}
			p.next()
			var body *Block
			body = p.block()
			x = &OrExpr{exprNode{p.span(start)}, x, body}
			continue
		case k == Inc || k == Dec || k == Not && !p.nl() || k == Question && !p.nl():
			// A detached `!` or `?` belongs to what follows.
			if (k == Not || k == Question) && p.inList && !p.attached() {
				return x
			}
			p.next()
			if (k == Inc || k == Dec) && p.k() == Dollar && p.attached() { // `x++$` in translated C
				p.next()
			}
			x = &Postfix{exprNode{p.span(start)}, k, x}
			continue
		case k == KwAs:
			p.next()
			t := p.typ()
			x = &AsExpr{exprNode{p.span(start)}, x, t}
			continue
		case k == DotDot || k == Ellipsis && prec <= precLowest && p.hdr == strictHeader:
			if prec > precLowest {
				return x
			}
			p.next()
			var hi Expr
			if p.startsExpr() || p.inIndex && p.nl() && p.k() != RBrack && p.k() != RBrace && p.k() != EOF && !p.startsDecl() {
				hi = p.expr(precOr)
			}
			x = &Range{exprNode{p.span(start)}, x, hi}
			continue
		case k == Arrow:
			if prec > precLowest {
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
		if q == precLowest || q < prec {
			return x
		}
		if p.inList && !p.attached() && (k == Minus || k == Star || k == Amp) && p.peek(1).Pos == p.tok().End {
			return x // [1 -2]
		}
		pos := p.next().Pos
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
		}
		x = &Binary{exprNode{p.span(start)}, k, pos, x, y}
		appends = false
	}
}

func isCall(x Expr) bool { _, ok := x.(*Call); return ok }

// isType parses the right side of `is`, which may list types: `x is A | B`.
func (p *parser) isType() Expr { return p.typ() }

// continues reports whether the token on a new line belongs to expression x.
func (p *parser) continues(x Expr, prec int) bool {
	k := p.k()
	if k.IsKeyword() && (p.inEnum || p.inInit || p.peek(1).Kind == Colon) {
		return false
	}
	switch k {
	case Dot:
		// `.name:` starts the next entry of a map keyed by enum values.
		n := p.peek(2).Kind
		if p.inMap && n == Colon {
			return false
		}
		// `.name {` and `.name,` start the next branch of a match.
		return !(p.hdr == strictHeader)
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

func (p *parser) startsExpr() bool {
	if p.nl() {
		return false
	}
	switch p.k() {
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
		if ok && basicTypes[id.Name] {
			return p.hdr == noHeader && p.attached()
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
	case strictHeader:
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
	s := &StructLit{Type: typ, LBrace: p.pos()}
	p.next()
	p.within(func() {
		p.list(RBrace, func() {
			p.attrs()
			s.Fields = append(s.Fields, p.arg())
			p.got(Comma)
		})
	})
	s.Span = p.span(int32(typ.Pos()))
	return s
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
	if k := p.k(); k == KwMut || k == KwShared && p.peek(1).Kind == Name && !p.peek(1).NL {
		p.next()
		a.Mut = true
	}
	a.X = p.expr(precLowest)
	a.Span = p.span(start)
	return a
}

func (p *parser) call(fn Expr) Expr {
	c := &Call{Fn: fn, LParen: p.pos(), RParen: -1}
	p.next()
	p.within(func() {
		for {
			p.skipSemis()
			if p.k() == RParen {
				c.RParen = p.pos()
				p.next()
				return
			}
			if p.k() == EOF || p.k() == RBrace || p.startsDecl() {
				p.unexpected("`)`")
				return
			}
			before := p.i
			c.Args = append(c.Args, p.arg())
			if p.k() == Comma {
				p.next()
				continue
			}
			if p.startsExpr() && p.i > before { // V does not ask for the comma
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
				if a.Name == nil && !a.Spread && p.indent(p.pos()) <= p.indent(c.LParen) {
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
	c.Span = p.span(int32(fn.Pos()))
	return c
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
			} else if (p.k() == KwShared || p.k() == KwAtomic) && p.peek(1).Kind == KwFn {
				ix.Args = append(ix.Args, p.typ())
			} else {
				ix.Args = append(ix.Args, p.expr(precLowest))
			}
			if !p.got(Comma) || p.i == before {
				break
			}
		}
	})
	if len(ix.Args) == 0 && !lifetimes {
		p.unexpected("an index")
	}
	p.want(RBrack)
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
			p.want(RParen)
		} else {
			s.Name = p.name("a compile-time name")
		}
		s.Span = p.span(start)
		return s
	}
	// A dot may end a line when the name follows, further indented, on the next.
	if p.k() == Name || p.k().IsKeyword() && !p.nl() {
		if !p.nl() || p.indent(p.pos()) > p.indent(start) && p.peek(1).Kind == LParen {
			sel := p.ident()
			return &Selector{exprNode{p.span(start)}, x, sel}
		}
	}
	p.unexpected("a name after `.`")
	e := p.prevEnd()
	return &Selector{exprNode{p.span(start)}, x, &Ident{exprNode{Span{e, e}}, ""}}
}

func (p *parser) unary() Expr {
	p.depth++
	defer func() { p.depth-- }()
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
		if p.nl() && (p.k() == RBrace || p.k() == EOF || p.startsDecl()) {
			return &Unary{exprNode{p.span(start)}, k, p.bad("an expression")}
		}
		if p.k() == Lifetime {
			return p.typeExpr(p.typ())
		}
		if k == Amp || k == AndAnd {
			if c := p.pointerCast(); c != nil {
				return c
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
			q.X = p.expr(precLowest)
			p.skipSemis()
		})
		p.want(RParen)
		q.Span = p.span(start)
		return q
	case LBrack:
		return p.arrayExpr()
	case LBrace:
		return p.mapLit()
	case Dot:
		p.next()
		if (p.k() == Name || p.k().IsKeyword()) && !p.nl() {
			id := p.ident()
			return &EnumVal{exprNode{p.span(start)}, id}
		}
		p.unexpected("an enum value")
		e := p.prevEnd()
		return &EnumVal{exprNode{p.span(start)}, &Ident{exprNode{Span{e, e}}, ""}}
	case Question, Ellipsis:
		if k == Ellipsis {
			p.next()
			x := p.expr(precLowest)
			return &Unary{exprNode{p.span(start)}, k, x}
		}
		return p.typeExpr(p.typ())
	case Pipe, OrOr:
		return p.lambda()
	case Dollar:
		return p.comptimeExpr()
	case KwIf:
		return p.ifExpr(false, p.block)
	case KwMatch:
		if n := p.peek(1); n.Kind == Dot && !n.NL || n.Kind == LParen && n.Pos == p.tok().End && p.peek(p.closing(1)+1).Kind != LBrace {
			return p.ident()
		}
		return p.matchExpr(false, p.block)
	case KwSelect:
		if p.peek(1).Kind != LBrace {
			return p.ident()
		}
		return p.selectExpr()
	case KwFn:
		return p.fnLit()
	case KwUnsafe:
		p.next()
		b := p.block()
		return &Unsafe{exprNode{p.span(start)}, b}
	case KwLock, KwRLock:
		if n := p.peek(1); n.Kind == Dot || n.Kind.IsAssign() || n.Kind == RParen || n.Kind == Comma || n.Kind == LBrack ||
			n.Kind == LParen && n.Pos == p.tok().End { // a function called `lock`
			return p.ident()
		}
		p.next()
		l := &Lock{}
		if p.k() != LBrace {
			p.withHeader(strictHeader, func() { l.Exprs = p.exprList() })
		}
		for p.k() == Semi && (p.peek(1).Kind == KwLock || p.peek(1).Kind == KwRLock) { // lock a; rlock b {
			p.i += 2
			p.withHeader(strictHeader, func() { l.Exprs = append(l.Exprs, p.exprList()...) })
		}
		l.Body = p.block()
		l.Span = p.span(start)
		return l
	case KwGo, KwSpawn:
		p.next()
		x := p.expr(precLowest)
		return &Spawn{exprNode{p.span(start)}, x}
	case KwMut:
		p.next()
		x := p.unary()
		return &MutExpr{exprNode{p.span(start)}, k, x}
	case KwShared, KwAtomic, KwStatic, KwVolatile:
		if n := p.peek(1); (n.Kind == Name || n.Kind == Amp || n.Kind == LBrack && n.Pos > p.tok().End) && !n.NL {
			return p.typeExpr(p.typ())
		}
		return p.ident()
	case KwSizeOf, KwTypeOf, KwIsRefType, KwOffsetOf, KwDump, KwLikely, KwUnlikely:
		if n := p.peek(1).Kind; n != LParen && n != LBrack {
			return p.ident()
		}
		return p.builtinExpr()
	case KwStruct, KwUnion:
		if p.peek(1).Kind == LBrace {
			if p.anonStructValue() {
				t := p.next()
				return p.structLit(&StructType{exprNode: exprNode{Span{t.Pos, t.End}}})
			}
			return p.typeExpr(p.typ())
		}
	}
	// V accepts most keywords as plain names.
	if k := p.k(); k.IsKeyword() && !p.nl() {
		switch k {
		case KwElse, KwIn, KwIs, KwAs, KwOr, KwReturn, KwImport, KwPub, KwConst, KwStruct, KwInterface, KwBreak, KwContinue:
		default:
			return p.ident()
		}
	}
	if k := p.k(); k == KwModule || k == KwType || k == KwEnum || k == KwAsm {
		return p.ident()
	}
	return p.bad("an expression")
}

// pointerCast parses the rest of &T(x), a cast to a pointer that an index or a
// field may follow. It returns nil, and reads nothing, if that is not what it is.
func (p *parser) pointerCast() Expr {
	n := 0
	for n < 8 && (p.peek(n).Kind == Amp || p.peek(n).Kind == AndAnd) {
		n++
	}
	name := p.peek(n)
	if q := p.peek(n + 2); name.Kind == Name && p.peek(n+1).Kind == Dot && q.Kind == Name {
		if s := p.text(name); s == "C" || s == "JS" { // may be a function as well
			return nil
		}
		name = q
	}
	if s := p.text(name); name.Kind != Name || !basicTypes[s] && !isTypeName(s) {
		return nil
	}
	i, errs := p.i, len(p.errs)
	p.i = i - 1
	t := p.typ()
	if p.k() != LParen || !p.attached() || len(p.errs) != errs {
		p.beyond = p.beyond || p.partial && p.k() == EOF
		p.i, p.errs = i, p.errs[:errs]
		return nil
	}
	return p.call(t)
}

// anonStructValue tells the literal `struct { a: 1 }` from the type `struct { a int }`.
func (p *parser) anonStructValue() bool {
	a, b := p.peek(2), p.peek(3)
	switch a.Kind {
	case RBrace:
		return false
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

func (p *parser) nameExpr() Expr {
	t, n := p.tok(), p.peek(1)
	attached := n.Pos == t.End
	switch p.text(t) {
	case "map":
		if n.Kind == LBrack && attached {
			return p.typeExpr(p.typ())
		}
	case "chan":
		if (n.Kind == Name || n.Kind == LBrack || n.Kind == Amp || n.Kind == AndAnd || n.Kind == Question || n.Kind == KwFn || n.Kind == KwMut) && !n.NL && !attached {
			return p.typeExpr(p.typ())
		}
	case "thread":
		if n.Kind == Name && !n.NL {
			return p.typeExpr(p.typ())
		}
	case "sql":
		if (n.Kind == Name || n.Kind == LParen && !attached) && !n.NL && p.sqlFollows() {
			start := p.next().Pos
			s := &Sql{}
			p.withHeader(strictHeader, func() { s.DB = p.expr(precLowest) })
			s.Body, s.Blocks = p.skipBraces(func() bool { return p.sqlWord(s) })
			s.Span = p.span(start)
			return s
		}
	}
	return p.ident()
}

// sqlWord takes the type that follows the current word of a sql block, if one does.
func (p *parser) sqlWord(s *Sql) bool {
	word, last := p.text(p.tok()), p.toks[p.i-1]
	first := p.nl() || last.Kind == LBrace || last.Kind == Semi || p.text(last) == "dynamic"
	switch word {
	case "select", "create", "drop", "insert", "upsert", "delete", "update":
		if !first {
			return false
		}
		s.Verb, s.Rows = word, nil
	case "from", "into", "table", "join":
		first = false
	default:
		return false
	}
	p.next()
	switch {
	case word == "select":
		if p.text(p.tok()) == "distinct" {
			p.next()
		}
		if next := p.text(p.tok()); p.k() == Name && next != "from" {
			s.Verb = next
		}
	case !first || word == "update":
		if p.k() != Name {
			break
		}
		t := p.typ()
		s.Tables = append(s.Tables, t)
		if word == "from" && s.Rows == nil {
			s.Rows = t
		}
	}
	return true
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
	if _, ok := t.(*ArrayType); ok && p.k() == LBrack && p.attached() { // [3]int[1, 2, 3]
		v := p.arrayExpr()
		s := p.span(int32(t.Pos()))
		return &StructLit{exprNode: exprNode{s}, Type: t, LBrace: int32(v.Pos()), Fields: []*Arg{{Span: Span{int32(v.Pos()), int32(v.End())}, X: v}}}
	}
	if p.k() != LBrace || p.nl() || p.hdr == strictHeader && !p.attached() {
		return t
	}
	if _, isFn := t.(*FnType); isFn {
		return t
	}
	switch m := t.(type) {
	case *MapType:
		if n := p.peek(1).Kind; n != RBrace {
			lit := p.mapLit().(*MapLit)
			s := p.span(int32(m.Pos()))
			return &StructLit{exprNode: exprNode{s}, Type: m, LBrace: lit.P, Fields: []*Arg{{Span: lit.Span, X: lit}}}
		}
	case *PrefixType:
		if m.X == nil {
			return t
		}
	}
	return p.structLit(t)
}

func (p *parser) arrayExpr() Expr {
	start := p.pos()
	// `[]T` and `[n]T` are types; a list never has an operand attached to it.
	if end := p.matchingBracket(); end > 0 {
		n := p.peek(end + 1)
		empty := end == 1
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
				if m := p.peek(end + 2); empty && m.Kind == Name && m.Pos == n.End {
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
	a := &ArrayLit{}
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

// closing returns how many tokens ahead the bracket that is from tokens ahead
// closes, -1 if it does not before the next declaration.
func (p *parser) closing(from int) int {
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
				if n := len(open) - 1; n >= 0 {
					p.closes[open[n]] = int32(i)
					open = open[:n]
				}
			}
		}
	}
	i := p.i + from
	if i < len(p.toks) && p.closes[i] > 0 {
		return int(p.closes[i]) - p.i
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
		end := p.closing(j)
		if end < 0 || p.peek(end+1).Pos != p.peek(end).End {
			return false
		}
		j = end + 1
	}
	switch p.peek(j).Kind {
	case Name, Amp, Question, KwFn, KwShared:
		return true
	}
	return false
}

func (p *parser) mapLit() Expr {
	start := p.pos()
	p.next()
	m := &MapLit{}
	p.within(func() {
		p.list(RBrace, func() {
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
			if (isCond || isIf) && p.k() != Colon {
				val = &BadExpr{exprNode{Span{p.prevEnd(), p.prevEnd()}}}
				m.Orm = true
			} else if p.want(Colon) {
				p.inMap = true
				val = p.expr(precLowest)
				p.inMap = false
			} else {
				val = &BadExpr{exprNode{Span{p.prevEnd(), p.prevEnd()}}}
			}
			m.Keys = append(m.Keys, key)
			m.Vals = append(m.Vals, val)
			p.got(Comma)
		})
	})
	m.Span = p.span(start)
	return m
}

func (p *parser) lambda() Expr {
	start := p.pos()
	l := &Lambda{}
	if p.next().Kind == Pipe {
		for p.k() != Pipe && p.k() != EOF && !p.nl() {
			before := p.i
			l.Params = append(l.Params, p.binding())
			p.got(Comma)
			if p.i == before {
				break
			}
		}
		p.want(Pipe)
	}
	if p.k() == LBrace && !p.looksMapLit() {
		from := p.pos()
		b := p.block()
		l.Body = &Unsafe{exprNode{p.span(from)}, b}
	} else {
		l.Body = p.expr(precLowest)
	}
	l.Span = p.span(start)
	return l
}

func (p *parser) fnLit() Expr {
	start := p.pos()
	p.next()
	f := &FnLit{}
	// `fn [a, mut b] (x int)` captures; `fn [T] (x T)` is generic.
	for p.k() == LBrack {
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
		p.want(RBrack)
	}
	if p.k() != LParen {
		p.unexpected("`(`")
		f.Span = p.span(start)
		return f
	}
	f.Params = p.params()
	f.Ret = p.result()
	if p.k() == LBrace && !p.nl() {
		f.Body = p.block()
		f.Span = p.span(start)
		return f
	}
	return &FnType{exprNode{p.span(start)}, f.Params, f.Ret}
}

func (p *parser) builtinExpr() Expr {
	start := p.pos()
	b := &Builtin{Kind: p.next().Kind}
	if p.k() == LBrack {
		p.next()
		b.Args = append(b.Args, p.typ())
		p.want(RBrack)
		if p.k() == LParen && p.attached() {
			p.next()
			p.want(RParen)
		}
	} else if p.want(LParen) {
		p.within(func() {
			for p.k() != RParen && p.k() != EOF && p.k() != RBrace {
				before := p.i
				b.Args = append(b.Args, p.expr(precLowest))
				if !p.got(Comma) || p.i == before {
					break
				}
			}
			p.skipSemis()
		})
		p.want(RParen)
	}
	b.Span = p.span(start)
	return b
}

func (p *parser) comptimeExpr() Expr {
	start := p.pos()
	switch p.peek(1).Kind {
	case KwIf:
		return p.ifExpr(true, p.block)
	case KwMatch:
		return p.matchExpr(true, p.block)
	}
	p.next()
	c := &ComptimeCall{Name: p.name("a compile-time function")}
	if p.k() == LBrace && c.Name.Name == "comptime" {
		b := p.block()
		return &Unsafe{exprNode{p.span(start)}, b}
	}
	if p.k() == LParen && p.attached() {
		p.next()
		p.within(func() {
			for p.k() != RParen && p.k() != EOF && p.k() != RBrace {
				before := p.i
				c.Args = append(c.Args, p.arg().X)
				if !p.got(Comma) || p.i == before {
					break
				}
			}
		})
		p.want(RParen)
	}
	c.Span = p.span(start)
	return c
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
		p.withHeader(hdr, func() { b.Cond = p.condition() })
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
		}
		if p.k() == KwIf {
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

func (p *parser) condition() Expr {
	start := p.pos()
	if p.k() == LBrace {
		return p.bad("a condition")
	}
	if p.bindingsBefore(Define) {
		g := &Guard{Vars: p.bindingList()}
		p.next()
		g.X = p.expr(precLowest)
		g.Span = p.span(start)
		return g
	}
	return p.expr(precLowest)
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
		if p.k() == LBrace {
			m.Subject = p.bad("a value to match")
		} else {
			m.Subject = p.expr(precLowest)
		}
	})
	if p.want(LBrace) {
		p.within(func() {
			p.list(RBrace, func() {
				b := &MatchBranch{}
				from := p.pos()
				if p.k() == KwElse || p.k() == Dollar && p.peek(1).Kind == KwElse {
					p.got(Dollar)
					p.next()
					b.Else = true
				} else {
					p.withHeader(strictHeader, func() {
						for {
							b.Conds = append(b.Conds, p.matchCond())
							if !p.got(Comma) || p.k() == LBrace {
								break
							}
						}
					})
				}
				if p.k() != LBrace {
					p.unexpected("`{`")
					b.Body = &Block{RBrace: -1}
					end := p.span(from).E // not where the branch before ends, if nothing is here
					b.Body.Span = Span{end, end}
				} else {
					b.Body = body()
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

func (p *parser) matchCond() Expr {
	switch p.k() {
	case Amp, KwFn, Question, Dollar, KwShared:
		if p.k() != Dollar || p.peek(1).Kind != KwIf {
			return p.typ()
		}
	}
	return p.expr(precLowest)
}

func (p *parser) selectExpr() Expr {
	start := p.pos()
	p.next()
	s := &Select{}
	if p.want(LBrace) {
		p.within(func() {
			p.list(RBrace, func() {
				b := &SelectBranch{}
				from := p.pos()
				if p.k() == KwElse {
					p.next()
				} else {
					p.withHeader(strictHeader, func() { b.Comm = p.simpleStmt(false) })
				}
				b.Body = p.block()
				b.Span = p.span(from)
				s.Branches = append(s.Branches, b)
			})
		})
	}
	s.Span = p.span(start)
	return s
}

// stringLit parses a string token and the expressions interpolated in it.
func (p *parser) stringLit() Expr {
	t := p.next()
	s := &StringLit{exprNode: exprNode{Span{t.Pos, t.End}}}
	body := p.text(t)
	i := 0
	if body[0] != '\'' && body[0] != '"' {
		s.Prefix = body[0]
		i = strings.IndexAny(body, `'"`)
	}
	if s.Prefix == 'r' || !strings.Contains(body, "${") {
		return s
	}
	quote := body[i]
	for i++; i < len(body); {
		switch {
		case body[i] == '\\':
			i += 2
		case body[i] == quote:
			return s
		case body[i] == '$' && i+1 < len(body) && body[i+1] == '{':
			end, ok := interpolationEnd(body, i+2, 0)
			if !ok {
				return s
			}
			from, to := int(t.Pos)+i+2, int(t.Pos)+end-1
			s.Parts = append(s.Parts, p.interpolation(from, to))
			i = end
		default:
			i++
		}
	}
	return s
}

func (p *parser) interpolation(from, to int) Expr {
	l := newLexer(p.src[:to], from, (to-from)/4)
	l.run(from, func() bool { return false })
	defer l.free()
	q := &parser{src: p.src, toks: l.toks, depth: p.depth}
	if q.k() == EOF {
		p.errorAt(int32(from)-2, int32(to)+1, "empty interpolation")
		return &BadExpr{exprNode{Span{int32(from), int32(from)}}}
	}
	q.toks[0].NL = false
	x := q.expr(precLowest)
	p.types = p.types || q.types
	// What follows a colon is a format such as `08.2f`, not V.
	if q.k() != Colon && q.k() != EOF {
		q.unexpected("`}`")
	}
	for _, e := range append(l.errs, q.errs...) {
		if q.k() == Colon && e.Pos > q.pos() {
			continue
		}
		p.errorAt(e.Pos, e.End, e.Msg)
	}
	return x
}
