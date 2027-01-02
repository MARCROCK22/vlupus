package syntax

import "slices"

// sql parses `sql db { ... }`. The cursor is at the word.
func (p *parser) sql() Expr {
	start := p.next().Pos
	s := &Sql{From: -1, Where: -1}
	p.withHeader(strictHeader, func() { s.DB = p.expr(precLowest) })
	if id, ok := s.DB.(*Ident); ok && id.Name != "" && id.Name[0] >= 'A' && id.Name[0] <= 'Z' {
		p.errorAt(id.P, id.E, "a query needs a variable with the database, and `"+id.Name+"` is the name of a type")
	}
	from := p.i
	s.Body, s.Blocks = p.skipBraces(nil)
	s.Span = p.span(start)
	if p.i == from {
		return s
	}
	in := p.toks[from+1 : p.i]
	for i, t := range in {
		switch t.Kind {
		case Amp:
			if i > 0 && !ends(in[i-1].Kind) {
				p.errorAt(t.Pos, t.End, "a query takes no references: write the value without `&`")
			} else {
				p.errorAt(t.Pos, t.End, "in `sql` the conditions are joined with `&&`")
			}
		case Tilde:
			s.Unread = append(s.Unread, Span{t.Pos, t.End})
		case Not: // the other ones, as in f()!, touch what is before them
			if next := in[min(i+1, len(in)-1)]; next.Pos == t.End && i > 0 && (in[i-1].End < t.Pos || !ends(in[i-1].Kind)) {
				s.Unread = append(s.Unread, Span{t.Pos, t.End})
			}
		}
	}
	// V only keeps the words, and looks among them for what it knows. So nothing in there is
	// an error of syntax, and what cannot be understood is left out. The end is that of the
	// braces, whatever is open inside of them.
	end := Token{Pos: s.Body.E, End: s.Body.E, Kind: EOF, NL: true}
	if n := len(in); n > 0 && in[n-1].Kind == RBrace && in[n-1].End == s.Body.E {
		in, end.Pos, end.End = in[:n-1], s.Body.E-1, s.Body.E-1
	}
	q := &parser{src: p.src, all: p.all, toks: append(slices.Clone(in), end), depth: p.depth, translated: p.translated, inSql: true}
	s.Stmts = q.sqlStmts(s)
	p.types = p.types || q.types
	read := readSql(p.src, in)
	s.Dropped, s.Refused, s.Fails, s.Full, s.From, s.Where = read.drop, read.refused, read.fails, read.full, read.from, read.where
	for i := 1; i < len(in) && s.Dropped == nil; i++ {
		if t, b := in[i], in[i-1]; (t.Kind == AndAnd || t.Kind == OrOr) && (b.Kind == AndAnd || b.Kind == OrOr || b.Kind == LParen || p.text(b) == "where") {
			p.errorAt(t.Pos, t.End, "unexpected `"+t.Kind.String()+"`, expected a condition")
		}
	}
	s.Same = s.Dropped == nil && read.n == len(s.Stmts)
	s.Lost = s.Lost || s.Dropped != nil
	return s
}

// All returns the statements and those inside of them, as they are written.
func (s *Sql) All() []*SqlStmt {
	var out []*SqlStmt
	var add func(list []*SqlStmt)
	add = func(list []*SqlStmt) {
		for _, x := range list {
			out = append(out, x)
			add(x.Inner)
		}
	}
	add(s.Stmts)
	slices.SortStableFunc(out, func(a, b *SqlStmt) int { return int(a.first() - b.first()) })
	return out
}

// first is where the statement begins, without what goes before it in `with`.
func (s *SqlStmt) first() int32 {
	at := s.P
	for _, x := range s.Inner {
		if x.Name != nil {
			at = x.E
		}
	}
	return at
}

func (p *parser) sqlStmts(in *Sql) (list []*SqlStmt) {
	for p.k() != EOF {
		if s := p.sqlStmt(in); s != nil {
			list = append(list, s)
			in.Lost = in.Lost || s.Table == nil
		} else {
			p.next()
			in.Lost = true
		}
	}
	return list
}

// inner reports whether a query in parentheses is at the cursor, as part of another query.
func (p *parser) inner() bool { return p.k() == LParen && p.text(p.peek(1)) == "select" }

// sqlInner parses it.
func (p *parser) sqlInner(in *Sql) []*SqlStmt {
	in.Lost = true
	all, end := p.toks, p.i
	for depth := 0; end < len(all)-1; end++ {
		if k := all[end].Kind; k == LParen {
			depth++
		} else if k == RParen {
			if depth--; depth == 0 {
				break
			}
		}
	}
	p.toks = append(slices.Clone(all[:end]), Token{Pos: all[end].Pos, End: all[end].Pos, Kind: EOF, NL: true})
	p.next()
	list := p.sqlStmts(in)
	p.toks, p.i = all, end
	if p.k() == RParen {
		p.next()
	}
	return list
}

// sqlMore reports whether a group, a condition on groups or another query begins at the cursor.
func (p *parser) sqlMore() bool {
	switch p.word() {
	case "group":
		return p.text(p.peek(1)) == "by"
	case "having", "union", "intersect", "except":
		return !compares(p.peek(1).Kind)
	}
	return false
}

// ends reports whether a value can end with a token of kind k.
func ends(k Kind) bool {
	switch k {
	case Name, Number, String, Rune, RParen, RBrack, RBrace:
		return true
	}
	return k.IsKeyword()
}

func (p *parser) word() string { return p.text(p.tok()) }

// isWord reports whether a name can be at the cursor: those of columns can be of the language.
func (p *parser) isWord() bool { return p.k() == Name || p.k().IsKeyword() }

// sqlEnds reports whether the statement ends at the cursor, or one of the words is there. V
// does not look at what they are in the middle of.
func (p *parser) sqlEnds(words ...string) bool {
	switch w := p.word(); w {
	case "insert", "upsert", "select", "delete", "update":
		return true
	case "create", "drop":
		return p.text(p.peek(1)) == "table"
	case "dynamic":
		n := p.text(p.peek(1))
		return n == "select" || n == "update"
	default:
		return p.k() == EOF || slices.Contains(words, w)
	}
}

// sqlLast reports whether the word at the cursor is the last one of its part of a statement, or
// one of the words follows.
func (p *parser) sqlLast(words ...string) bool {
	p.i++
	defer func() { p.i-- }()
	return p.sqlEnds("where", "order", "limit", "offset") || slices.Contains(words, p.word())
}

// compares reports whether an operator goes between a column and what it is compared with.
func compares(k Kind) bool {
	switch k {
	case Eq, Ne, Lt, Le, Gt, Ge, KwIn, NotIn, KwIs, NotIs, Assign:
		return true
	}
	return false
}

// sqlStmt parses a statement of the block in, nil if none begins here.
func (p *parser) sqlStmt(in *Sql) *SqlStmt {
	start := p.pos()
	s := &SqlStmt{}
	if p.word() == "with" && p.text(p.peek(2)) == "as" { // with name as (select from Table), ...
		for p.k() == Comma || p.word() == "with" {
			p.next()
			if !p.isWord() || p.sqlEnds() {
				break
			}
			name := p.ident()
			if p.word() == "as" {
				p.next()
			}
			if p.inner() {
				for _, x := range p.sqlInner(in) {
					x.Name = name
					s.Inner = append(s.Inner, x)
				}
			}
		}
	}
	if !p.sqlEnds() || p.k() == EOF {
		if len(s.Inner) == 0 {
			return nil
		}
		s.Span = p.span(start)
		return s
	}
	if p.word() == "dynamic" {
		p.next()
		s.Dynamic = true
	}
	s.Verb = p.text(p.next())
	switch s.Verb {
	case "create", "drop":
		p.next()
		s.Table = p.sqlTable()
	case "insert", "upsert":
		if p.text(p.peek(1)) == "into" && p.isWord() { // whatever the variable is called
			s.Values = append(s.Values, p.ident())
		} else if !p.sqlEnds("into") {
			s.Values = append(s.Values, p.sqlValue())
		}
		if p.word() == "into" {
			p.next()
			s.Table = p.sqlTable()
		}
	case "update":
		s.Table = p.sqlTable()
		if p.word() == "set" {
			p.next()
			s.Sets = p.sqlTests(in, s, precLowest, "where")
			s.InSet = len(s.Data)
		}
		in.Lost = in.Lost || len(s.Sets)+len(s.Data) == 0
		p.sqlTail(in, s)
	case "select":
		p.sqlColumns(in, s)
		fallthrough
	default:
		if p.word() == "from" {
			p.next()
			s.Table = p.sqlTable()
		}
		p.sqlTail(in, s)
	}
	s.Span = p.span(start)
	return s
}

// sqlTable parses the name of a table, nil if it is not written yet.
func (p *parser) sqlTable() Expr {
	if p.k() != Name || p.sqlEnds("from", "into", "where", "set", "order", "limit", "offset", "join", "on") && p.peek(1).Kind != Dot {
		return nil
	}
	return p.typ()
}

// sqlColumns parses what a select gives: some columns, what it computes, or nothing for all.
func (p *parser) sqlColumns(in *Sql, s *SqlStmt) {
	if p.word() == "distinct" {
		p.next()
	}
	switch w := p.word(); w {
	case "count", "sum", "avg", "min", "max":
		p.next()
		s.Gives = w
	}
	for !p.sqlEnds("from", "where", "order", "limit", "offset") {
		if p.isWord() {
			s.Columns = append(s.Columns, p.sqlColumn())
		} else if k := p.next().Kind; k != Comma && (s.Gives == "" || k != LParen && k != RParen) {
			in.Lost = true
		}
	}
}

// sqlColumn parses the name of a column: age, or Person.age.
func (p *parser) sqlColumn() (x Expr) {
	x = p.ident()
	for p.k() == Dot {
		x = p.selector(x)
	}
	return x
}

// sqlTail parses what follows the table.
func (p *parser) sqlTail(in *Sql, s *SqlStmt) {
	where := false
	for !p.sqlEnds() {
		if p.inner() {
			s.Inner = append(s.Inner, p.sqlInner(in)...)
			continue
		}
		known := true
		switch p.text(p.next()) {
		case "inner", "left", "right", "full", "outer":
			known = p.sqlEnds("join", "outer")
		case "join":
			t := p.sqlTable()
			if known = t != nil; known {
				s.Joined = append(s.Joined, t)
			}
		case "on": // Person.city == City.id
			for !p.sqlEnds("join", "inner", "left", "right", "full", "where", "order", "limit", "offset") {
				if p.isWord() {
					s.Columns = append(s.Columns, p.sqlColumn())
				} else {
					known = p.next().Kind == Eq && known
				}
			}
		case "group": // by a, b
			if known = false; p.word() != "by" {
				break
			}
			for ok := true; ok; ok = p.k() == Comma {
				if p.next(); p.isWord() && !p.sqlEnds("where", "order", "limit", "offset") && !p.sqlMore() {
					s.Columns = append(s.Columns, p.sqlColumn())
				}
			}
		case "having":
			known = false
			s.Tests = append(s.Tests, p.sqlTests(in, s, precSum, "where", "order", "limit", "offset")...)
		case "union", "intersect", "except":
			known = false
			if p.word() == "all" {
				p.next()
			}
			if p.word() == "select" {
				s.Inner = append(s.Inner, p.sqlStmt(in))
			}
		case "where":
			n, queries, from := len(s.Tests)+len(s.Data), len(s.Inner), p.pos()
			s.Tests = append(s.Tests, p.sqlTests(in, s, precSum, "order", "limit", "offset")...)
			if at := p.span(from); !s.Dynamic && at.E > at.P && len(s.Tests)+len(s.Data) == n && len(s.Inner) == queries {
				s.Bare = &at
			}
			known = !where && len(s.Tests)+len(s.Data) > n // V only keeps the last one
			where = true
		case "order":
			if known = p.word() == "by"; !known {
				break
			}
			if p.next(); p.isWord() && p.peek(1).Kind == LParen && !p.sqlEnds() { // random()
				if x := p.ident(); p.peek(1).Kind != RParen {
					s.By = append(s.By, x)
				} else {
					s.Calls = append(s.Calls, x)
				}
				known = false
			} else if known = p.isWord() && (!p.sqlEnds("where", "limit", "offset") || p.sqlLast("asc", "desc")); known { // or a column called limit
				s.By = append(s.By, p.sqlColumn())
			}
		case "asc", "desc":
			known = len(s.By) > 0
		case ",": // order by a, b
			if known = false; len(s.By) > 0 && p.isWord() && !p.sqlEnds("where", "limit", "offset") {
				s.Columns = append(s.Columns, p.sqlColumn())
			}
		case "limit", "offset":
			if !p.sqlEnds("where", "order", "limit", "offset") {
				x := p.sqlValue()
				s.Values = append(s.Values, x)
				known = single(x)
			} else if known = p.isWord() && !p.sqlEnds() && p.sqlLast(); known { // a variable called limit
				s.Values = append(s.Values, p.ident())
			}
		default:
			known = false
		}
		in.Lost = in.Lost || !known
	}
}

// single reports whether x is one of the values that V takes for a limit.
func single(x Expr) bool {
	switch x := x.(type) {
	case *Ident, *Lit, *StringLit, *EnumVal:
		return true
	case *Selector:
		return single(x.X)
	case *Postfix: // what an option has
		return single(x.X)
	case *Unary:
		return (x.Op == Minus || x.Op == Plus) && single(x.X)
	case *Call:
		return len(x.Args) == 0 && single(x.Fn)
	}
	return false
}

// sqlTests parses what goes after `where` or `set`, until one of the words. The values have
// the operators of prec and those that bind more.
func (p *parser) sqlTests(in *Sql, s *SqlStmt, prec int, words ...string) (list []*Binary) {
	for !p.sqlEnds(words...) && !p.sqlMore() || compares(p.peek(1).Kind) { // or a column called as one of them
		if p.inner() {
			s.Inner = append(s.Inner, p.sqlInner(in)...)
			continue
		}
		if w := p.word(); (w == "exists" || w == "not") && (p.peek(1).Kind == LParen || w == "not" && p.peek(1).Kind == Name) {
			p.next()
			in.Lost = true
			continue
		}
		if s.Dynamic && p.k() == KwIf && !compares(p.peek(1).Kind) { // V does not ask for the braces around
			if p.peek(1).Kind == LBrace { // V takes it for one without a condition
				at := p.next()
				in := exprNode{Span{at.Pos, at.End}}
				x := &If{exprNode: in, Branches: []*IfBranch{{Span: in.Span, Cond: &BadExpr{exprNode: in}, Body: &Block{Span: in.Span}}}}
				s.Data = append(s.Data, &MapLit{exprNode: in, Keys: []Expr{x}, Vals: []Expr{&BadExpr{exprNode: in}}, Orm: true})
				continue
			}
			x := p.sqlFilter()
			at := exprNode{Span{int32(x.Pos()), int32(x.End())}}
			s.Data = append(s.Data, &MapLit{exprNode: at, Keys: []Expr{x}, Vals: []Expr{&BadExpr{exprNode: at}}, Orm: true})
			in.Lost = in.Lost || !Terms(x, nil, func(*Binary) {})
			continue
		}
		if p.k() == LBrace {
			if m, ok := p.mapLit().(*MapLit); ok {
				m.Orm = true
				s.Data = append(s.Data, m)
				for _, x := range m.Keys {
					in.Lost = in.Lost || !Terms(x, nil, func(*Binary) {})
				}
			}
			continue
		}
		if !p.isWord() || p.k() == KwOr || p.word() == "and" {
			switch p.next().Kind {
			case AndAnd, OrOr, KwOr, Name, Comma, LParen, RParen:
			default:
				in.Lost = true
			}
			continue
		}
		start := p.pos()
		x := p.sqlColumn()
		op := p.k()
		if w := p.word(); !compares(op) && w != "like" && w != "ilike" {
			if s.Dynamic && p.sqlEnds(words...) { // where filter
				s.Data = append(s.Data, x)
			} else {
				s.Columns = append(s.Columns, x)
				in.Lost = true
			}
			continue
		}
		at := p.next().Pos
		var y Expr
		if p.sqlEnds(words...) || p.k() == AndAnd || p.k() == OrOr || p.k() == Comma {
			y = p.missingExpr()
		} else if p.inner() {
			from := p.pos()
			s.Inner = append(s.Inner, p.sqlInner(in)...)
			y = &BadExpr{exprNode: exprNode{p.span(from)}}
		} else {
			y = p.sqlExpr(prec)
			if p.k() == DotDot { // a..c(), where the name after a. is not written yet
				p.next()
				r := &Range{Lo: y}
				if p.startsExpr() {
					r.Hi = p.sqlExpr(prec)
				}
				r.Span = p.span(int32(y.Pos()))
				y = r
			}
		}
		list = append(list, &Binary{exprNode{p.span(start)}, op, at, x, y})
	}
	return list
}

// sqlTerm returns x, something in the braces of a dynamic query, with what it is compared with or set to, if that has an operator
// that no other expression does.
func (p *parser) sqlTerm(x Expr) Expr {
	for found := false; !p.nl(); {
		op, last := p.k(), &x
		joins := op == AndAnd || op == OrOr
		switch w := p.word(); {
		case op == Assign || w == "like" || w == "ilike":
			for b, ok := x.(*Binary); ok && (b.Op == AndAnd || b.Op == OrOr); b, ok = (*last).(*Binary) {
				last = &b.Y
			}
			found = true
		case w == "and":
			op, joins = AndAnd, true
		case w == "or":
			op, joins = OrOr, true
		case !found || !joins:
			return x
		}
		at := p.next().Pos
		var y Expr
		if p.nl() || p.k() == Comma || p.k() == RBrace {
			y = p.missingExpr()
		} else if op == Assign { // set adult = age > 17
			y = p.expr(precCompare)
		} else {
			y = p.expr(precSum)
		}
		if joins {
			if compares(p.k()) { // y is only the column
				cmp := p.k()
				pos := p.next().Pos
				y = &Binary{exprNode{}, cmp, pos, y, p.expr(precSum)}
				y.(*Binary).Span = p.span(int32(y.(*Binary).X.Pos()))
			}
		}
		*last = &Binary{exprNode{p.span(int32((*last).Pos()))}, op, at, *last, y}
	}
	return x
}

// unparen is x without the parentheses around it.
func unparen(x Expr) Expr {
	for {
		q, ok := x.(*Paren)
		if !ok {
			return x
		}
		x = q.X
	}
}

// sqlFilter parses one of what the braces of a dynamic query have: a condition, or an `if` with more of them in its own.
func (p *parser) sqlFilter() Expr {
	if p.k() == KwIf && !compares(p.peek(1).Kind) {
		return p.ifExpr(false, p.sqlBranch)
	}
	var x Expr
	p.withHeader(strictHeader, func() { x = p.sqlTerm(p.expr(precLowest)) }) // an `or` without a block joins conditions
	return x
}

// sqlBranch parses what is in the braces of such an `if`.
func (p *parser) sqlBranch() *Block {
	b := &Block{}
	start := p.pos()
	if p.k() != LBrace {
		p.unexpected("`{`")
		b.Span = p.span(start)
		return b
	}
	p.next()
	p.within(func() {
		p.list(RBrace, func() {
			if p.k() == Comma {
				p.skip()
				return
			}
			x := p.sqlFilter()
			b.Stmts = append(b.Stmts, &ExprStmt{stmtNode{Span{int32(x.Pos()), int32(x.End())}}, x})
			p.got(Comma)
		})
	})
	b.Span = p.span(start)
	return b
}

func (p *parser) sqlValue() Expr { return p.sqlExpr(precLowest) }

// sqlExpr parses a value. Any `or` without a block joins conditions.
func (p *parser) sqlExpr(prec int) (x Expr) {
	p.withHeader(strictHeader, func() { x = p.expr(prec) })
	return x
}

// Terms calls test for each of the comparisons that a condition of a dynamic query is made of.
// in, if any, enters a branch of an `if`, and gives what leaves it. It reports whether V
// understands the condition: it does not know about `else`.
func Terms(x Expr, in func(*IfBranch) func(), test func(*Binary)) (ok bool) {
	switch x := x.(type) {
	case *Paren:
		return Terms(x.X, in, test)
	case *Binary:
		if x.Op == AndAnd || x.Op == OrOr {
			ok = Terms(x.X, in, test)
			return Terms(x.Y, in, test) && ok
		}
		test(x)
		return true
	case *If:
		ok = len(x.Branches) == 1
		for _, b := range x.Branches {
			out := func() {}
			if in != nil {
				out = in(b)
			}
			for _, s := range b.Body.Stmts {
				switch s := s.(type) {
				case *ExprStmt:
					ok = Terms(s.X, in, test) && ok
				case *AssignStmt: // of set, where V takes both signs
					if len(s.Lhs) == 1 && len(s.Rhs) == 1 {
						test(&Binary{X: s.Lhs[0], Op: s.Op, Y: s.Rhs[0]})
					}
				default:
					ok = false
				}
			}
			out()
		}
	}
	return ok
}
