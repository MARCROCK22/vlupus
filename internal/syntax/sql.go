package syntax

import "slices"

// sql parses `sql db { ... }`. The cursor is at the word.
func (p *parser) sql() Expr {
	start := p.next().Pos
	s := &Sql{}
	p.withHeader(strictHeader, func() { s.DB = p.expr(precLowest) })
	from := p.i
	s.Body, s.Blocks = p.skipBraces(nil)
	s.Span = p.span(start)
	if p.i == from {
		return s
	}
	in := p.toks[from+1 : p.i]
	for _, t := range in {
		if t.Kind == Amp {
			p.errorAt(t.Pos, t.End, "in `sql` the conditions are joined with `&&`")
		}
	}
	// V only keeps the words, and looks among them for what it knows. So nothing in there is
	// an error of syntax, and what cannot be understood is left out. The end is that of the
	// braces, whatever is open inside of them.
	end := Token{Pos: s.Body.E, End: s.Body.E, Kind: EOF, NL: true}
	if n := len(in); n > 0 && in[n-1].Kind == RBrace && in[n-1].End == s.Body.E {
		in, end.Pos, end.End = in[:n-1], s.Body.E-1, s.Body.E-1
	}
	q := &parser{src: p.src, toks: append(slices.Clone(in), end), depth: p.depth, translated: p.translated}
	for q.k() != EOF {
		if st := q.sqlStmt(); st != nil {
			s.Stmts = append(s.Stmts, st)
		} else {
			q.next()
		}
	}
	p.types = p.types || q.types
	return s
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

// sqlStmt parses a statement of a `sql` block, nil if none begins here.
func (p *parser) sqlStmt() *SqlStmt {
	if !p.sqlEnds() {
		return nil
	}
	start := p.pos()
	s := &SqlStmt{}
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
			s.Sets = p.sqlTests(s, precLowest, "where")
		}
		p.sqlTail(s)
	case "select":
		p.sqlColumns(s)
		fallthrough
	default:
		if p.word() == "from" {
			p.next()
			s.Table = p.sqlTable()
		}
		p.sqlTail(s)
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
func (p *parser) sqlColumns(s *SqlStmt) {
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
		} else {
			p.next()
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
func (p *parser) sqlTail(s *SqlStmt) {
	for !p.sqlEnds() {
		switch p.text(p.next()) {
		case "join":
			if t := p.sqlTable(); t != nil {
				s.Joined = append(s.Joined, t)
			}
		case "on": // Person.city == City.id
			for !p.sqlEnds("join", "inner", "left", "right", "full", "where", "order", "limit", "offset") {
				if p.isWord() {
					s.Columns = append(s.Columns, p.sqlColumn())
				} else {
					p.next()
				}
			}
		case "where":
			s.Tests = append(s.Tests, p.sqlTests(s, precSum, "order", "limit", "offset")...)
		case "by":
			if p.isWord() && (!p.sqlEnds("where", "limit", "offset") || p.sqlLast("asc", "desc")) { // or a column called limit
				s.By = append(s.By, p.sqlColumn())
			}
		case "limit", "offset":
			if !p.sqlEnds("where", "order", "limit", "offset") {
				s.Values = append(s.Values, p.sqlValue())
			} else if p.isWord() && !p.sqlEnds() && p.sqlLast() { // a variable called limit
				s.Values = append(s.Values, p.ident())
			}
		}
	}
}

// sqlTests parses what goes after `where` or `set`, until one of the words. The values have
// the operators of prec and those that bind more.
func (p *parser) sqlTests(s *SqlStmt, prec int, words ...string) (list []*Binary) {
	for !p.sqlEnds(words...) || compares(p.peek(1).Kind) { // or a column called as one of them
		if p.k() == LBrace {
			if m, ok := p.mapLit().(*MapLit); ok {
				m.Orm = true
				s.Data = append(s.Data, m)
			}
			continue
		}
		if !p.isWord() || p.k() == KwOr || p.word() == "and" {
			p.next()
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
			}
			continue
		}
		at := p.next().Pos
		var y Expr
		if p.sqlEnds(words...) || p.k() == AndAnd || p.k() == OrOr || p.k() == Comma {
			y = p.missingExpr()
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

func (p *parser) sqlValue() Expr { return p.sqlExpr(precLowest) }

// sqlExpr parses a value. Any `or` without a block joins conditions.
func (p *parser) sqlExpr(prec int) (x Expr) {
	p.withHeader(strictHeader, func() { x = p.expr(prec) })
	return x
}

// Terms calls test for each of the comparisons that a condition of a dynamic query is made of.
// in, if any, enters a branch of an `if`, and gives what leaves it.
func Terms(x Expr, in func(*IfBranch) func(), test func(*Binary)) {
	switch x := x.(type) {
	case *Paren:
		Terms(x.X, in, test)
	case *Binary:
		if x.Op == AndAnd || x.Op == OrOr {
			Terms(x.X, in, test)
			Terms(x.Y, in, test)
		} else {
			test(x)
		}
	case *If:
		for _, b := range x.Branches {
			out := func() {}
			if in != nil {
				out = in(b)
			}
			for _, s := range b.Body.Stmts {
				switch s := s.(type) {
				case *ExprStmt:
					Terms(s.X, in, test)
				case *AssignStmt: // of set, where V takes both signs
					if len(s.Lhs) == 1 && len(s.Rhs) == 1 {
						test(&Binary{X: s.Lhs[0], Op: s.Op, Y: s.Rhs[0]})
					}
				}
			}
			out()
		}
	}
}
