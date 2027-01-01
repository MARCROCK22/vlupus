package sema

import (
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file is about what goes between the braces of a `dynamic` query, as in `where { name == n, if adult { age > 17 } }`. V only keeps the words
// there and never says what is wrong with them: what it does not understand it leaves out, or the query fails.

// filter is what is known of some of these braces.
type filter struct {
	table Type // nil where no query says of which one they are
	set   bool // they give values to columns
	apart bool // they are in a variable, outside of a query
	late  bool // they are the conditions of an update, which V does not look at before it writes C
}

// filtered reports what is wrong in the braces x.
func (c *checker) filtered(x *syntax.MapLit, f filter) {
	if c.info == nil || c.given != nil || c.raw != nil { // nothing else counts: all is muted in a query
		return
	}
	if len(x.Keys)+len(x.Spread) == 0 {
		if f.set {
			c.sqlError(x, "sql", "this changes nothing: say a column and its value, as in `set { name = 'a' }`")
		}
		return
	}
	for _, y := range x.Spread {
		c.sqlError(y, "sql", "V does not take `...` in a query")
	}
	src := c.unit.File.Src
	for i, k := range x.Keys {
		if i > 0 && noneMissing(x.Keys[i-1]) && !strings.Contains(src[x.Keys[i-1].End():k.Pos()], "\n") {
			continue // it is what goes after that `is`
		}
		if v := x.Vals[i]; !isA[*syntax.BadExpr](v) && !noneMissing(k) { // otherwise v is what goes after that `is`
			if isA[*syntax.Binary](bare(k)) && isA[*syntax.MapLit](v) {
				c.sqlError(k, "syntax", "an `if` is missing before this")
				continue
			}
			if isA[*syntax.Binary](bare(k)) || isA[*syntax.If](k) {
				c.sqlError(syntax.Span{P: int32(v.Pos()), E: int32(v.End())}, "syntax", "a comma is missing before this")
				c.filterTerm(v, f)
			} else {
				c.sqlError(k, "sql", "a query does not take `key: value`: "+f.example(c.text(k)))
				continue
			}
		} else if i > 0 && !hasComma(src[x.Keys[i-1].End():k.Pos()]) {
			c.sqlError(k, "syntax", "a comma is missing before this")
		}
		c.filterTerm(k, f)
	}
}

// hasComma reports whether there is a comma in src, apart from its comments.
func hasComma(src string) bool {
	for line := range strings.Lines(src) {
		if code, _, _ := strings.Cut(line, "//"); strings.Contains(code, ",") {
			return true
		}
	}
	return false
}

// example says how to write something about the column name.
func (f filter) example(name string) string {
	if f.set {
		return "write `" + name + " = ...`"
	}
	return "write a condition such as `" + name + " == ...`"
}

// filterTerm reports what is wrong with x, one of the things in the braces.
func (c *checker) filterTerm(x syntax.Expr, f filter) {
	switch x := x.(type) {
	case *syntax.Paren:
		c.filterTerm(x.X, f)
	case *syntax.BadExpr:
		c.sqlError(x, "syntax", "something is missing here")
	case *syntax.Binary:
		if x.Op == syntax.AndAnd || x.Op == syntax.OrOr {
			c.filterTerm(x.X, f)
			c.filterTerm(x.Y, f)
			return
		}
		c.filterTest(x, f)
	case *syntax.If:
		for i, b := range x.Branches {
			if b.Cond == nil || i > 0 {
				word := "if"
				if b.Cond == nil {
					word = "else"
				}
				c.sqlError(syntax.Span{P: b.P, E: b.P + int32(len(word))}, "sql", "V does not know `else` in a query: write another `if`")
				return
			}
			c.filterIf(b, f)
		}
	case *syntax.Ident:
		c.sqlError(x, "sql", "this says nothing of `"+x.Name+"`: "+f.example(x.Name))
	default:
		c.sqlError(x, "sql", "V does not read this in a query: "+f.example("name"))
	}
}

// filterIf reports what is wrong with the branch b of an `if` in the braces, which V only reads in part.
func (c *checker) filterIf(b *syntax.IfBranch, f filter) {
	scope := c.open(b)
	defer c.close(scope)
	word := syntax.Span{P: b.P, E: b.P + int32(len("if"))}
	g, guards := b.Cond.(*syntax.Guard)
	if missing(b.Cond) {
		c.sqlError(word, "syntax", "this `if` has no condition")
	} else if d := c.reads(func() { c.condition(b.Cond, "if") }); d.Msg != "" {
		c.sqlError(d.Span, d.Code, d.Msg)
	} else if !guards {
		c.filterCond(b.Cond, f)
	} else if !f.apart && !f.set {
		c.sqlError(g, "sql", "V does not know the variable of an `if` inside of a query: put all these conditions in a variable first, as in `where filter`")
	} else if call, ok := bare(g.X).(*syntax.Call); g.X != nil && !isPath(g.X) && !(ok && len(call.Args) == 0) {
		c.sqlError(g.X, "sql", "V only reads a variable, a field or a function without arguments here: put the value in a variable first")
	}
	if b.Body == nil || len(b.Body.Stmts) == 0 {
		if !missing(b.Cond) {
			c.sqlError(word, "syntax", "this `if` has no condition for the query: write it between braces, as in `if asked { id == 1 }`")
		}
		return
	}
	for i, s := range b.Body.Stmts {
		e, ok := s.(*syntax.ExprStmt)
		if !ok {
			continue
		}
		if i > 0 {
			c.sqlError(e, "syntax", "V only reads one condition in an `if` here: join them with `&&`")
			return
		}
		c.filterTerm(e.X, f)
		if rest := c.unit.File.Src[e.End():b.Body.End()]; len(b.Body.Stmts) == 1 && strings.HasPrefix(strings.TrimLeft(rest, " \t"), ",") {
			at := e.End() + strings.IndexByte(rest, ',')
			c.sqlError(syntax.Span{P: int32(at), E: int32(at) + 1}, "syntax", "V does not read a comma in an `if` here")
		}
	}
}

const ignoresNot = "V does not read `!` in a query, and does not tell: it takes what follows as it is"

// filterCond reports what V does not read in the condition x of such an `if`, or in that of a value: it only knows how to compare two things.
func (c *checker) filterCond(x syntax.Expr, f filter) {
	const first = ": put what it gives in a variable first"
	at, why := syntax.Node(nil), ""
	syntax.Walk(x, func(n syntax.Node) bool {
		if at != nil {
			return false
		}
		switch n := n.(type) {
		case *syntax.Paren:
			if b, ok := bare(n).(*syntax.Binary); ok && compares(b.Op) {
				at, why = n, "V does not read these `()` in a query: leave them out"
			}
		case *syntax.Unary:
			if n.Op == syntax.Not && f.apart { // otherwise this is said already
				at, why = n, ignoresNot
			}
		case *syntax.Binary:
			switch {
			case n.Op == syntax.AndAnd || n.Op == syntax.OrOr:
				at, why = n, "V does not read `"+n.Op.String()+"` in this condition"+first
			case n.Op == syntax.KwIn || n.Op == syntax.NotIn || n.Op == syntax.KwIs || n.Op == syntax.NotIs:
				at, why = n, "V does not read `"+n.Op.String()+"` in this condition"+first
			case isNone(bare(n.Y)) || isNone(bare(n.X)):
				at, why = n, "V does not compare with `none` in this condition"+first
			}
		}
		return true
	})
	if at != nil {
		c.sqlError(at, "sql", why)
		return
	}
	if b, ok := bare(x).(*syntax.Binary); ok && compares(b.Op) {
		if !c.filterValue(b.X, f) {
			c.filterValue(b.Y, f)
		}
		return
	}
	c.filterValue(x, f)
}

// compares reports whether op compares two values.
func compares(op syntax.Kind) bool {
	switch op {
	case syntax.Eq, syntax.Ne, syntax.Lt, syntax.Le, syntax.Gt, syntax.Ge:
		return true
	}
	return false
}

// filterValue reports whether V does not know how to read the value x in the braces, and says so.
func (c *checker) filterValue(x syntax.Expr, f filter) bool {
	if c.odd(x) || c.opensInside(x) || c.splits(x, f) {
		return true
	}
	at, why := syntax.Node(nil), ""
	syntax.Walk(x, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.StringLit:
			return false
		case *syntax.Binary:
			switch n.Op {
			case syntax.Shl, syntax.Shr, syntax.UShr, syntax.Amp, syntax.Pipe, syntax.Caret:
				at, why = n, "V does not read `"+n.Op.String()+"` in a query, and does not tell: put what this gives in a variable first"
			case syntax.AndAnd, syntax.OrOr:
				at, why = n, "V does not read `"+n.Op.String()+"` in the value of a column: put it in a variable first"
			}
		case *syntax.Unary:
			switch {
			case n.Op == syntax.Minus && !isA[*syntax.Lit](bare(n.X)) || n.Op == syntax.Star:
				at, why = n, "V does not know how to read this in a query: put the value in a variable first"
			case n.Op == syntax.Not && f.apart || n.Op == syntax.Tilde: // otherwise the first one is said already
				at, why = n, strings.Replace(ignoresNot, "!", n.Op.String(), 1)
			}
		case *syntax.OrExpr:
			at, why = n, "V does not read an `or` here: put what it gives in a variable first"
		}
		return at == nil
	})
	for y := bare(x); at == nil; y = bare(y) { // within anything else V writes the value as it is
		call, ok := y.(*syntax.Call)
		if !ok || len(call.Args) == 0 {
			break
		}
		if !c.isTypeExpr(call.Fn) {
			at, why = call, "V does not read a function with arguments here: put what it gives in a variable first"
		}
		y = call.Args[0].X
	}
	if at != nil {
		c.sqlError(at, "sql", why)
	}
	return at != nil
}

// splits reports the first string of x where V finds a word that it looks for.
func (c *checker) splits(x syntax.Expr, f filter) bool {
	done := false
	syntax.Walk(x, func(n syntax.Node) bool {
		s, ok := n.(*syntax.StringLit)
		if !ok || done {
			return !done
		}
		words, depth := strings.Split(s.Span.Text(c.unit.File.Src), " "), 0
		for i := 1; i < len(words)-1 && !done; i++ { // the first and the last ones have the quotes
			switch words[i] {
			case "and", "or", ",", "&&", "||":
				done = true
			case "(", "[", "{":
				depth++
			case ")", "]", "}":
				depth = max(depth-1, 0)
			case "like", "ilike":
				done = f.apart
			case "==", "!=", "<", ">", "<=", ">=", "in", "!in", "is", "!is", "=":
				if !f.apart && !f.set && !f.late { // what follows it has to be a value
					done = i+1 < len(words)-1 && couldBeName(words[i+1])
				}
			}
		}
		done = done || f.set && depth > 0
		if done {
			c.sqlError(s, "sql", "V also looks for its own words in the strings of a query: put this text in a variable first")
		}
		return !done
	})
	return done
}

// takesWords reports the first string of x with what compares a word that is no column of the table with something: V looks for one there when the
// braces are in a variable.
func (c *checker) takesWords(x syntax.Expr, table Type) {
	done := false
	syntax.Walk(x, func(n syntax.Node) bool {
		if s, ok := n.(*syntax.StringLit); ok && !done {
			words := strings.Split(s.Span.Text(c.unit.File.Src), " ")
			for i := 2; i < len(words)-1 && !done; i++ {
				switch words[i] {
				case "==", "!=", "<", ">", "<=", ">=", "in", "!in", "is", "!is", "=":
					if done = couldBeName(words[i-1]) && !c.lists(table, words[i-1]); done {
						c.sqlError(s, "sql", "V also looks for its own words in the strings of a query: put this text in a variable first")
					}
				}
			}
		}
		return !done
	})
}

// couldBeName reports whether s is written as a name.
func couldBeName(s string) bool {
	return s != "" && !isDigit(s[0]) && !strings.ContainsFunc(s, func(r rune) bool { return r > 127 || !isWord(byte(r)) })
}

// noneMissing reports whether x is an `is` with no type after it.
func noneMissing(x syntax.Expr) bool {
	b, ok := x.(*syntax.Binary)
	return ok && (b.Op == syntax.KwIs || b.Op == syntax.NotIs) && isA[*syntax.BadExpr](b.Y)
}

// missing reports whether nothing is written for the condition x.
func missing(x syntax.Expr) bool {
	m, isMap := x.(*syntax.MapLit)
	return isA[*syntax.BadExpr](x) || isMap && m != nil
}

// filterTest reports what is wrong with b, which compares a column with something or gives it a value.
func (c *checker) filterTest(b *syntax.Binary, f filter) {
	if isA[*syntax.BadExpr](b.X) {
		c.sqlError(b.X, "syntax", "a column is missing here")
		return
	}
	op := b.Op.String()
	if b.Op == syntax.Name && b.X.End() <= b.Y.Pos() {
		op = strings.ToLower(strings.TrimSpace(c.unit.File.Src[b.X.End():b.Y.Pos()]))
	}
	if noneMissing(b) {
		c.sqlError(b, "sql", "only `none` can follow `"+op+"` in a query: use `==` or `!=` for the others")
		return
	}
	if isA[*syntax.BadExpr](b.Y) {
		what := "what to compare `" + c.text(b.X) + "` with"
		if f.set || b.Op == syntax.Assign {
			what = "the value of `" + c.text(b.X) + "`"
		}
		c.sqlError(b.Y, "syntax", what+" is missing here")
		return
	}
	switch b.Op {
	case syntax.Assign, syntax.Eq:
	case syntax.Ne, syntax.Lt, syntax.Le, syntax.Gt, syntax.Ge, syntax.KwIn, syntax.NotIn, syntax.KwIs, syntax.NotIs, syntax.Name:
		if f.set {
			c.sqlError(b, "sql", "`"+op+"` gives no value to a column: "+f.example(c.text(b.X)))
			return
		}
	default:
		c.sqlError(b, "sql", "V does not read this in a query: "+f.example("name"))
		return
	}
	if first, ok := b.X.(*syntax.Binary); ok && compares(first.Op) {
		c.sqlError(b, "sql", "V takes all that follows `"+c.text(first.X)+" "+first.Op.String()+"` for the value: write one comparison alone")
		return
	} else if !isPath(b.X) {
		c.sqlError(b.X, "sql", "the column goes first, and then what it is compared with")
		return
	} else if x, ok := b.X.(*syntax.Selector); ok && f.table != nil {
		c.owns(x, []Type{f.table})
	}
	var m Member
	if x, ok := b.X.(*syntax.Ident); ok && f.table != nil {
		m = c.columnOf(f.table, Plain(x.Name))
	}
	switch b.Op {
	case syntax.KwIs, syntax.NotIs:
		if !isNothing(b.Y) {
			c.sqlError(b.Y, "sql", "only `none` can follow `"+op+"` in a query: use `==` or `!=` for the others")
		}
		return
	case syntax.KwIn, syntax.NotIn:
		if isA[*syntax.ArrayLit](bare(b.Y)) {
			c.sqlError(b.Y, "sql", "V only takes a variable with a list here: put these in one first")
			return
		} else if !isPath(bare(b.Y)) && (f.apart || f.late) {
			c.sqlError(b.Y, "sql", "V only takes a variable with a list here: put this one in a variable first")
			return
		}
	case syntax.Name:
		if f.apart {
			c.sqlError(b, "sql", "V only takes `"+op+"` inside of the query: write this condition there")
		} else if f.table != nil {
			c.looksLike(b, op, f.table)
		}
		return
	}
	if pick := c.pickOf(b.Y, f.set || f.apart || f.late); pick != nil {
		if c.filterPick(pick, f) {
			return
		}
	} else if c.filterValue(b.Y, f) {
		return
	}
	if d := c.reads(func() { c.value(b.Y, c.short(b.Y, m.Type)) }); d.Msg != "" {
		name := d.Span.Text(c.unit.File.Src)
		if d.Code == "undefined" && (c.text(b.X) == name || f.table != nil && c.columnOf(f.table, Plain(name)).Obj != nil) {
			d.Msg = "V does not read the column `" + name + "` here: only a variable or a value that is written"
		}
		c.sqlError(d.Span, d.Code, d.Msg)
		return
	}
	if id := leading(b.Y); id != nil && !f.apart && !f.set && !f.late {
		if o, _ := c.local(Plain(id.Name)); o == nil {
			c.sqlError(id, "sql", "V only looks for variables here, and `"+id.Name+"` is none: give its value to one first")
			return
		}
	}
	if f.table == nil {
		return
	}
	if !f.set {
		if !f.late {
			c.comparesInside(b.Y, f.table, false)
		}
		c.comparesRow(b, f.table, f.late)
		return
	}
	c.fitsColumn(b, m)
}

// filterPick reports whether a branch of x, an `if` that gives a value in the braces, has one that V does not know how to read.
func (c *checker) filterPick(x *syntax.If, f filter) bool {
	if x.Comptime {
		c.sqlError(x, "sql", "V does not know how to read this in a query: put the value in a variable first")
		return true
	}
	for _, b := range x.Branches {
		if b.Cond != nil && !missing(b.Cond) {
			c.filterCond(b.Cond, f)
		}
		if b.Body == nil || len(b.Body.Stmts) == 0 {
			continue
		}
		s, ok := b.Body.Stmts[len(b.Body.Stmts)-1].(*syntax.ExprStmt)
		if !ok {
			continue
		}
		if in, ok := bare(s.X).(*syntax.If); ok && c.filterPick(in, f) || !ok && c.filterValue(s.X, f) {
			return true
		}
	}
	return false
}

// pickOf returns the `if` that gives the value x in the braces, nil if there is none. V reads it where anything can go, and otherwise in
// parentheses or in a cast. direct tells that it does here.
func (c *checker) pickOf(x syntax.Expr, direct bool) *syntax.If {
	for {
		switch y := x.(type) {
		case *syntax.If:
			if direct {
				return y
			}
			return nil
		case *syntax.Paren:
			x = y.X
		case *syntax.Call:
			if len(y.Args) != 1 || !c.isTypeExpr(y.Fn) {
				return nil
			}
			x = y.Args[0].X
		default:
			return nil
		}
		direct = true
	}
}

// fitsColumn reports the value that b gives to the column m, if it is none that it can have.
func (c *checker) fitsColumn(b *syntax.Binary, m Member) {
	if m.Obj == nil {
		return
	}
	t := c.typeQuietly(b.Y)
	if _, wrapped := unwrap(m.Type); !wrapped && (isNothing(b.Y) || isNull(b.Y)) {
		c.sqlError(b.Y, "mismatch", "the column `"+m.Name+"` is a `"+c.fmt(m.Type)+"`, which always has a value: only one of type `?"+c.fmt(m.Type)+"` can have none")
	} else if !c.compound(m.Type) && !c.noOption(b.Y, m.Type) {
		c.noColumn(b.Y, t, m.Type)
	}
}

// takesForColumns reports what the conditions of each `if` in x compare, if it is no column of the table: V takes it for one when the
// braces are in a variable.
func (c *checker) takesForColumns(x syntax.Expr, table Type) {
	syntax.Walk(x, func(n syntax.Node) bool {
		if t, ok := n.(*syntax.Binary); ok && compares(t.Op) {
			c.comparesInside(t.Y, table, true)
			return false
		}
		b, ok := n.(*syntax.IfBranch)
		if !ok || b.Cond == nil {
			return true
		}
		syntax.Walk(b.Cond, func(n syntax.Node) bool {
			if t, ok := n.(*syntax.Binary); ok && compares(t.Op) {
				if name := lastWord(t.X); name != "" && !c.lists(table, name) {
					c.sqlError(t.X, "sql", "V takes `"+name+"` for a column here: write these conditions in the query, or put what this gives in a variable first, as in `asked := "+c.text(t)+"`")
				}
				return false
			}
			return true
		})
		return true
	})
}

// lastWord is the name or the number that x ends with, "" if it ends with something else.
func lastWord(x syntax.Expr) string {
	switch x := x.(type) {
	case *syntax.Ident:
		return Plain(x.Name)
	case *syntax.Selector:
		return Plain(x.Sel.Name)
	case *syntax.Lit:
		if x.Kind == syntax.Number {
			return x.Text
		}
	case *syntax.Binary:
		return lastWord(x.Y)
	}
	return ""
}

// notFilter reports the variable x, which a dynamic query takes the conditions or the values from, if it has none.
func (c *checker) notFilter(x *syntax.Ident) {
	if d := c.reads(func() { c.value(x, nil) }); d.Msg != "" {
		c.sqlError(d.Span, d.Code, d.Msg)
		return
	}
	t, data := c.typeQuietly(x), c.library("orm", "QueryData")
	if known(t) && data != nil && !identical(deref(t), data) {
		c.sqlError(x, "mismatch", "`"+x.Name+"` is a `"+c.fmt(settle(t))+"`, and not conditions such as `{ name == n }`")
	}
}
