package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file is about what V asks of the queries of a block of sql, and of the structs that are its tables.

// tableRules reports what the struct t, which x names as a table, has that V cannot keep in one.
func (c *checker) tableRules(x syntax.Expr, t Type) {
	n, _ := c.under(t).(*Named)
	if n == nil {
		return
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != StructObj || o.Lang != "" {
		return
	}
	if why := c.noTable(n, o); why != "" {
		c.sqlError(x, "sql", "`"+c.fmt(t)+"` cannot be a table: "+why)
	}
}

// lacksTypes reports x, the table of a query, if it is a generic struct without what its types are: V finds out nothing about its
// columns, and stops in the code of the ORM.
func (c *checker) lacksTypes(x syntax.Expr, t Type) {
	n, _ := t.(*Named)
	if n == nil || len(n.Args) > 0 || isA[*syntax.Index](x) {
		return
	}
	if o := c.w.decl(c.pkg, n); o != nil && !o.Unsure && o.Kind == StructObj && len(o.TypeParams()) > 0 {
		c.sqlError(x, "type-arguments", "`"+c.text(x)+"` is generic: say which one it is, as in `"+c.text(x)+"[int]`")
	}
}

// stmtRules reports what V does not take in the statement s about some tables, and what it takes and never works. of is the type of the first column
// that it names.
func (c *checker) stmtRules(s *syntax.SqlStmt, b *sqlBlock, tables []Type, of Type) {
	if (s.Verb == "select" || s.Verb == "delete") && s.Table != nil && s.Bare != nil {
		c.sqlError(*s.Bare, "sql", "a `where` has to compare a column with something, as in `where id == 1`")
	}
	if b.lost {
		return
	}
	for i, x := range append([]syntax.Expr{s.Table}, s.Joined...) {
		if x != nil {
			c.tableRules(x, tables[i])
		}
		if i == 0 && x != nil && s.Verb != "upsert" {
			c.lacksTypes(x, tables[i])
		}
	}
	if u, _ := unwrap(of); (s.Gives == "sum" || s.Gives == "avg") && known(u) && !isNumber(c.under(u)) {
		c.sqlError(s.Columns[0], "operand", "`"+s.Gives+"` needs a column of numbers, and this is a `"+c.fmt(of)+"`")
	}
	for _, x := range s.Columns {
		if !b.full && s.Table != nil && x.Pos() < s.Table.Pos() {
			c.chosen(x, tables)
		} else {
			c.selected(x, tables)
		}
	}
	for i, x := range s.Joined {
		if sameTable(tables[0], tables[i+1]) {
			c.sqlError(x, "sql", "V gives no other name to a table, so one cannot be joined with itself: the query always fails")
		} else if slices.ContainsFunc(tables[1:i+1], func(t Type) bool { return sameTable(t, tables[i+1]) }) {
			c.sqlError(x, "sql", "V gives no other name to a table, so one cannot be joined twice: the query always fails")
		}
	}
	c.oneFilter(s)
	rows := c.bulk(s, tables[0])
	for _, set := range s.Sets {
		if c.chosen(set.X, tables); !rows {
			c.sets(set, tables[0])
		}
	}
	for _, x := range s.Values {
		before := strings.TrimRight(c.unit.File.Src[:x.Pos()], " \t\r\n")
		for _, word := range []string{"limit", "offset"} {
			if strings.HasSuffix(before, word) {
				c.cuts(x, word)
			}
		}
	}
	for _, t := range s.Tests {
		if !s.Dynamic && !rows {
			c.comparesWith(t, tables[0], b.looks(t))
		}
		c.comparesRow(t, tables[0], s.Verb == "update" && !s.Dynamic)
	}
}

// oneFilter reports what a dynamic query has beside the braces with its conditions: V only reads one pair of them, and panics with more.
func (c *checker) oneFilter(s *syntax.SqlStmt) {
	if !s.Dynamic {
		return
	}
	src := c.unit.File.Src
	for _, part := range [][]syntax.Expr{s.Data[:s.InSet], s.Data[s.InSet:]} {
		found := false
		for _, x := range part {
			if isA[*syntax.MapLit](x) && src[x.Pos()] != '{' { // an `if` without them
				continue
			}
			if strings.HasSuffix(strings.TrimRight(src[:x.Pos()], " \t\r\n"), "(") {
				c.sqlError(x, "sql", "V does not read these `()` in a query: leave them out")
			} else if found || len(s.Tests) > 0 && s.Table != nil && len(s.Data) > s.InSet && x == s.Data[s.InSet] && s.Tests[0].Pos() < x.Pos() {
				c.sqlError(x, "sql", "V only reads one pair of braces here: put all the conditions in it")
			}
			found = true
		}
	}
}

// selected reports the column x if none of the tables has it, for the query fails then.
func (c *checker) selected(x syntax.Expr, tables []Type) {
	switch x := x.(type) {
	case *syntax.Ident:
		for _, t := range tables {
			if !c.lacks(t, Plain(x.Name)) {
				return
			}
		}
		c.notColumn(x, tables[0])
	case *syntax.Selector:
		c.owns(x, tables)
	}
}

// chosen reports the column x, which a query gives or changes, if it is none that V finds then: it only looks for the name alone, in the first table.
func (c *checker) chosen(x syntax.Expr, tables []Type) {
	first := tables[0]
	switch x := x.(type) {
	case *syntax.Ident:
		name := Plain(x.Name)
		if !c.lacks(first, name) {
			return
		}
		for _, t := range tables[1:] {
			if !c.lacks(t, name) {
				c.sqlError(x, "sql", "a query that joins tables only gives the columns of the first one, `"+c.fmt(first)+"`")
				return
			}
		}
		c.notColumn(x, first)
	case *syntax.Selector:
		switch t := c.owns(x, tables); {
		case t == nil || c.lacks(t, Plain(x.Sel.Name)):
		case t == first:
			c.sqlError(x, "sql", "V only takes the name of the column here: write `"+x.Sel.Name+"`")
		default:
			c.sqlError(x, "sql", "a query that joins tables only gives the columns of the first one, `"+c.fmt(first)+"`")
		}
	}
}

// sameTable reports whether a and b are the same struct.
func sameTable(a, b Type) bool {
	x, _ := a.(*Named)
	y, _ := b.(*Named)
	return x != nil && y != nil && x.Name == y.Name && x.Mod == y.Mod
}

// owns returns the one of the tables that the column x is of, and reports the column if it is of none. It is nil too if x names what the
// first table embeds, or a field that a `$for` gives.
func (c *checker) owns(x *syntax.Selector, tables []Type) Type {
	q, ok := x.X.(*syntax.Ident)
	if !ok || x.Sel.Name == "" {
		return nil
	}
	if t := c.among(tables, q); t != nil {
		if c.lacks(t, Plain(x.Sel.Name)) {
			c.notColumn(x.Sel, t)
		}
		return t
	}
	if in, f := c.member(tables[0], Plain(q.Name)); f == unsure {
		return nil
	} else if f == present && in.Obj != nil && !in.Method {
		if in.Obj.Kind == FieldObj {
			c.sqlError(x.Sel, "sql", "`"+q.Name+"` is a column, and a query cannot name what is inside of one")
		}
		return nil
	}
	if v, _ := c.local(Plain(q.Name)); v != nil && c.dataOf(q) != "" {
		return nil
	}
	c.sqlError(q, "sql", "the query is not about a table `"+q.Name+"`: a column goes alone, or after the name of one of its tables")
	return nil
}

// bulk reports whether s updates a row for each of those of a list, as in `update User set name = rows.name where id == rows.id`. It reports what
// looks like one of these and V does not take.
func (c *checker) bulk(s *syntax.SqlStmt, table Type) bool {
	of := func(b *syntax.Binary) (list *Object, field string) {
		x, ok := b.Y.(*syntax.Selector)
		if !ok {
			return nil, ""
		}
		if o := c.variable(x.X); o != nil && isA[*Array](c.under(o.Type)) {
			if row := elemOf(c.under(o.Type)); c.columnOf(row, Plain(x.Sel.Name)).Obj != nil {
				return o, x.Sel.Name
			}
		}
		return nil, ""
	}
	var rows *Object
	var at syntax.Expr
	for _, b := range s.Sets {
		if o, _ := of(b); o != nil && rows == nil {
			rows, at = o, b.Y
		}
	}
	if rows == nil {
		return false
	}
	row := elemOf(c.under(rows.Type))
	same := func(b *syntax.Binary) bool {
		x, ok := b.X.(*syntax.Ident)
		o, field := of(b)
		return ok && o == rows && field == x.Name
	}
	n, _ := c.under(table).(*Named)
	r, _ := c.under(deref(row)).(*Named)
	switch {
	case isA[*Pointer](c.under(row)):
		c.sqlError(at, "mismatch", "only a list of the rows themselves can be written at once, and `"+rows.Name+"` holds references to them")
	case n != nil && (r == nil || r.Name != n.Name):
		c.sqlError(at, "mismatch", "`"+rows.Name+"` is a `"+c.fmt(settle(rows.Type))+"`, and holds no row of `"+c.fmt(table)+"`")
	case len(s.Tests) != 1 || s.Tests[0].Op != syntax.Eq || !same(s.Tests[0]):
		c.sqlError(at, "sql", "to write all the rows of `"+rows.Name+"`, the condition has to be one alone that says which is each, as `where id == "+rows.Name+".id`")
	default:
		for _, b := range s.Sets {
			if !same(b) {
				c.sqlError(b, "sql", "an update from the rows of `"+rows.Name+"` can only copy their columns, as in `name = "+rows.Name+".name`")
			}
		}
	}
	return true
}

// sets reports the value of one of the columns that an update writes, if V cannot read it.
func (c *checker) sets(b *syntax.Binary, table Type) {
	x, ok := b.X.(*syntax.Ident)
	if !ok {
		return
	}
	m := c.columnOf(table, Plain(x.Name))
	if m.Obj == nil {
		return
	}
	if m.Obj.HasAttr("immutable") || m.Obj.HasAttr("sql_insert_only") {
		c.sqlError(x, "immutable", "`"+x.Name+"` only gets a value when the row is inserted, for it is `@[immutable]`")
	} else if m.Obj.HasAttr("fkey") {
		c.sqlError(x, "sql", "`"+x.Name+"` is no column of `"+c.fmt(table)+"`: what it holds is in a table of its own, and has to be updated there")
	}
	if d := c.reads(func() { c.computed(b.Y, &m, c.short(b.Y, m.Type)) }); d.Msg != "" {
		if name := d.Span.Text(c.unit.File.Src); d.Code == "undefined" && c.columnOf(table, Plain(name)).Obj != nil {
			d.Msg = "V does not read the column `" + name + "` here: only the one that gets the value"
		}
		c.sqlError(d.Span, d.Code, d.Msg)
		return
	}
	if c.odd(b.Y) {
		return
	}
	if n, ok := bare(b.Y).(*syntax.Unary); ok && n.Op == syntax.Minus && !isA[*syntax.Lit](bare(n.X)) {
		c.sqlError(n, "sql", "V does not know how to read this in a query: put the value in a variable first")
		return
	}
	if sum, ok := bare(b.Y).(*syntax.Binary); ok {
		of, _ := unwrap(m.Type)
		if id, ok := leftmost(sum).(*syntax.Ident); ok && id.Name == x.Name && c.under(of) == String {
			c.sqlError(sum, "sql", "a database does not join texts with `"+sum.Op.String()+"`, which is for its numbers: read the row, and give the column the whole text")
			return
		}
	}
	t := c.typeQuietly(b.Y)
	if known(t) && !c.compound(m.Type) && c.compound(t) {
		c.sqlError(b.Y, "mismatch", "a column can only hold a number, a text, a `bool`, an enum or a `time.Time`, not a `"+c.fmt(settle(t))+"`")
		return
	}
	if _, wrapped := unwrap(m.Type); !wrapped && (isNothing(b.Y) || isNull(b.Y)) {
		c.sqlError(b.Y, "mismatch", "the column `"+x.Name+"` is a `"+c.fmt(m.Type)+"`, which always has a value: only one of type `?"+c.fmt(m.Type)+"` can have none")
		return
	}
	if !c.opensInside(b.Y) && !c.noOption(b.Y, m.Type) {
		c.noColumn(b.Y, t, m.Type)
	}
}

const notOpened = "V does not take a function that can fail in a query: put what it gives in a variable first"

// opensInside reports the first call in the value x of a query that is followed by a `!`, or by a `?` and something else: V does not open what it gives.
func (c *checker) opensInside(x syntax.Expr) bool {
	var at syntax.Expr
	syntax.Walk(x, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Postfix:
			if (n.Op == syntax.Not || n.Op == syntax.Question && bare(x) != syntax.Expr(n)) && calls(n.X) && !c.callsVariable(n.X) {
				at = n
			}
		case *syntax.Call:
			return at == nil && c.isTypeExpr(n.Fn)
		case *syntax.If, *syntax.StringLit:
			return false
		}
		return at == nil
	})
	if at != nil {
		c.sqlError(at, "sql", notOpened)
	}
	return at != nil
}

// noOption reports what the value x of a query has that V does not make an option of, for a column of type column that is one: an element of a list, or
// the value of an `if`.
func (c *checker) noOption(x syntax.Expr, column Type) bool {
	if !isOption(column) {
		return false
	}
	switch y := bare(x).(type) {
	case *syntax.Index:
		if len(y.Args) == 1 && isA[*Array](c.under(c.typeQuietly(y.X))) {
			c.sqlError(y, "sql", "V does not take an element of a list for a column that may have no value: put it in a variable first")
			return true
		}
	case *syntax.Binary:
		return c.noOption(y.X, column) || c.noOption(y.Y, column)
	case *syntax.OrExpr:
		return c.noOption(y.X, column)
	case *syntax.If:
		for _, b := range y.Branches {
			if b.Body == nil {
				continue
			}
			s, ok := last(b.Body).(*syntax.ExprStmt)
			if !ok {
				continue
			} else if c.noOption(s.X, column) {
				return true
			} else if t := c.typeQuietly(s.X); known(t) && t != None && !isOption(c.option(t)) {
				c.sqlError(s.X, "sql", "V does not make an option of what an `if` gives, and this column is a `"+c.fmt(column)+"`: put it in a variable first")
				return true
			}
		}
	}
	return false
}

// noColumn reports the value x of a query, of type t, if it is none that fits in a column of type column.
func (c *checker) noColumn(x syntax.Expr, t, column Type) {
	t, wrapped := unwrap(t)
	of, _ := unwrap(column)
	if !known(t) || !known(of) {
		return
	}
	if p, ok := c.under(t).(*Pointer); ok && (c.enumOf(p.Elem) != nil || isA[*Basic](c.under(p.Elem))) {
		t = p.Elem // V follows it
	}
	u := c.under(t)
	b, _ := u.(*Basic)
	switch {
	case isA[*Fn](u) || isAddress(u) && !isNull(x) || u == Rune || u == Char || u == Uint || u == Usize || u == Isize || u == I32 || b != nil && (b.ofWidth() || b.bits > 64):
		c.sqlError(x, "mismatch", "a column can only hold a number, a text, a `bool`, an enum or a `time.Time`, not a `"+c.fmt(settle(t))+"`")
	case c.enumOf(of) != nil && !isEnumVal(bare(x)) && (wrapped || c.enumOf(t) == nil && !isNumber(u)):
		c.sqlError(x, "mismatch", "the column is a `"+c.fmt(of)+"`, and this is a `"+c.fmt(settle(c.typeQuietly(x)))+"`")
	case c.enumOf(t) != nil && c.enumOf(of) == nil && !isEnumVal(bare(x)):
		c.sqlError(x, "mismatch", "the column is a `"+c.fmt(of)+"`, and this is a value of the enum `"+c.fmt(t)+"`: convert it first, as in `int(...)`")
	}
}

// odd reports the value x of a query if it is written in a way that V does not know how to read there.
func (c *checker) odd(x syntax.Expr) bool {
	var at syntax.Expr
	why := "V does not know how to read this in a query: put the value in a variable first"
	syntax.Walk(x, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.StringLit:
			if n.Prefix != 0 {
				at = n
			} else if s := c.spoils(n); s != "" && at == nil {
				at, why = n, s
			}
			return false
		case *syntax.If, *syntax.Match, *syntax.Unsafe, *syntax.FnLit, *syntax.Lambda, *syntax.StructLit, *syntax.Builtin, *syntax.ComptimeCall, *syntax.MapLit, *syntax.AsExpr:
			at = n.(syntax.Expr)
		case *syntax.Unary:
			if n.Op == syntax.Amp { // in the conditions that a variable has: the parser tells inside of `sql`
				at = n
			}
		case *syntax.ArrayLit:
			if syntax.Expr(n) != bare(x) {
				at = n
			}
		case *syntax.Binary:
			if n.Op == syntax.KwIn || n.Op == syntax.NotIn {
				at = n
			}
		case *syntax.Ident:
			if len(n.Name) > 1 && n.Name[0] == '@' && isCapital(n.Name[1]) { // @FN
				at = n
			}
		case *syntax.Postfix:
			if n.Op == syntax.Inc || n.Op == syntax.Dec {
				at = n
			}
		case *syntax.Index:
			if len(n.Args) == 1 && isA[*syntax.Range](n.Args[0]) || isA[*syntax.StringLit](bare(n.X)) {
				at = n
			}
		case *syntax.Lit:
			if n.Kind == syntax.Rune || n.Kind == syntax.Number && strings.Trim(n.Span.Text(c.unit.File.Src), "0123456789.") != "" {
				at = n
			}
		}
		return at == nil
	})
	if at != nil {
		c.sqlError(at, "sql", why)
		return true
	}
	return c.joinsTexts(x)
}

// spoils returns why V gives a text of its own for the string x of a query, "" if it gives the one that is written. It cuts the strings at the spaces
// and joins them again, does not read what follows a `\`, and only knows a few things of what goes between the `${` and `}`.
func (c *checker) spoils(x *syntax.StringLit) string {
	lit := x.Span.Text(c.unit.File.Src)
	var b strings.Builder
	last, parts, known := 0, 0, true
	syntax.Interpolations(lit, func(from, to int) {
		b.WriteString(lit[last:from])
		last = to
		if parts < len(x.Parts) {
			y := x.Parts[parts]
			known = known && c.inQueryText(y) && c.text(y) == strings.TrimSpace(lit[from:to])
		}
		parts++
	})
	b.WriteString(lit[last:])
	switch text := b.String(); {
	case !known:
		return "V only reads a name here in a query, or two with one of `+ - == != < > <= >=` between them: put the text in a variable first"
	case strings.Contains(text, `\`):
		return "V does not read what a `\\` is for in a query, and leaves it in the text: put the text in a variable first"
	case strings.Contains(text, "  ") || strings.Contains(text, " . ") || callsInText(text):
		return "V does not keep all the spaces of this text in a query: put it in a variable first"
	}
	return ""
}

// callsInText reports whether a name with a `( )` after it is between others in text: V takes it for a call, without its spaces.
func callsInText(text string) bool {
	words := strings.Split(text, " ")
	for i := 1; i+3 < len(words); i++ {
		if couldBeName(words[i]) && words[i+1] == "(" && words[i+2] == ")" {
			return true
		}
	}
	return false
}

// inQueryText reports whether V knows what x is between the `${` and `}` of a string of a query.
func (c *checker) inQueryText(x syntax.Expr) bool {
	atom := func(x syntax.Expr) bool {
		switch x := x.(type) {
		case *syntax.Ident:
			return x.Name != "" && x.Name[0] != '@'
		case *syntax.Lit:
			return x.Kind != syntax.Number || strings.Trim(x.Text, "0123456789") == ""
		}
		return false
	}
	if b, ok := x.(*syntax.Binary); ok && (compares(b.Op) || b.Op == syntax.Plus || b.Op == syntax.Minus) {
		if !atom(b.X) || !atom(b.Y) {
			return false
		}
		if compares(b.Op) {
			return true
		}
		left, right := c.typeQuietly(b.X), c.typeQuietly(b.Y) // it takes the sum of two types for an `int`
		return isA[*syntax.Lit](b.X) && isA[*syntax.Lit](b.Y) || !known(left) || !known(right) ||
			identical(settle(left), settle(right)) || !isFloat(c.under(left)) && !isFloat(c.under(right))
	}
	return atom(x) || isA[*syntax.BadExpr](x)
}

// joinsTexts reports an operator in x with a text at its beginning and another one at its end: V takes what is between the two quotes for one text.
func (c *checker) joinsTexts(x syntax.Expr) bool {
	var at *syntax.Binary
	syntax.Walk(x, func(n syntax.Node) bool {
		b, ok := n.(*syntax.Binary)
		if !ok || at != nil {
			return at == nil && !isA[*syntax.StringLit](n)
		}
		first, last := b.X, b.Y
		for y, ok := first.(*syntax.Binary); ok; y, ok = first.(*syntax.Binary) {
			first = y.X
		}
		for y, ok := last.(*syntax.Binary); ok; y, ok = last.(*syntax.Binary) {
			last = y.Y
		}
		if isA[*syntax.StringLit](first) && isA[*syntax.StringLit](last) {
			at = b
		}
		return at == nil
	})
	if at != nil {
		c.sqlError(at, "sql", "V takes all of this for the text, with its quotes: put what it gives in a variable first")
	}
	return at != nil
}

// comparesInside reports the first comparison in the value x whose left side ends with no column of the table: V looks for one there too. apart tells
// that x is in a variable with conditions, where V also takes numbers and fields for one.
func (c *checker) comparesInside(x syntax.Expr, table Type, apart bool) {
	done := false
	syntax.Walk(x, func(n syntax.Node) bool {
		if isA[*syntax.StringLit](n) {
			return false
		}
		if b, ok := n.(*syntax.Binary); ok && compares(b.Op) && !done {
			last := b.X
			for y, ok := last.(*syntax.Binary); ok; y, ok = last.(*syntax.Binary) {
				last = y.Y
			}
			if name := lastWord(last); name != "" && (apart || isA[*syntax.Ident](last)) && !c.lists(table, name) {
				c.sqlError(b.X, "sql", "V takes `"+name+"` for a column here: put what this gives in a variable first, as in `asked := "+c.text(b)+"`")
				done = true
			}
		}
		return !done
	})
}

// short returns the type t if x is a value of an enum that does not say of which, and nil if it is not: V does not look at the type of others.
func (c *checker) short(x syntax.Expr, t Type) Type {
	if isA[*syntax.EnumVal](bare(x)) {
		t, _ = unwrap(t)
		return t
	}
	return nil
}

// reads returns the first thing that is wrong with a value of a query, which f reads.
func (c *checker) reads(f func()) Diag {
	if c.info == nil {
		return Diag{}
	}
	uses := len(c.info.uses)
	c.unsafe++ // V does not ask for an `unsafe` there
	d := c.wrong(f)
	c.unsafe--
	c.info.uses = c.info.uses[:uses] // it was read already
	return d
}

// comparesWith reports what V does not find of what the column of the condition b is compared with. looks tells that V has a look at it, and then the
// names that it does not see are reported already.
func (c *checker) comparesWith(b *syntax.Binary, table Type, looks bool) {
	if first := leading(b.Y); first != nil && b.Op != syntax.Name && looks {
		if o, _ := c.local(Plain(first.Name)); o == nil {
			return // this is reported already
		}
	}
	if c.odd(b.Y) || b.Op == syntax.Name { // looksLike says what the last ones take
		return
	}
	var t Type
	if x, ok := b.X.(*syntax.Ident); ok {
		t = c.columnOf(table, Plain(x.Name)).Type
	}
	if d := c.reads(func() { c.value(b.Y, c.short(b.Y, t)) }); d.Msg != "" {
		c.sqlError(d.Span, d.Code, d.Msg)
	} else if looks {
		c.comparesInside(b.Y, table, false)
	}
}

// cuts reports the value of a `limit` or an `offset`, which is what word says, if V cannot use it.
func (c *checker) cuts(x syntax.Expr, word string) {
	if n, ok := c.constInt(x); ok && n < 0 {
		c.sqlError(x, "range", "the `"+word+"` of a query cannot be negative")
		return
	}
	switch y := x.(type) {
	case *syntax.Ident:
		if o, _ := c.local(Plain(y.Name)); o == nil && y.Name != "true" && y.Name != "false" {
			if d := c.reads(func() { c.value(x, nil) }); d.Msg != "" {
				c.sqlError(d.Span, d.Code, d.Msg)
			}
			return
		}
	case *syntax.Call:
		c.sqlError(x, "sql", "V does not call a function for the `"+word+"` of a query: put what it gives in a variable first")
		return
	case *syntax.Postfix:
		c.sqlError(x, "sql", "V does not unwrap anything for the `"+word+"` of a query: put the value in a variable first")
		return
	case *syntax.Selector:
		if d := c.reads(func() { c.value(x, nil) }); d.Msg != "" {
			c.sqlError(d.Span, d.Code, d.Msg)
			return
		}
	case *syntax.EnumVal:
		c.sqlError(x, "mismatch", "the `"+word+"` of a query needs a whole number")
		return
	case *syntax.Lit:
		if (y.Kind != syntax.Number || strings.Contains(y.Text, "_")) && c.odd(x) { // C reads the others
			return
		}
	case *syntax.StringLit:
	default:
		return
	}
	if t := c.typeQuietly(x); known(t) && !isWhole(c.under(t)) && !isFloat(c.under(t)) {
		c.sqlError(x, "mismatch", "the `"+word+"` of a query needs a whole number, and this is a `"+c.fmt(settle(t))+"`")
	}
}

// insertsRow reports the variable x, of type t, if it is no row of the table, nor a list of them.
func (c *checker) insertsRow(x syntax.Expr, t, table Type) {
	n, ok := c.under(table).(*Named)
	if !ok || !known(t) {
		return
	}
	row := c.under(t)
	if isA[*Pointer](row) {
		c.sqlError(x, "mismatch", "only the row itself can be inserted, and `"+c.text(x)+"` is a reference to one")
		return
	}
	if list, ok := row.(*Array); ok {
		if row = c.under(list.Elem); isA[*Pointer](row) {
			c.sqlError(x, "mismatch", "only a list of the rows themselves can be inserted, and `"+c.text(x)+"` holds references to them")
			return
		}
	}
	if r, ok := c.under(deref(row)).(*Named); !ok || r.Name != n.Name {
		c.sqlError(x, "mismatch", "a `"+c.fmt(settle(t))+"` cannot be inserted in the table of `"+c.fmt(table)+"`")
	}
}

// comparesRow reports the value that the column of the table is compared with in b, if it is none that a database can hold. update
// tells that it is for an update, where V also takes the list that a function gives.
func (c *checker) comparesRow(b *syntax.Binary, table Type, update bool) {
	x, ok := b.X.(*syntax.Ident)
	if !ok || b.Op == syntax.KwIs || b.Op == syntax.NotIs {
		return
	}
	if b.Op == syntax.KwIn || b.Op == syntax.NotIn {
		c.comparesList(b.Y, c.columnOf(table, Plain(x.Name)).Type, update)
		return
	}
	if m := c.columnOf(table, Plain(x.Name)); m.Type == nil || c.compound(m.Type) {
		return
	}
	t := c.typeQuietly(b.Y)
	if !known(t) {
		return
	}
	u, wrapped := unwrap(t)
	if c.compound(t) || calls(b.Y) && (wrapped && !c.callsVariable(b.Y) || isA[*Pointer](c.under(u))) {
		c.sqlError(b.Y, "mismatch", "a column can only be compared with a number, a text, a `bool`, an enum or a `time.Time`, not with `"+c.fmt(settle(t))+"`")
		return
	}
	if p, ok := bare(b.Y).(*syntax.Postfix); ok && calls(p.X) && !c.callsVariable(p.X) {
		c.sqlError(b.Y, "sql", notOpened)
		return
	}
	column := c.columnOf(table, Plain(x.Name)).Type
	if !c.opensInside(b.Y) && !c.noOption(b.Y, column) {
		c.noColumn(b.Y, t, column)
	}
}

// comparesList reports x, which a column is looked for in, if it is no list that V can give to a database.
func (c *checker) comparesList(x syntax.Expr, column Type, update bool) {
	if of, _ := unwrap(column); known(of) && c.enumOf(of) != nil {
		c.sqlError(x, "sql", "V does not look for a value of an enum in a list: compare the column with each of them")
		return
	}
	t := c.typeQuietly(x)
	if !known(t) || isA[*syntax.ArrayLit](bare(x)) {
		return
	}
	list, wrapped := unwrap(t)
	elem := elemOf(c.under(list))
	part, _ := bare(x).(*syntax.Index)
	b, _ := c.under(elem).(*Basic)
	switch {
	case wrapped && elem != nil:
		c.sqlError(x, "sql", "V does not take a list that may not be there in a query: unwrap it in a variable first")
	case elem == nil:
		c.sqlError(x, "mismatch", "`in` needs a list, and this is a `"+c.fmt(settle(t))+"`")
	case c.compound(elem):
		c.sqlError(x, "mismatch", "`in` needs a list of numbers or texts, and this is a `"+c.fmt(settle(t))+"`")
	case calls(x) && !update:
		c.sqlError(x, "sql", "V does not take a list from a function in a query: put it in a variable first")
	case part != nil && len(part.Args) == 1 && isA[*syntax.Range](part.Args[0]):
		c.sqlError(x, "sql", "V does not take a part of a list in a query: put it in a variable first")
	case isA[*Fixed](c.under(list)):
		c.sqlError(x, "mismatch", "V does not take a list of fixed length in a query: `"+c.text(x)+"[..]` is one of another length, that can go in a variable first")
	case c.enumOf(elem) != nil:
		c.sqlError(x, "mismatch", "V does not take a list of an enum in a query: make one of numbers first")
	case isOption(c.under(elem)) || isAddress(c.under(elem)) || b == Rune || b == Char || b == Uint || b == Usize || b == Isize || b == I32 || b != nil && (b.ofWidth() || b.bits > 64):
		c.sqlError(x, "mismatch", "`in` needs a list of numbers or texts, and this is a `"+c.fmt(settle(t))+"`")
	}
}

func calls(x syntax.Expr) bool { return isA[*syntax.Call](bare(x)) }

// callsVariable reports whether x calls the function that a variable has.
func (c *checker) callsVariable(x syntax.Expr) bool {
	call, ok := bare(x).(*syntax.Call)
	if !ok {
		return false
	}
	id, ok := bare(call.Fn).(*syntax.Ident)
	if !ok {
		return false
	}
	o, _ := c.local(Plain(id.Name))
	return o != nil
}

// compound reports whether t, or what an option of it holds, is no value that fits in a column.
func (c *checker) compound(t Type) bool {
	u, _ := unwrap(t)
	switch u := c.under(u).(type) {
	case *Array, *Fixed, *Map:
		return true
	case *Named:
		o := c.w.decl(c.pkg, u)
		return o != nil && (o.Kind == SumObj || o.Kind == InterfaceObj || o.Kind == StructObj && (u.Mod != "time" || u.Name != "Time"))
	}
	return false
}

// sqlError reports x, something of a block of sql that V does not take.
func (c *checker) sqlError(x syntax.Node, code, msg string) {
	c.mute--
	c.rule(x, Error, code, msg)
	c.mute++
}

// noTable says why V makes no table of the struct n, declared by o, "" if it does.
func (c *checker) noTable(n *Named, o *Object) string {
	if o.Unit != nil {
		if rest, ok := attrAfter(o.Attrs(), o.Unit.File.Src, "table"); ok && !hasValue(rest) {
			return "its attribute `table` needs a name, as in `@[table: 'users']`"
		}
	}
	var fields []*Object
	key := ""
	for _, f := range c.w.info(o).fields {
		if f.Column() == "" {
			continue
		}
		fields = append(fields, f)
		if f.HasAttr("primary") {
			if key != "" {
				return "it has two keys that are `@[primary]`, `" + key + "` and `" + f.Name + "`"
			}
			key = f.Name
		}
	}
	if len(fields) == 0 && len(c.w.info(o).embeds) == 0 {
		return "it has no field that is a column"
	}
	for _, f := range fields {
		if d, ok := f.Node.(*syntax.Field); ok && isA[*syntax.StructType](d.Type) {
			return "the type of `" + f.Name + "` has no name: give it one, or leave the field out with `@[skip]`"
		}
		of, lists := rowOf(f.Type)
		if lists > 1 {
			return "`" + f.Name + "` is a list of lists"
		}
		if r, _ := c.rows(of); r != nil && c.storesAgain(r, n, nil) {
			return "`" + f.Name + "` holds a `" + c.fmt(r) + "`, which leads to a `" + c.fmt(n) + "` again"
		}
	}
	for _, f := range fields {
		of, lists := rowOf(f.Type)
		rest, far := attrAfter(f.Attrs(), f.Unit.File.Src, "fkey")
		switch {
		case lists > 0 && !far:
			return "the list `" + f.Name + "` needs to tell which column of the other table says whose it is, as in `@[fkey: 'user_id']`, or `@[skip]`"
		case lists > 0 && key == "":
			return "it has a list, `" + f.Name + "`, so it needs a field that is `@[primary]`"
		case far && !hasValue(rest):
			return "the attribute `fkey` of `" + f.Name + "` needs the name of a column, as in `@[fkey: 'user_id']`"
		}
		if r, d := c.rows(of); r != nil && lists == 0 && !hasKey(c.w.info(d)) {
			return "`" + c.fmt(r) + "`, which `" + f.Name + "` holds, has no field that is `@[primary]`: give it one, or leave `" + f.Name + "` out with `@[sql: '-']`"
		}
	}
	return ""
}

// hasValue reports whether rest, which follows the name of an attribute, gives it a value.
func hasValue(rest string) bool {
	for i := range len(rest) {
		if rest[i] != ' ' && rest[i] != '\t' {
			return rest[i] == ':'
		}
	}
	return false
}

func hasKey(in *typeInfo) bool {
	for _, f := range in.fields {
		if f.HasAttr("primary") {
			return true
		}
	}
	return false
}

// rowOf returns what a field of type t holds, and how many lists it is in.
func rowOf(t Type) (of Type, lists int) {
	for {
		switch u := t.(type) {
		case *Option:
			t = u.Elem
		case *Pointer:
			t = u.Elem
		case *Array:
			t = u.Elem
			lists++
		default:
			return t, lists
		}
	}
}

// rows returns t and its declaration if V keeps its values in a table of their own.
func (c *checker) rows(t Type) (*Named, *Object) {
	n, _ := c.under(t).(*Named)
	if n == nil || n.Mod == "time" && n.Name == "Time" {
		return nil, nil
	}
	if o := c.w.decl(c.pkg, n); o != nil && o.Kind == StructObj && o.Lang == "" {
		return n, o
	}
	return nil, nil
}

// storesAgain reports whether the fields of the struct n hold some of the struct to, seen being where it has been.
func (c *checker) storesAgain(n, to *Named, seen []*Object) bool {
	_, o := c.rows(n)
	if o == nil {
		return false
	}
	if _, last := c.rows(to); last == o {
		return true
	}
	if slices.Contains(seen, o) {
		return false
	}
	seen = append(seen, o)
	for _, f := range c.w.info(o).fields {
		if f.Column() == "" {
			continue
		}
		of, _ := rowOf(f.Type)
		if r, _ := c.rows(of); r != nil && c.storesAgain(r, to, seen) {
			return true
		}
	}
	return false
}

// connects reports the database x, of type t, if it is none.
func (c *checker) connects(x syntax.Expr, t Type) {
	if !known(t) || !c.plain() {
		return
	}
	if _, wrapped := unwrap(c.option(deref(t))); wrapped {
		c.rule(x, Error, "unhandled", "a query needs the database itself, not `"+c.fmt(t)+"`: unwrap it first, for example with `or {}`")
		return
	}
	p := c.at(c.w.Resolve(c.unit, "orm"))
	if p == nil {
		return
	}
	o := p.Lookup("Connection")
	if o == nil || o.Kind != InterfaceObj {
		return
	}
	to := named(o, nil)
	if why := c.failing(t, to, o); why != "" {
		c.rule(x, Error, "mismatch", "`"+c.fmt(settle(t))+"` is no database, for it does not implement `orm.Connection`: "+why)
	}
}

// isPath reports whether x is a name, with fields after it or not, or is not written yet.
func isPath(x syntax.Expr) bool {
	for {
		switch y := x.(type) {
		case *syntax.Ident, *syntax.BadExpr, nil:
			return true
		case *syntax.Selector:
			x = y.X
		default:
			return false
		}
	}
}

// noFilter reports x, which has conditions in the place of keys and values, if it is not for a variable that a `dynamic` query
// after it uses: V only reads them there.
func (c *checker) noFilter(x *syntax.MapLit) {
	if !c.plain() {
		return
	}
	var name string
	for _, n := range slices.Backward(c.unit.File.PathTo(x.Pos())) {
		switch n := n.(type) {
		case *syntax.DefineStmt:
			if len(n.Vars) == 1 && len(n.Rhs) == 1 && n.Rhs[0] == syntax.Expr(x) {
				name = Plain(n.Vars[0].Name.Name)
			}
		case *syntax.AssignStmt:
			if slices.Contains(n.Rhs, syntax.Expr(x)) {
				c.rule(x, Error, "sql", "V only reads conditions between braces where a variable gets its first value, with `:=`: here it expects a map, with `key: value`")
				return
			}
		case *syntax.Sql:
			return
		case *syntax.FnDecl:
			found := false
			syntax.Walk(n, func(n syntax.Node) bool {
				if q, ok := n.(*syntax.Sql); ok && !found {
					for _, s := range q.All() {
						for _, part := range [][]syntax.Expr{s.Data[:s.InSet], s.Data[s.InSet:]} {
							found = found || s.Dynamic && len(part) == 1 && isA[*syntax.Ident](part[0]) && path(part[0]) == name
						}
					}
				}
				return !found
			})
			if found {
				return
			}
		}
	}
	c.rule(x, Error, "sql", "V only reads conditions between braces in the value of a variable that a `dynamic` query uses, as in `where filter`: here it expects a map, with `key: value`")
}
