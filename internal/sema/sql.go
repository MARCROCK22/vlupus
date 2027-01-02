package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// sqlBlock is a block of sql while it is checked.
type sqlBlock struct {
	lost  bool           // V writes no query for it
	why   syntax.SqlDrop // the reason, if it is certain
	seen  Type           // the first table with a `from`, where V looks for the columns of all the statements, nil if it does not
	where int32          // where the first condition begins, which is where V begins to look for them, -1 if it does not
	full  bool           // V reads it in another way, as syntax.Sql says
	names []sqlName      // of the queries in `with`
}

type sqlName struct {
	name string
	row  Type
}

const unsaid = "V leaves out this whole block of `sql`, and does not tell: "

// drop takes note of why V leaves out the whole block, which is because of x.
func (b *sqlBlock) drop(x syntax.Node, why string) {
	b.lost = true
	if b.why.Why == "" {
		b.why = syntax.SqlDrop{P: int32(x.Pos()), E: int32(x.End()), Why: why}
	}
}

// query types what a sql block gives: what its last statement does.
func (c *checker) query(x *syntax.Sql) Type {
	c.connects(x.DB, c.value(x.DB, nil))
	if !isPath(x.DB) && len(x.Stmts) > 0 {
		c.rule(x.DB, Error, "sql", "V only takes here a variable that has the database, or a field of one: put it in a variable first")
	}
	c.textUses(x.Body)
	told := c.told()
	c.mute++ // V says nothing of most of what is wrong in there
	b := &sqlBlock{lost: x.Lost, where: x.Where, full: x.Full}
	list := x.All()
	tables := map[*syntax.SqlStmt][]Type{}
	for _, s := range list {
		all := []Type{c.table(b, s.Table)} // a column that does not say its table is of the first
		for _, j := range s.Joined {
			all = append(all, c.table(b, j))
		}
		tables[s] = all
		if s.Table != nil && int32(s.Table.Pos()) == x.From {
			b.seen = all[0]
		}
		if s.Name != nil {
			b.names = append(b.names, sqlName{s.Name.Name, all[0]})
		}
	}
	types := map[*syntax.SqlStmt]Type{}
	for i, s := range list {
		types[s] = c.sqlStmt(s, b, tables[s], i == 0)
	}
	c.mute--
	c.skipped(x, b, told)
	if n := len(x.Stmts); n == 0 {
		return &Result{Void}
	} else if t := types[x.Stmts[n-1]]; t != nil {
		return &Result{t}
	}
	return nil
}

// skipped reports what V does not read in a block, for it does not tell, and the queries that
// always fail. told is how much was reported before the block.
func (c *checker) skipped(x *syntax.Sql, b *sqlBlock, told int) {
	if c.info == nil || slices.ContainsFunc(c.info.diags[told:], func(d Diag) bool { return d.Severity == Error }) {
		return
	}
	switch {
	case x.Refused != nil:
		c.report(x.Refused.Span, Error, "sql", x.Refused.Why)
	case x.Full:
	case b.why.Why != "" && (x.Dropped != nil || x.Same):
		c.report(b.why.Span, Error, "sql", b.why.Why)
	case x.Dropped != nil:
		c.report(x.Dropped.Span, Error, "sql", unsaid+x.Dropped.Why)
	default:
		for _, at := range x.Unread {
			sign := at.Text(c.unit.File.Src)
			c.report(at, Error, "sql", "V does not read `"+sign+"` in a query, and does not tell: it takes what follows as it is")
		}
		for _, f := range x.Fails {
			c.report(f.Span, Error, "sql", f.Why)
		}
	}
}

// wrong returns the first thing that f reports, which V does not say.
func (c *checker) wrong(f func()) (first Diag) {
	told := c.told()
	c.mute--
	f()
	c.mute++
	if c.failed(told) {
		i := slices.IndexFunc(c.info.diags[told:], func(d Diag) bool { return d.Severity == Error })
		first = c.info.diags[told+i]
		c.info.diags = c.info.diags[:told]
	}
	return first
}

// table is the type of a table of the block b, nil if it is not known.
func (c *checker) table(b *sqlBlock, x syntax.Expr) Type {
	if x == nil {
		b.lost = true
		return nil
	}
	var t Type
	name := c.unit.File.Src[x.Pos():x.End()]
	if i := slices.IndexFunc(b.names, func(n sqlName) bool { return n.name == name }); i >= 0 {
		return b.names[i].row
	}
	if d := c.wrong(func() { t = c.typ(x) }); d.Msg != "" {
		// V does not look at what a generic struct is given, and takes one with that name from any
		// module.
		if of, ok := x.(*syntax.Index); d.Code == "type-parameter" {
			if n, _ := t.(*Named); n != nil && len(c.w.decl(c.pkg, n).TypeParams()) > 0 { // what is said of the others is below
				c.sqlError(d.Span, d.Code, d.Msg)
			}
		} else if !ok || strings.HasSuffix(d.Msg, "` is not a type") {
			b.drop(x, "there is no struct `"+name+"`: V leaves out the queries about it, and does not tell")
		} else if d.Span.Pos() < of.X.End() {
			b.drop(x, "there is no struct `"+name+"`: V may leave out the queries about it, and does not tell")
		} else {
			c.sqlError(d.Span, d.Code, d.Msg)
		}
	} else if c.noStruct(t) || name == "any" {
		c.sqlError(x, "sql", "a table has to be a struct, and `"+name+"` is none")
	} else if n, ok := t.(*Named); ok && c.isAlias(n) {
		b.drop(x, "V only takes a struct for a table: it leaves out the queries about `"+name+"`, which is another name of `"+c.fmt(c.under(n))+"`, and does not tell")
	}
	if of, ok := x.(*syntax.Index); ok {
		if n, ok := t.(*Named); ok {
			if o := c.w.decl(c.pkg, n); o != nil && !o.Unsure && len(o.TypeParams()) == 0 {
				c.sqlError(x, "type-arguments", "`"+c.text(of.X)+"` is no generic struct, and takes no types")
			}
		}
		x = of.X
	}
	if in, ok := x.(*syntax.Selector); ok && t == nil { // of a struct, which has no others inside
		if id, ok := in.X.(*syntax.Ident); ok {
			if o := c.lookupQuiet(id.Name); o != nil && o.Kind == StructObj {
				if m, _ := c.module(id.Name); m == nil {
					b.drop(x, "there is no struct `"+name+"`: V leaves out the queries about it, and does not tell")
				}
			}
		}
	}
	if id, ok := x.(*syntax.Ident); ok && t == nil {
		if o := c.lookupQuiet(id.Name); o != nil && !o.Kind.IsType() {
			b.drop(x, "`"+name+"` is not a struct: V leaves out the queries about it, and does not tell")
		}
	}
	b.lost = b.lost || t == nil
	return t
}

// noStruct reports whether it is certain that t is no struct.
func (c *checker) noStruct(t Type) bool {
	switch t := c.under(t).(type) {
	case nil, *TypeParam:
		return false
	case *Named:
		o := c.w.decl(c.pkg, t)
		return o != nil && o.Kind != StructObj
	}
	return true
}

// sqlStmt finds the columns that a statement about some tables names, and types what it gives.
func (c *checker) sqlStmt(s *syntax.SqlStmt, block *sqlBlock, tables []Type, first bool) Type {
	table, seen, lost := tables[0], block.seen, block.lost
	var of Type // the first column
	for i, x := range s.Columns {
		if m := c.column(x, tables); i == 0 {
			of = m.Type
		}
	}
	c.stmtRules(s, block, tables, of)
	for _, x := range s.By {
		if c.column(x, tables); seen != nil {
			c.order(x, tables, seen, !lost && !block.full)
		}
	}
	for _, x := range s.Calls { // V writes it as it is
		if m, f := c.member(tables[0], Plain(x.Name)); f == present && !m.Method {
			c.sqlError(x, "sql", "`"+x.Name+"` is a column, and no function: write it without the `()`")
		}
	}
	for _, b := range s.Sets {
		c.test(b, tables)
	}
	named := func(b *syntax.Binary) { // V looks for these when it writes C
		if x, ok := b.X.(*syntax.Ident); ok && s.Dynamic && !lost && c.misses(table, Plain(x.Name)) {
			c.notColumn(x, table)
		}
	}
	for _, b := range s.Tests {
		c.test(b, tables)
		named(b)
		c.compared(block, b, tables, s.Dynamic)
	}
	for i, x := range s.Data {
		switch x := x.(type) {
		case *syntax.MapLit:
			for _, k := range x.Keys {
				c.dynamic(k, func(b *syntax.Binary) {
					c.test(b, tables)
					named(b)
				})
			}
			c.filtered(x, filter{table: table, set: i < s.InSet, late: s.Verb == "update" && i >= s.InSet})
		case *syntax.Ident:
			c.notFilter(x)
			c.value(x, nil)
			c.stored(x, tables, first && s.Verb == "select", lost, i < s.InSet)
		}
	}
	for _, x := range s.Values {
		next := strings.TrimLeft(c.unit.File.Src[x.End():], " \t\r\n")
		if _, ok := x.(*syntax.Ident); ok && s.Verb == "insert" && s.Table != nil && strings.HasPrefix(next, "into") { // V looks for the variable
			c.mute--
			t := c.value(x, nil)
			c.mute++
			if c.fits(s, block, x, t, table); !lost {
				c.insertsRow(x, t, table)
			}
			continue
		}
		var t Type
		if d := c.wrong(func() { t = c.value(x, nil) }); d.Msg != "" && (s.Verb == "insert" || s.Verb == "upsert") {
			block.drop(x, unsaid+d.Msg)
		}
		c.fits(s, block, x, t, table)
	}
	switch {
	case s.Verb == "": // the query after `with` is not written yet
		return nil
	case s.Verb != "select" || s.Gives == "count":
		return Int
	case s.Gives != "":
		if t := c.aggregate(s.Gives, of); t != nil {
			return &Option{t}
		}
		return nil
	case tables[0] == nil:
		return nil
	}
	return &Array{tables[0]}
}

// fits finds what V does not take for a row of the table without telling. It tells when it is a
// variable that it inserts.
func (c *checker) fits(s *syntax.SqlStmt, b *sqlBlock, x syntax.Expr, t, table Type) {
	_, name := x.(*syntax.Ident)
	if _, ok := x.(*syntax.Selector); !name && !ok || s.Verb != "upsert" && (s.Verb != "insert" || name) {
		return
	}
	row := c.base(t)
	if a, ok := row.(*Array); ok && s.Verb == "insert" {
		row = c.base(a.Elem)
	}
	differs := false
	switch r := row.(type) {
	case *Named:
		n, _ := c.base(table).(*Named)
		differs = n != nil && n.Name != r.Name
	case *Basic, *Array, *Fn:
		differs = table != nil
	case *Option:
		differs = table != nil && !name
	}
	if differs {
		b.drop(x, unsaid+"it only takes a `"+c.fmt(table)+"` here, and this is a `"+c.fmt(t)+"`")
	}
}

// aggregate is the type that SQL gives for the sum, min or max of a column of type t: V only
// has these.
func (c *checker) aggregate(gives string, t Type) Type {
	if o, ok := t.(*Option); ok {
		t = o.Elem
	}
	t = c.under(t)
	n, _ := t.(*Named)
	switch {
	case t == nil:
		return nil
	case gives == "avg" || isFloat(t):
		return F64
	case t == String || n != nil && n.Name == "Time" && n.Mod == "time":
		return t
	}
	return Int
}

// column finds the field that x names: age, Person.age if there are several tables, or
// Address.city for what the table embeds.
func (c *checker) column(x syntax.Expr, tables []Type) (m Member) {
	id, _ := x.(*syntax.Ident)
	t := tables[0]
	if sel, ok := x.(*syntax.Selector); ok {
		id, t = sel.Sel, nil
		if q, ok := sel.X.(*syntax.Ident); ok && c.among(tables, q) == nil {
			if in, f := c.member(tables[0], Plain(q.Name)); f == present && in.Obj != nil && !in.Method {
				c.useMember(q, &in)
				t = in.Type
			} else if v, _ := c.local(Plain(q.Name)); v != nil { // field.name, for the fields of a $for
				c.value(x, nil)
				return m
			}
		}
		if t == nil {
			t = c.typ(sel.X)
		}
	}
	if id == nil || t == nil {
		return m
	}
	if m = c.columnOf(t, Plain(id.Name)); m.Obj == nil {
		if f, _ := c.member(t, Plain(id.Name)); f.Obj != nil && f.Obj.Kind == FieldObj {
			m = f // it is not in the table, but this is what is meant
		}
	}
	if m.Obj != nil {
		c.useMember(id, &m)
	}
	return m
}

// lacks reports whether it is certain that t has no column called name.
func (c *checker) lacks(t Type, name string) bool {
	if c.columnOf(t, name).Obj != nil {
		return false
	}
	m, f := c.member(t, name)
	return f == absent || f == present && m.Obj != nil && m.Obj.Kind == FieldObj && m.Obj.Column() == ""
}

// misses is lacks for dynamic queries, where V also takes the fields that are not in the table.
func (c *checker) misses(t Type, name string) bool {
	_, f := c.member(t, name)
	return f == absent && c.lacks(t, name)
}

// lists reports whether the struct t declares a field called name by itself, which can be the
// name of what it embeds. In some places V only looks at these.
func (c *checker) lists(t Type, name string) bool {
	n, _ := deref(c.under(t)).(*Named)
	if n == nil {
		return true
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != StructObj {
		return true
	}
	in := c.w.info(o)
	return slices.ContainsFunc(in.fields, func(f *Object) bool { return f.Name == name }) ||
		slices.ContainsFunc(in.embeds, func(t Type) bool { n, _ := t.(*Named); return n == nil || n.Name == name })
}

// notColumn reports that the table t does not have the column x, or that V does not see it.
func (c *checker) notColumn(x *syntax.Ident, t Type) {
	msg := "the table `" + c.fmt(t) + "` has no column `" + x.Name + "`"
	if !c.lacks(t, Plain(x.Name)) {
		msg = "V only takes here the fields that `" + c.fmt(t) + "` declares, by their names"
	}
	if c.info != nil && slices.ContainsFunc(c.info.diags, func(d Diag) bool { return d.Span == x.Span }) {
		return // a condition can be of several queries
	}
	c.mute--
	c.errorf(x, "no-member", msg)
	c.mute++
}

// order reports a column that V does not order by. plain tells that V writes a query for it, and a simple one.
func (c *checker) order(x syntax.Expr, tables []Type, seen Type, plain bool) {
	strange := func(id *syntax.Ident, t Type) bool {
		return !c.lists(t, Plain(id.Name)) || c.lacks(t, Plain(id.Name))
	}
	switch x := x.(type) {
	case *syntax.Ident:
		if strange(x, tables[0]) && strange(x, seen) {
			c.notColumn(x, tables[0])
		}
	case *syntax.Selector: // Person.age, or what the table embeds before the dot
		q, _ := x.X.(*syntax.Ident)
		t := c.among(tables, x.X)
		if q == nil {
			c.sqlError(x, "sql", "a column goes alone here, or after the name of its table")
		} else if t != nil && len(tables) == 1 && plain && !c.lacks(t, Plain(x.Sel.Name)) {
			c.sqlError(x, "sql", "the query is about one table, so V only takes the name of the column here: write `"+x.Sel.Name+"`")
			return
		}
		if q != nil && t == nil {
			if _, f := c.member(tables[0], Plain(q.Name)); f == present || !c.lists(seen, Plain(q.Name)) {
				c.owns(x, tables)
			}
		}
		if q != nil && t != nil && !c.lists(t, Plain(x.Sel.Name)) && !c.lists(seen, Plain(q.Name)) {
			c.notColumn(x.Sel, t)
		}
	}
}

// among returns the one of the tables that x names, nil if it is none of them.
func (c *checker) among(tables []Type, x syntax.Expr) Type {
	q, _ := x.(*syntax.Ident)
	i := slices.IndexFunc(tables, func(t Type) bool {
		n, _ := deref(t).(*Named)
		return q != nil && n != nil && n.Name == q.Name
	})
	if i < 0 {
		return nil
	}
	return tables[i]
}

// compared reports what V does in one of the conditions of a query about some tables: a column
// that they do not have, or something that is not there to compare it with.
func (c *checker) compared(block *sqlBlock, b *syntax.Binary, tables []Type, dynamic bool) {
	looks := block.looks(b) // V does
	if b.Op == syntax.Assign || !looks && (dynamic || block.lost) {
		return
	}
	src, table := c.unit.File.Src, tables[0]
	if b.X != nil && b.Y != nil && b.X.End() < b.Y.Pos() {
		if op := strings.ToLower(strings.TrimSpace(src[b.X.End():b.Y.Pos()])); op == "like" || op == "ilike" {
			c.looksLike(b, op, table)
		}
	}
	if !looks && !isPath(b.X) {
		c.sqlError(b.X, "sql", "the column goes first, and then what it is compared with")
		return
	}
	if x, ok := b.X.(*syntax.Selector); ok && !dynamic && !block.lost && c.owns(x, tables) != nil && len(tables) == 1 && !c.lacks(table, Plain(x.Sel.Name)) {
		c.sqlError(x, "sql", "the query is about one table, so V only takes the name of the column here: write `"+x.Sel.Name+"`")
	}
	if x, ok := b.X.(*syntax.Ident); ok && c.lacks(table, Plain(x.Name)) {
		before := strings.TrimRight(src[:x.Pos()], " \t\r\n")
		after := func(s string) bool { return strings.HasSuffix(before, s) }
		if looks && c.lacks(block.seen, Plain(x.Name)) && (b.P == block.where || slices.ContainsFunc([]string{"&&", "||", "("}, after)) {
			c.notColumn(x, table)
		} else if !dynamic && !block.lost {
			i := slices.IndexFunc(tables, func(t Type) bool { return !c.lacks(t, Plain(x.Name)) })
			if i < 0 {
				c.notColumn(x, table)
			} else {
				c.sqlError(x, "sql", "V only looks for a column alone in `"+c.fmt(table)+"`: write `"+c.fmt(tables[i])+"."+x.Name+"`")
			}
		}
	}
	id := leading(b.Y)
	if id == nil || b.Op == syntax.Name || dynamic || c.info == nil || !looks {
		return
	}
	told, uses := c.told(), len(c.info.uses)
	c.mute--
	c.ident(id)
	c.mute++
	c.info.uses = c.info.uses[:uses] // it was read already
	if c.failed(told) {
		left := src[b.X.Pos():b.X.End()] // in name == name V only looks for the variable
		if !c.lacks(table, Plain(id.Name)) && left[strings.LastIndexByte(left, '.')+1:] != id.Name {
			c.info.diags[told].Msg = "V does not compare a column with another one, as `" + id.Name + "`"
		}
	} else if v, _ := c.local(Plain(id.Name)); v == nil {
		if o := c.lookupQuiet(Plain(id.Name)); o != nil && o.Kind == ConstObj {
			c.mute--
			c.errorf(id, "undefined", "V does not see the constant `"+id.Name+"` here: it only looks for variables")
			c.mute++
		}
	}
}

// looks reports whether V looks at the condition x while it checks the block b.
func (b *sqlBlock) looks(x *syntax.Binary) bool {
	return b.seen != nil && b.where >= 0 && x.P >= b.where
}

// looksLike reports what is not a text on the sides of a `like`, in a query about table.
func (c *checker) looksLike(b *syntax.Binary, op string, table Type) {
	bad := func(x syntax.Expr, t Type) {
		if u, _ := unwrap(t); known(u) && c.under(u) != String {
			c.sqlError(x, "operand", "`"+op+"` compares texts, and this is a `"+c.fmt(settle(t))+"`")
		}
	}
	if id, ok := b.X.(*syntax.Ident); !ok {
		bad(b.X, c.typeQuietly(b.X))
	} else if m := c.columnOf(table, Plain(id.Name)); m.Type != nil {
		bad(b.X, m.Type)
	}
	y := b.Y
	for y != nil { // V only looks at the first word
		if call, ok := y.(*syntax.Call); ok {
			if m, ok := call.Fn.(*syntax.Selector); ok { // or at the first name of a text that gives another one
				if id, ok := m.X.(*syntax.Ident); ok && c.under(c.typeQuietly(id)) == String && c.under(c.typeQuietly(y)) == String {
					return
				}
			}
		}
		switch x := y.(type) {
		case *syntax.Binary:
			y = x.X
			continue
		case *syntax.OrExpr:
			y = x.X
			continue
		case *syntax.Selector, *syntax.Call, *syntax.Index:
			c.sqlError(y, "sql", "`"+op+"` only takes a text or a variable that holds one: put this in one first")
		case *syntax.Ident:
			if o, _ := c.local(Plain(x.Name)); o != nil {
				bad(y, o.Type)
			} else if c.columnOf(table, Plain(x.Name)).Obj != nil {
				c.sqlError(y, "undefined", "V does not compare a column with another one, as `"+x.Name+"`")
			} else if d := c.reads(func() { c.value(x, nil) }); d.Msg != "" {
				c.sqlError(d.Span, d.Code, d.Msg)
			} else {
				c.sqlError(y, "undefined", "V does not see `"+x.Name+"` here: it only looks for variables")
			}
		case *syntax.Lit:
			bad(y, c.typeQuietly(y))
		}
		return
	}
}

// leading returns the name that a value begins with, nil if it does not or a dot or a call
// follows it.
func leading(x syntax.Expr) *syntax.Ident {
	for {
		switch y := x.(type) {
		case *syntax.Ident:
			return y
		case *syntax.Binary:
			x = y.X
		case *syntax.Index:
			x = y.X
		case *syntax.OrExpr:
			x = y.X
		default:
			return nil
		}
	}
}

// columnOf finds the field of t that is the column called name.
func (c *checker) columnOf(t Type, name string) (m Member) { return c.columnIn(t, name, 0) }

func (c *checker) columnIn(t Type, name string, depth int) (m Member) {
	n, ok := deref(c.under(t)).(*Named)
	if !ok || depth > 8 { // one can embed itself, while it is written
		return m
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != StructObj {
		return m
	}
	in := c.w.info(o)
	args := typeArgs(o.TypeParams(), n.Args)
	for _, f := range in.fields {
		if column := f.Column(); column == name || column != "" && f.Name == name {
			return Member{Obj: f, Name: f.Name, Type: subst(f.Type, args)}
		}
	}
	for _, em := range in.embeds {
		if m = c.columnIn(subst(em, args), name, depth+1); m.Obj != nil {
			break
		}
	}
	return m
}

// Column returns the name that the column of the field o has in the table: that of the field,
// the one in @[sql: 'name'], or "" if it is not there.
func (o *Object) Column() string {
	name, _ := o.column()
	return name
}

// NamesColumn reports whether the column of the field o changes its name with it.
func (o *Object) NamesColumn() bool {
	name, said := o.column()
	return name != "" && !said
}

// column is Column, and whether an attribute says it.
func (o *Object) column() (name string, said bool) {
	if o.Unit == nil {
		return o.Name, false
	}
	if o.HasAttr("skip") {
		return "", true
	}
	rest, ok := attrAfter(o.Attrs(), o.Unit.File.Src, "sql")
	if rest = strings.TrimLeft(rest, " \t"); !ok || !strings.HasPrefix(rest, ":") {
		return o.Name, false
	}
	if rest = strings.TrimLeft(rest[1:], " \t"); rest == "" || rest[0] != '\'' && rest[0] != '"' {
		return o.Name, false
	}
	if rest, _, _ = strings.Cut(rest[1:], rest[:1]); rest == "-" {
		return "", true
	}
	return rest, true
}

// Table returns the name of the table that V makes of the struct o, "" if it is not that of the
// struct: an attribute says it.
func (o *Object) Table() string {
	if o.Unit != nil {
		if rest, ok := attrAfter(o.Attrs(), o.Unit.File.Src, "table"); ok && strings.HasPrefix(strings.TrimLeft(rest, " \t"), ":") {
			return ""
		}
	}
	return strings.ToLower(o.Name)
}

// test reads what a column is compared with, or set to.
func (c *checker) test(b *syntax.Binary, tables []Type) {
	m := c.column(b.X, tables)
	want := m.Type
	if o, ok := want.(*Option); ok {
		want = o.Elem
	}
	if want != nil && (b.Op == syntax.KwIn || b.Op == syntax.NotIn) {
		want = &Array{want}
	}
	if sel, ok := b.Y.(*syntax.Selector); ok { // set name = rows.name, for each of the rows
		if o := c.variable(sel.X); o != nil {
			if row := elemOf(c.under(o.Type)); row != nil {
				if m := c.columnOf(row, Plain(sel.Sel.Name)); m.Obj != nil {
					c.value(sel.X, nil)
					c.useMember(sel.Sel, &m)
					return
				}
			}
		}
	}
	c.computed(b.Y, &m, want)
}

// computed reads a value for the column m. In `set age = age * 2`, what it begins with is the
// column too, whatever else has that name.
func (c *checker) computed(x syntax.Expr, m *Member, want Type) {
	var by syntax.Kind // what follows the first name
	first := x
	for b, ok := first.(*syntax.Binary); ok; b, ok = first.(*syntax.Binary) {
		first, by = b.X, b.Op
	}
	id, _ := first.(*syntax.Ident)
	math := by == syntax.Plus || by == syntax.Minus || by == syntax.Star || by == syntax.Slash
	if !math || id == nil || m.Obj == nil || Plain(id.Name) != m.Name {
		c.value(x, want)
		return
	}
	c.useMember(id, m)
	for b, ok := x.(*syntax.Binary); ok; b, ok = b.X.(*syntax.Binary) {
		c.value(b.Y, want)
	}
}

// dynamic reads a condition of a dynamic query. test does it with each of its comparisons.
func (c *checker) dynamic(x syntax.Expr, test func(*syntax.Binary)) {
	syntax.Terms(x, func(b *syntax.IfBranch) func() {
		s := c.open(b)
		if g, ok := b.Cond.(*syntax.Guard); ok {
			c.guard(g)
		} else if b.Cond != nil {
			c.value(b.Cond, Bool)
		}
		return func() { c.close(s) }
	}, test)
}

// stored finds the columns in the conditions that the variable id has, which are written
// where nothing says of which table they are. looks tells that V has a look at them before it
// writes C, and then it only takes the names of the fields of the table itself. set tells that they are values for the columns.
func (c *checker) stored(id *syntax.Ident, tables []Type, looks, lost, set bool) {
	o, _ := c.local(Plain(id.Name))
	if o == nil || o.Node == nil {
		return
	}
	test := func(b *syntax.Binary) {
		m := c.column(b.X, tables)
		if x, ok := b.X.(*syntax.Ident); ok && (looks && !c.lists(tables[0], Plain(x.Name)) || !lost && c.misses(tables[0], Plain(x.Name))) {
			c.notColumn(x, tables[0])
		}
		if e, ok := b.Y.(*syntax.EnumVal); ok { // the rest was read there
			c.value(e, m.Type)
		}
		if x, ok := b.X.(*syntax.Selector); ok && !lost {
			c.owns(x, tables[:1])
		}
		if looks && !lost {
			c.takesWords(b.Y, tables[0])
		}
		switch {
		case isA[*syntax.BadExpr](b.Y) || isA[*syntax.BadExpr](b.X) || lost:
		case !set:
			c.comparesRow(b, tables[0], true)
		case b.Op != syntax.Assign && b.Op != syntax.Eq:
			c.sqlError(b, "sql", "`"+b.Op.String()+"` gives no value to a column: "+filter{set: true}.example(c.text(b.X)))
		default:
			c.fitsColumn(b, m)
		}
	}
	for _, n := range slices.Backward(c.unit.File.PathTo(o.Node.Pos())) {
		if d, ok := n.(*syntax.DefineStmt); ok {
			i := slices.IndexFunc(d.Vars, func(v *syntax.Binding) bool { return syntax.Node(v) == o.Node })
			if i < 0 || i >= len(d.Rhs) {
				return
			}
			if m, ok := d.Rhs[i].(*syntax.MapLit); ok && m.Orm {
				for _, k := range m.Keys {
					lost = lost || !syntax.Terms(k, nil, func(*syntax.Binary) {})
				}
				for _, k := range m.Keys {
					syntax.Terms(k, nil, test)
					if looks {
						c.takesForColumns(k, tables[0])
					}
				}
			}
			return
		}
	}
}
