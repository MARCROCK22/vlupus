package sema

import (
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

// stmtRules reports what V does not take in the statement s about some tables, and what it takes and never works. of is the type of the first column
// that it names.
func (c *checker) stmtRules(s *syntax.SqlStmt, b *sqlBlock, tables []Type, of Type) {
	if (s.Verb == "select" || s.Verb == "delete") && s.Table != nil && s.Bare.E > 0 {
		c.sqlError(s.Bare, "sql", "a `where` has to compare a column with something, as in `where id == 1`")
	}
	if b.lost {
		return
	}
	for i, x := range append([]syntax.Expr{s.Table}, s.Joined...) {
		if x != nil {
			c.tableRules(x, tables[i])
		}
	}
	if u, _ := unwrap(of); (s.Gives == "sum" || s.Gives == "avg") && known(u) && !isNumber(c.under(u)) {
		c.sqlError(s.Columns[0], "operand", "`"+s.Gives+"` needs a column of numbers, and this is a `"+c.fmt(of)+"`")
	}
	for _, x := range s.Columns {
		c.selected(x, tables)
	}
	rows := c.bulk(s, tables[0])
	for _, set := range s.Sets {
		if c.selected(set.X, tables); !rows {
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
	for _, b := range s.Tests {
		if !s.Dynamic && !rows {
			c.comparesWith(b, tables[0])
		}
		c.comparesRow(b, tables[0])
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
	if in, f := c.member(tables[0], Plain(q.Name)); f == unsure || f == present && in.Obj != nil && !in.Method {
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
	if t := c.typeQuietly(b.Y); known(t) && !c.compound(m.Type) && c.compound(t) {
		c.sqlError(b.Y, "mismatch", "a column can only hold a number, a text, a `bool`, an enum or a `time.Time`, not a `"+c.fmt(settle(t))+"`")
	}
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
	d := c.wrong(f)
	c.info.uses = c.info.uses[:uses] // it was read already
	return d
}

// comparesWith reports what V does not find of what the column of the condition b is compared with.
func (c *checker) comparesWith(b *syntax.Binary, table Type) {
	if first := leading(b.Y); first != nil && b.Op != syntax.Name {
		if o, _ := c.local(Plain(first.Name)); o == nil {
			return // this is reported already
		}
	}
	switch x := bare(b.Y).(type) {
	case *syntax.If, *syntax.Match, *syntax.Unsafe, *syntax.FnLit:
		c.sqlError(x, "sql", "V does not know how to read this in a query: put the value in a variable first")
		return
	case *syntax.Lit:
		if x.Kind == syntax.Rune {
			c.sqlError(x, "sql", "V does not know how to read a rune in a query: put it in a variable first")
			return
		}
	}
	var t Type
	if x, ok := b.X.(*syntax.Ident); ok {
		t = c.columnOf(table, Plain(x.Name)).Type
	}
	if d := c.reads(func() { c.value(b.Y, c.short(b.Y, t)) }); d.Msg != "" {
		c.sqlError(d.Span, d.Code, d.Msg)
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
	case *syntax.Lit, *syntax.StringLit, *syntax.Selector:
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

// comparesRow reports the value that the column of the table is compared with in b, if it is none that a database can hold.
func (c *checker) comparesRow(b *syntax.Binary, table Type) {
	x, ok := b.X.(*syntax.Ident)
	if !ok || b.Op == syntax.KwIs || b.Op == syntax.NotIs {
		return
	}
	if b.Op == syntax.KwIn || b.Op == syntax.NotIn {
		c.comparesList(b.Y)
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
	_, calls := bare(b.Y).(*syntax.Call)
	if c.compound(t) || calls && (wrapped || isA[*Pointer](c.under(u))) {
		c.sqlError(b.Y, "mismatch", "a column can only be compared with a number, a text, a `bool`, an enum or a `time.Time`, not with `"+c.fmt(settle(t))+"`")
	}
}

// comparesList reports x, which a column is looked for in, if it is no list that V can give to a database.
func (c *checker) comparesList(x syntax.Expr) {
	t := c.typeQuietly(x)
	if !known(t) || isA[*syntax.ArrayLit](bare(x)) {
		return
	}
	list, _ := unwrap(t)
	elem := elemOf(c.under(list))
	call, calls := bare(x).(*syntax.Call)
	switch {
	case elem == nil:
		c.sqlError(x, "mismatch", "`in` needs a list, and this is a `"+c.fmt(settle(t))+"`")
	case c.compound(elem):
		c.sqlError(x, "mismatch", "`in` needs a list of numbers or texts, and this is a `"+c.fmt(settle(t))+"`")
	case calls && isA[*syntax.Ident](bare(call.Fn)):
		c.sqlError(x, "sql", "V does not take a list from a function in a query: put it in a variable first")
	}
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
	for _, s := range seen {
		if s == o {
			return false
		}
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
