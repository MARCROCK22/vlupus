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

// stmtRules reports what V does not take in the statement s about some tables. of is the type of the first column that it names.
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
	if s.Verb == "update" {
		for _, set := range s.Sets {
			x, ok := set.X.(*syntax.Ident)
			if !ok {
				continue
			}
			if o := c.columnOf(tables[0], Plain(x.Name)).Obj; o == nil {
				continue
			} else if o.HasAttr("immutable") || o.HasAttr("sql_insert_only") {
				c.sqlError(x, "immutable", "`"+x.Name+"` only gets a value when the row is inserted, for it is `@[immutable]`")
			} else if o.HasAttr("fkey") {
				c.sqlError(x, "sql", "`"+x.Name+"` is no column of `"+c.fmt(tables[0])+"`: what it holds is in a table of its own, and has to be updated there")
			}
		}
	}
	for _, x := range s.Values {
		if u, ok := x.(*syntax.Unary); !ok && !isA[*syntax.Ident](x) && !isA[*syntax.Lit](x) || ok && u.Op != syntax.Minus {
			continue
		}
		before := strings.TrimRight(c.unit.File.Src[:x.Pos()], " \t\r\n")
		if n, ok := c.constInt(x); ok && n < 0 && strings.HasSuffix(before, "limit") {
			c.sqlError(x, "range", "the `limit` of a query cannot be negative")
		}
	}
	for _, b := range s.Tests {
		c.comparesRow(b, tables[0])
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
	if !ok || b.Op == syntax.KwIn || b.Op == syntax.NotIn || b.Op == syntax.KwIs || b.Op == syntax.NotIs {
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
