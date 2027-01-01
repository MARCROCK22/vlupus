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
		if v := x.Vals[i]; !isA[*syntax.BadExpr](v) {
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
		} else if i > 0 && !strings.ContainsAny(src[x.Keys[i-1].End():k.Pos()], ",\n") {
			c.sqlError(k, "syntax", "a comma is missing before this")
		}
		c.filterTerm(k, f)
	}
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
			if missing(b.Cond) {
				c.sqlError(syntax.Span{P: b.P, E: b.P + int32(len("if"))}, "syntax", "this `if` has no condition")
			} else if d := c.reads(func() { c.condition(b.Cond, "if") }); d.Msg != "" {
				c.sqlError(d.Span, d.Code, d.Msg)
			}
			if b.Body == nil {
				return
			}
			last := b.Body.Pos() + 1
			for _, s := range b.Body.Stmts {
				if e, ok := s.(*syntax.ExprStmt); ok {
					if last > b.Body.Pos()+1 && !strings.ContainsAny(c.unit.File.Src[last:e.Pos()], ",\n") {
						c.sqlError(e, "syntax", "a comma is missing before this")
					}
					c.filterTerm(e.X, f)
				}
				last = s.End()
			}
		}
	case *syntax.Ident:
		c.sqlError(x, "sql", "this says nothing of `"+x.Name+"`: "+f.example(x.Name))
	default:
		c.sqlError(x, "sql", "V does not read this in a query: "+f.example("name"))
	}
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
	if !isPath(b.X) {
		c.sqlError(b.X, "sql", "the column goes first, and then what it is compared with")
		return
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
		}
	case syntax.Name:
		if f.table != nil {
			c.looksLike(b, op, f.table)
			return
		}
	}
	if !(f.set && isA[*syntax.If](bare(b.Y))) && c.odd(b.Y) {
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
	if f.table == nil {
		return
	}
	if !f.set {
		c.comparesRow(b, f.table)
		return
	}
	if m.Obj == nil {
		return
	}
	t := c.typeQuietly(b.Y)
	if _, wrapped := unwrap(m.Type); !wrapped && (isNothing(b.Y) || isNull(b.Y)) {
		c.sqlError(b.Y, "mismatch", "the column `"+m.Name+"` is a `"+c.fmt(m.Type)+"`, which always has a value: only one of type `?"+c.fmt(m.Type)+"` can have none")
	} else if !c.compound(m.Type) {
		c.noColumn(b.Y, t, m.Type)
	}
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
