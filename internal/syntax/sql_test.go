package syntax

import (
	"fmt"
	"strings"
	"testing"
)

// query writes the statements of the block of sql in src, a part after the other.
func query(f *File, src string) string {
	var out []string
	part := func(name string, n ...Node) {
		for _, n := range n {
			out = append(out, fmt.Sprintf("%s %s", name, src[n.Pos():n.End()]))
		}
	}
	each := func(name string, list []Expr) {
		for _, x := range list {
			part(name, x)
		}
	}
	tests := func(name string, list []*Binary) {
		for _, b := range list {
			out = append(out, fmt.Sprintf("%s %s %s %s", name, src[b.X.Pos():b.X.End()], b.Op, src[b.Y.Pos():b.Y.End()]))
		}
	}
	var find func(n Node) bool
	find = func(n Node) bool {
		s, ok := n.(*SqlStmt)
		if !ok {
			return true
		}
		verb := s.Verb
		if s.Dynamic {
			verb = "dynamic " + verb
		}
		out = append(out, strings.TrimSpace(verb+" "+s.Gives))
		if s.Table != nil {
			part("table", s.Table)
		}
		each("join", s.Joined)
		each("column", s.Columns)
		each("by", s.By)
		tests("set", s.Sets)
		tests("test", s.Tests)
		each("data", s.Data)
		each("value", s.Values)
		if s.Name != nil {
			part("called", s.Name)
		}
		for _, x := range s.Inner {
			out = append(out, "(")
			Walk(x, find)
			out = append(out, ")")
		}
		return false
	}
	for _, d := range f.Decls {
		Walk(d, find)
	}
	return strings.Join(out, "; ")
}

func TestSql(t *testing.T) {
	for _, tt := range [][2]string{
		{"create table User\ndrop table mod.User", "create; table User; drop; table mod.User"},
		{"insert a into User\nupsert b into User", "insert; table User; value a; upsert; table User; value b"},
		{"insert delete into User\nselect from User limit limit offset offset", "insert; table User; value delete; select; table User; value limit; value offset"},
		{"select from User limit order by age", "select; table User; by age"},
		{"select from User", "select; table User"},
		{"select from Row[int] where id == 1", "select; table Row[int]; test id == 1"},
		{"select distinct name, User.age from User", "select; table User; column name; column User.age"},
		{"select count from User where age > 3", "select count; table User; test age > 3"},
		{"select sum(age) from User", "select sum; table User; column age"},
		{"select from User where age > 3 && name == wanted order by age desc limit n offset 2",
			"select; table User; by age; test age > 3; test name == wanted; value n; value 2"},
		{"select from User where (a == b.c(d) || e != -1) and f !in [1, 2] or type == .g",
			"select; table User; test a == b.c(d); test e != -1; test f !in [1, 2]; test type == .g"},
		{"select from User where name like 'a%' && nick is none && age !is none",
			"select; table User; test name name 'a%'; test nick is none; test age !is none"},
		{"select from User where id == f() or { 1 } && age == x + 1",
			"select; table User; test id == f() or { 1 }; test age == x + 1"},
		{"select from User left join City on User.city == City.id where City.name == 'x' order by User.age",
			"select; table User; join City; column User.city; column City.id; by User.age; test City.name == 'x'"},
		{"update User set age = age + 1, name = 'a' where id == 1\nselect from User",
			"update; table User; set age = age + 1; set name = 'a'; test id == 1; select; table User"},
		{"update User set name = rows.name where id == rows.id", "update; table User; set name = rows.name; test id == rows.id"},
		{"dynamic select from User where filter limit 1", "dynamic select; table User; data filter; value 1"},
		{"dynamic update User set data where id == 1", "dynamic update; table User; test id == 1; data data"},
		{"dynamic select from User where {\nif a { b == c },\nd > 1\n} order by e", "dynamic select; table User; by e; data {\nif a { b == c },\nd > 1\n}"},
		{"dynamic select from User where if a > 0 { b == c },\nd > 1 order by e", "dynamic select; table User; by e; test d > 1; data if a > 0 { b == c }"},
		{"dynamic update User set if a { b = c } where if d { e == 1 }", "dynamic update; table User; data if a { b = c }; data if d { e == 1 }"},
		{"dynamic select from User where if { a > 0 { b == c } }", "dynamic select; table User; data if; data { a > 0 { b == c } }"},
		{"dynamic select from User { where if a > 0 { b == c }\n} order by e", "dynamic select; table User; by e; data if a > 0 { b == c }"},
		{"dynamic select from User where where", "dynamic select; table User; data where"},
		{"select from User where limit > 3 limit 5", "select; table User; test limit > 3; value 5"},
		{"select from User order by limit limit 5", "select; table User; by limit; value 5"},
		{"select from User order by limit desc", "select; table User; by limit"},
		// Queries with others inside, groups and unions.
		{"select name from User where id in (select id from City where name == 'a' limit 1) && age > 2 order by age\nselect from User",
			"select; table User; column name; by age; test id in (select id from City where name == 'a' limit 1); test age > 2; (; " +
				"select; table City; column id; test name == 'a'; value 1; ); select; table User"},
		{"select from User where not exists (select from City where id == 1) or !(age == 2)", "select; table User; test age == 2; (; select; table City; test id == 1; )"},
		{"with a as (select id from User), b as (select from City) select count from a where id > 1",
			"select count; table a; test id > 1; (; select; table User; column id; called a; ); (; select; table City; called b; )"},
		{"select name, count from User where age > 1 group by name, User.age having count > 1 order by name desc, age limit 2",
			"select; table User; column name; column count; column name; column User.age; column age; by name; test age > 1; test count > 1; value 2"},
		{"select from User where age == 1 union all select from City order by random() limit 1\nselect from User",
			"select; table User; test age == 1; (; select; table City; value 1; ); select; table User"},
		{"select from User join (select id from City) as c on c.id == User.city where age > 1",
			"select; table User; column c.id; column User.city; test age > 1; (; select; table City; column id; )"},
		{"select from User where group == having && union == 1 && having > except limit 1", "select; table User; test group == having; test union == 1; test having > except; value 1"},
		{"select from User where id in (select", "select; table User; test id in (select; (; select; )"},
		{"with a as (select id from User)", "; (; select; table User; column id; called a; )"},
		{"with a as (", ""},
		// Half written.
		{"select from User order by limit 5", "select; table User; value 5"},
		{"select from", "select"},
		{"select from User where", "select; table User"},
		{"select from User where na", "select; table User; column na"},
		{"select from User where name ==", "select; table User; test name == "},
		{"select from User where name == && age == 1", "select; table User; test name == ; test age == 1"},
		{"select from User where name == (a\nselect from City", "select; table User; test name == (a; select; table City"},
		{"select from User where name == a()[0]..b() && age == 1", "select; table User; test name == a()[0]..b(); test age == 1"},
		{"update User set\nselect from User", "update; table User; select; table User"},
		{"update User set age =", "update; table User; set age = "},
		{"insert\nselect from User", "insert; select; table User"},
	} {
		src := in("a := sql db {\n" + tt[0] + "\n}!\nb := 1")
		f := parseOK(t, src)
		if got := query(f, src); got != tt[1] {
			t.Errorf("%q gives\n%s\nnot\n%s", tt[0], got, tt[1])
		}
		if n := len(body(f, "f")); n != 2 {
			t.Errorf("%q leaves %d statements, not 2", tt[0], n)
		}
	}
}

// TestSqlLost tells the blocks that V writes a query for, or refuses to, from those that it
// leaves out without a word. It was asked to build a program with each.
func TestSqlLost(t *testing.T) {
	const wrong = "dynamic select from User where { nothing == 1 }"
	for src, lost := range map[string]bool{
		"dynamic select from User where { if a > 0 { age >= a }, name == b } order by id": false,
		"dynamic select from User where if a > 0 { age >= a }, name == b order by id":     false,
		"dynamic select from User where name == b, age >= a limit 2":                      false,
		"dynamic update User set age = a, name = b where if a > 0 { id == 1 }":            false,
		"dynamic select from User where if { a > 0 { age >= a } } order by id":            false,
		wrong:                                 false,
		wrong + " order id":                   true,
		wrong + " order by":                   true,
		wrong + " limit":                      true,
		wrong + " limit 1 where { age == 1 }": true, // it only looks at the last one
		wrong + "\nselect from":               true,
		"select from\n" + wrong:               true,
		"dynamic select from User word where { nothing == 1 }":                       true,
		"dynamic select from User { where if a > 0 { age >= a }\n} order by id":      true,
		"dynamic update User { set { nothing == 1 } where id == 1 }":                 true,
		"dynamic select from User where { if a { nothing == 1 } else { age == 1 } }": true,
	} {
		f := parseOK(t, in("a := sql db {\n"+src+"\n}!"))
		Walk(f.Decls[0], func(n Node) bool {
			if x, ok := n.(*Sql); ok && x.Lost != lost {
				t.Errorf("%q: lost is %v", src, x.Lost)
			}
			return true
		})
	}
}
