package sema_test

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

const sqlHead = `module main
import towns { Town }
struct City { id int @[primary; sql: serial]
 name string }
struct User { id int @[primary; sql: serial]
 name string
 age int
 type int
 limit int
 city City
 nick ?string
 active bool }
struct Holder { user User
 maybe ?User
 ref &User
 list []User }
type Person = User
enum Color { red }
type Any = int | string
interface Shape { area() int }
fn one() int { return 1 }
fn two(a int, b int) int { return a + b }
`

const sqlTowns = `module towns
pub struct Town { pub: id int
 name string }
pub struct Box[T] { pub: id int
 v T }
`

// sqlWarnings returns what is said of some blocks of sql, by the block, with `error: ` before what
// is one.
func sqlWarnings(t *testing.T, cfg project.Config, queries []string) [][]string {
	t.Helper()
	var src strings.Builder
	src.WriteString(sqlHead)
	starts := make([]int, len(queries))
	for i, q := range queries {
		starts[i] = src.Len()
		fmt.Fprintf(&src, "fn q%d(mut db Town, id int, wanted string, list []int, flag bool, user User, users []User, p &User, h Holder, some Person) ! { _ = sql db { %s\n }! }\n",
			i, strings.ReplaceAll(q, `\n`, "\n"))
	}
	dir := vtest.Write(t, "-- main.v --\n"+src.String()+"-- towns/towns.v --\n"+sqlTowns)
	in := cache.New(cfg).Check(filepath.Join(dir, "main.v"))
	out := make([][]string, len(queries))
	for _, d := range in.Diags() {
		msg := d.Msg
		if d.Severity == sema.Error {
			msg = "error: " + msg
		} else if d.Code != "sql" && d.Code != "no-member" {
			continue
		}
		i := len(starts) - 1
		for i > 0 && starts[i] > d.Span.Pos() {
			i--
		}
		out[i] = append(out[i], msg)
	}
	return out
}

// TestSqlDropped asks about the queries of sql.txt, which has what V did with each: there has to be
// a warning for those that it leaves out without a word, and only for them.
func TestSqlDropped(t *testing.T) {
	b, err := os.ReadFile(filepath.Join("testdata", "sql.txt"))
	if err != nil {
		t.Fatal(err)
	}
	var does, queries []string
	for line := range strings.Lines(strings.ReplaceAll(string(b), "\r\n", "\n")) {
		if what, q, ok := strings.Cut(strings.TrimSuffix(line, "\n"), "\t"); ok {
			does, queries = append(does, what), append(queries, q)
		}
	}
	if len(queries) < 300 {
		t.Fatalf("there are only %d queries", len(queries))
	}
	for i, said := range sqlWarnings(t, vtest.Config(), queries) {
		var drops []string
		for _, msg := range said {
			if strings.HasPrefix(msg, "error: ") {
				if does[i] != "refuses" {
					t.Errorf("V %s `%s`, and there is an error: %s", does[i], queries[i], msg)
				}
			} else if !strings.HasPrefix(msg, "V does not read `") && !strings.Contains(msg, ": V does not tell, and the query fails") {
				drops = append(drops, msg)
			}
		}
		if (does[i] == "drops" || does[i] == "newer") != (len(drops) == 1) {
			t.Errorf("V %s `%s`, and this is said: %q", does[i], queries[i], said)
		}
	}
}

// TestSqlTold checks what is said of the blocks, and that nothing is of those that V reads.
func TestSqlTold(t *testing.T) {
	const dropped = "V leaves out this whole block of `sql`, and may not tell: "
	alias := "V only takes a struct for a table: it leaves out the queries about `Person`, which is another name of `User`, and may not tell"
	tests := []struct{ query, want string }{
		{"select from Town where id == 1", ""},
		{"select from towns.Box[int]", ""},
		{"select from Person", alias},
		{"insert some into User", ""},
		{"insert user into Person", alias},
		{"select from User join Town on User.city == Town.id", ""},
		{"select from Person join Town on Person.city == Town.id", alias},
		{"select from Nobody", "there is no struct `Nobody`: V leaves out the queries about it, and may not tell"},
		{"select from towns.Box[Nobody]", ""},
		{"select from towns.Box[int, int]", ""},
		{"select from User[int]", ""},
		{"select from Nobody[int]", "there is no struct `Nobody[int]`: V may leave out the queries about it, and may not tell"},
		{"select from Nobody[Nobody]", ""},
		{"select from User.City", "there is no struct `User.City`: V leaves out the queries about it, and may not tell"},
		{"create table User.towns[City]", "there is no struct `User.towns[City]`: V leaves out the queries about it, and may not tell"},
		{"create table City . . . User", "there is no struct `City . . . User`: V leaves out the queries about it, and may not tell"},
		{"'' from User where ( id delete from City where id == 1 || age < 3 )", dropped + "it knows no statement that begins with `''`"},
		{"insert h.user into User", ""},
		{"insert h.ref into User", ""},
		{"insert h.list into User", ""},
		{"insert h.maybe into User", dropped + "it only takes a `User` here, and this is a `?User`"},
		{"insert h.user.name into User", dropped + "it only takes a `User` here, and this is a `string`"},
		{"insert h.nothing into User", dropped + "`Holder` has no field or method `nothing`"},
		{"select from User where active == !flag", "V does not read `!` in a query, and does not tell: it takes what follows as it is"},
		{"select from User where id == ~id", "V does not read `~` in a query, and does not tell: it takes what follows as it is"},
		{"select from User where id == 1 && nam == 1", "error: the table `User` has no column `nam`"},
		{"insert nothing into User", "error: undefined name `nothing`"},
		{"upsert nothing into User", dropped + "undefined name `nothing`"},
		{"select from User where id == 1 select from City where nam == 1", "the table `City` has no column `nam`: V does not tell, and the query fails"},
		{"select from User where name == 'how to select it'", "?"},
		{"select from User group by age", "?"},
	}
	queries := make([]string, len(tests))
	for i, tt := range tests {
		queries[i] = tt.query
	}
	for i, said := range sqlWarnings(t, vtest.Config(), queries) {
		got := strings.Join(said, "\n")
		if want := tests[i].want; got != want && (want != "?" || !strings.HasPrefix(got, dropped)) {
			t.Errorf("`%s`: got %q, want %q", queries[i], got, want)
		}
	}
}

// TestSqlOfOtherVersions checks that the warnings are only given if the V that is installed does
// what they tell.
func TestSqlOfOtherVersions(t *testing.T) {
	queries := []string{
		"select from User limit 1 + 1",
		"select from User group by age",
		"select from User union select from User",
	}
	for _, tt := range []struct{ name, orm, want string }{
		{"0.5.3", "return t.sql_fallback_value(id)", "true true true"},
		{"later", "// try_full_sql\nreturn t.sql_fallback_value(id)", "true false false"},
		{"one that tells", "t.error('it is not known')", "false false false"},
		{"one without that file", "", "false false false"},
	} {
		cfg := vtest.Config()
		root := t.TempDir()
		if err := os.CopyFS(root, os.DirFS(cfg.VRoot)); err != nil {
			t.Fatal(err)
		}
		cfg.VRoot = project.Clean(root)
		path := filepath.Join(root, "vlib", "v", "transform", "orm.v")
		if err := os.WriteFile(path, []byte(tt.orm), 0o644); err != nil {
			t.Fatal(err)
		}
		if tt.orm == "" {
			if err := os.Remove(path); err != nil {
				t.Fatal(err)
			}
		}
		var got []string
		for _, said := range sqlWarnings(t, cfg, queries) {
			got = append(got, fmt.Sprint(len(said) > 0))
		}
		if s := strings.Join(got, " "); s != tt.want {
			t.Errorf("V %s: got %s, want %s", tt.name, s, tt.want)
		}
	}
}
