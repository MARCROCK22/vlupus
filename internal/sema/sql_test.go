package sema_test

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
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
struct Pair[T] { id int @[primary; sql: serial]
 value T }
struct User { id int @[primary; sql: serial]
 name string
 age int
 type int
 limit int
 city City
 nick ?string
 active bool
 big ?int }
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
fn sure() !int { return 5 }
fn maybe() ?int { return 5 }
`

const sqlTowns = `module towns
pub struct Town { pub: id int
 name string }
pub struct Box[T] { pub: id int
 v T }
`

// sqlErrors returns what is reported of some blocks of sql, by the block.
func sqlErrors(t *testing.T, cfg project.Config, queries []string) [][]string {
	t.Helper()
	var src strings.Builder
	src.WriteString(sqlHead)
	starts := make([]int, len(queries))
	for i, q := range queries {
		starts[i] = src.Len()
		gives, failed := "!", "!"
		if strings.Contains(q, "()?") {
			gives, failed = "?", " or { panic(err) }"
		}
		fmt.Fprintf(&src, "fn q%d(mut db Town, id int, wanted string, list []int, flag bool, user User, users []User, p &User, h Holder, some Person, texts []string, gives fn () ?int, small i32, smalls []i32) %s { _ = sql db { %s\n }%s }\n",
			i, gives, strings.ReplaceAll(q, `\n`, "\n"), failed)
	}
	dir := vtest.Write(t, "-- main.v --\n"+src.String()+"-- towns/towns.v --\n"+sqlTowns)
	in := cache.New(cfg).Check(filepath.Join(dir, "main.v"))
	out := make([][]string, len(queries))
	for _, d := range in.Diags() {
		if d.Severity != sema.Error {
			continue
		}
		i := len(starts) - 1
		for i > 0 && starts[i] > d.Span.Pos() {
			i--
		}
		out[i] = append(out[i], d.Msg)
	}
	return out
}

// TestSqlDropped asks about the queries of sql.txt, which has what V did with each: there has to be
// an error for each that it refuses, that it leaves out without a word or that always fails.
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
	for i, said := range sqlErrors(t, vtest.Config(), queries) {
		drops := 0
		for _, msg := range said {
			if strings.Contains(msg, "V leaves out ") || strings.Contains(msg, "V may leave out ") {
				drops++
			}
		}
		said = slices.DeleteFunc(said, func(msg string) bool { return strings.HasPrefix(msg, "V does not read `") })
		switch does[i] {
		case "drops":
			if len(said) != 1 {
				t.Errorf("V leaves out `%s`, and this is said: %q", queries[i], said)
			}
		case "fails", "refuses", "garbles":
			if len(said) == 0 || drops > 0 {
				t.Errorf("V %s `%s`, and this is said: %q", does[i], queries[i], said)
			}
		case "writes":
			if len(said) > 0 {
				t.Errorf("V writes `%s`, and this is said: %q", queries[i], said)
			}
		}
	}
}

// TestSqlTold checks what is said of the blocks, and that nothing is of those that V reads.
func TestSqlTold(t *testing.T) {
	const dropped = "V leaves out this whole block of `sql`, and does not tell: "
	alias := "V only takes a struct for a table: it leaves out the queries about `Person`, which is another name of `User`, and does not tell"
	tests := []struct{ query, want string }{
		{"select from Town where id == 1", ""},
		{"select from towns.Box[int]", ""},
		{"select from Person", alias},
		{"insert some into User", ""},
		{"insert user into Person", alias},
		{"select from User join Town on User.city == Town.id", ""},
		{"select from Person join Town on Person.city == Town.id", alias},
		{"select from Nobody", "there is no struct `Nobody`: V leaves out the queries about it, and does not tell"},
		{"select from towns.Box[Nobody]", "unknown type `Nobody`"},
		{"select from towns.Box[int, int]", "`Box` has 1 type parameter, got 2 types"},
		{"select from User[int]", "`User` is no generic struct, and takes no types"},
		{"select from Nobody[int]", "there is no struct `Nobody[int]`: V may leave out the queries about it, and does not tell"},
		{"select from Nobody[Nobody]", "unknown type `Nobody`"},
		{"select from User.City", "there is no struct `User.City`: V leaves out the queries about it, and does not tell"},
		{"create table User.towns[City]", "there is no struct `User.towns[City]`: V leaves out the queries about it, and does not tell"},
		{"create table City . . . User", "there is no struct `City . . . User`: V leaves out the queries about it, and does not tell"},
		{"'' from User where ( id delete from City where id == 1 || age < 3 )", dropped + "it knows no statement that begins with `''`"},
		{"insert h.user into User", ""},
		{"insert h.ref into User", ""},
		{"insert h.list into User", ""},
		{"insert h.maybe into User", dropped + "it only takes a `User` here, and this is a `?User`"},
		{"insert h.user.name into User", dropped + "it only takes a `User` here, and this is a `string`"},
		{"insert h.nothing into User", dropped + "`Holder` has no field or method `nothing`"},
		{"select from User where active == !flag", "V does not read `!` in a query, and does not tell: it takes what follows as it is"},
		{"select from User where id == ~id", "V does not read `~` in a query, and does not tell: it takes what follows as it is"},
		{"select from User where id == 1 && nam == 1", "the table `User` has no column `nam`"},
		{"insert nothing into User", "undefined name `nothing`"},
		{"upsert nothing into User", dropped + "undefined name `nothing`"},
		{"select from User where id == 1 select from City where nam == 1", "the table `City` has no column `nam`"},
		{"select from User where name == 'how to select it'", "?"},
		{"select from User group by age", ""}, // V reads these in another way
		{"select from User union select from User", ""},
	}
	queries := make([]string, len(tests))
	for i, tt := range tests {
		queries[i] = tt.query
	}
	for i, said := range sqlErrors(t, vtest.Config(), queries) {
		got := strings.Join(said, "\n")
		if want := tests[i].want; got != want && (want != "?" || !strings.HasPrefix(got, dropped)) {
			t.Errorf("`%s`: got %q, want %q", queries[i], got, want)
		}
	}
}
