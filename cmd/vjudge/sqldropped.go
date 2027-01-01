package main

import (
	"context"
	"fmt"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// V leaves out a block of sql that it does not understand and says nothing, but its C has no
// query then. vlupus has to report these, and none that V writes, if it does not say that they always
// fail. The queries are good ones with some of their words changed. It also reports what is wrong in those that V
// swallows or only finds in its C, so its errors only count against it where nothing was changed.
func init() {
	tracks["sql-dropped"] = func(c *corpus, r *report) error {
		const programs, each = 1600, 60 // in all the parts
		dir, err := os.MkdirTemp("", "judge")
		if err != nil {
			return err
		}
		defer os.RemoveAll(dir)
		v := compiler{root: c.root, longest: usual}
		s := cache.New(project.Detect(c.root))
		cache.Parallel(programs, func(i int) {
			if !c.mine(strconv.Itoa(i)) {
				return
			}
			if !c.until.IsZero() && time.Now().After(c.until) {
				r.late("queries that there was no time for", each)
				return
			}
			rnd := rand.New(rand.NewPCG(uint64(i), 1))
			var list []string
			for len(list) < each {
				list = append(list, queryLike(rnd))
			}
			judgeDropped(r, s, v, filepath.Join(dir, fmt.Sprintf("p%d", i)), list)
		})
		return nil
	}
}

const droppedHead = `module main
import db.sqlite
struct City { id int @[primary; sql: serial]
 name string }
struct User { id int @[primary; sql: serial]
 name string
 age int
 type int
 limit int
 town int
 nick ?string
 active bool }
struct Rec[T] { id int @[primary; sql: serial]
 name string
 data T @[skip] }
enum Color { red }
fn one() int { return 1 }
fn two(a int, b int) int { return a + b }
`

var goodQueries = strings.Split(`select from User where id == 1
select from User where name == 'a b' && age > 3 order by age desc limit 5 offset 2
select id , name from User where id != id
select distinct name from User where active == true
select count from User where age >= 18 || name like '%a%'
select sum ( age ) from User
select max ( age ) from User where id in list
select from User where nick is none && active == flag
select from User where nick !is none
select from User where id in [ 1 , 2 , 3 ] && name in [ 'a' , 'b' ]
select from User where ( id == 1 || age < 3 ) && town == user . town
select from User join City on User . town == City . id where age > 1 order by age
select User . name , City . name from User left join City on User . town == City . id
select from User where name == wanted + 'x' limit one ( )
select from User where id == two ( 1 , 2 ) order by id asc
insert user into User
upsert user into User
insert users into User
update User set name = 'x' , age = 3 where id == id
update User set age = age + 1 , active = false where name ilike 'a%'
update User set nick = none where id == users [ 0 ] . id
delete from User where id == 1 && active == !flag
delete from City where id not in list
create table User
drop table City
dynamic select from User where where
select from User where id == 1 select from City where name == 'x'
insert user into User select from User where id == -1
create table City create table User
select from Rec[City] where id == 1 order by name
insert rec into Rec[City]
create table Rec[City]
select from Rec[Nobody] limit 1
delete from Nobody[City] where id == 1`, "\n")

// takenWrong are the good queries with something that V takes, and that does not work.
var takenWrong = []string{
	"select User . name , City . name from User left join City on User . town == City . id", // it only gives the columns of User
	"select from User where name == wanted + 'x' limit one ( )",                             // its C does not call it
	"dynamic select from User where where",                                                  // which is no variable
	"select from Rec[Nobody] limit 1",                                                       // which is no type
}

var sqlPieces = strings.Fields(`select from where order by limit offset and or in not like ilike is none join left on asc desc distinct count sum
	insert into update set delete create table drop upsert dynamic User City Nobody Color Rec[City] Rec[Nobody] Nobody[City] User[City] Rec[City,City] id name age type limit town nick active id wanted list flag
	user users rec one two where 1 2 1.5 'a' '' "b" 'it''s' true false , , ( ) [ ] = == != < >= && || ! - + * / . ; group having union`)

var sqlTexts = []string{"'how to select it'", "'a , b'", "'a, b'", "'x where y'", "'(a)'", "'a ) b'", "'x and y'", "' '", "'a = b'", "'${wanted}'", "'100 %'"}

// queryLike returns a good query with up to three changes.
func queryLike(rnd *rand.Rand) string {
	words := splitQuery(goodQueries[rnd.IntN(len(goodQueries))])
	piece := func() string {
		if rnd.IntN(8) == 0 {
			return sqlTexts[rnd.IntN(len(sqlTexts))]
		}
		return sqlPieces[rnd.IntN(len(sqlPieces))]
	}
	for range rnd.IntN(4) {
		i := rnd.IntN(len(words))
		switch rnd.IntN(6) {
		case 0:
			if len(words) > 1 {
				words = slices.Delete(words, i, i+1)
			}
		case 1:
			words = slices.Insert(words, i, piece())
		case 2:
			words[i] = piece()
		case 3:
			j := rnd.IntN(len(words))
			words[i], words[j] = words[j], words[i]
		case 4:
			words = slices.Insert(words, i, words[i])
		case 5: // a part of another one
			other := splitQuery(goodQueries[rnd.IntN(len(goodQueries))])
			from := rnd.IntN(len(other))
			words = slices.Insert(words, i, other[from:from+rnd.IntN(min(6, len(other)-from))+1]...)
		}
	}
	if !slices.ContainsFunc(words, func(w string) bool { return w != ";" }) { // there is nothing to leave out
		return goodQueries[0]
	}
	return strings.Join(words, " ")
}

var queryWord = regexp.MustCompile(`'[^']*'|\S+`)

func splitQuery(q string) []string { return queryWord.FindAllString(q, -1) }

var (
	saidIn    = regexp.MustCompile(`(?m)^\S*q\.v:(\d+):\d+: error: (.*)`)
	writtenIn = regexp.MustCompile(`new_query|v_sql_create_table|v_sql_drop`)
)

// judgeDropped asks V and vlupus about some queries, each in a function of its own.
func judgeDropped(r *report, s *cache.Snapshot, v compiler, dir string, list []string) {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		r.bad("no folder", dir, "%v", err)
		return
	}
	path, out := filepath.Join(dir, "q.v"), filepath.Join(dir, "q.c")
	first := strings.Count(droppedHead, "\n") + 1 // the line of the first query
	source := func(without map[int]string) string {
		var b strings.Builder
		b.WriteString(droppedHead)
		for i, q := range list {
			if _, ok := without[i]; ok {
				q = "create table City"
			}
			fmt.Fprintf(&b, "fn q%d(mut db sqlite.DB, id int, wanted string, list []int, flag bool, user User, users []User, rec Rec[City]) ! { _ = sql db { %s }! }\n", i, q)
		}
		b.WriteString("fn main() { mut db := sqlite.connect(':memory:')!\n u := User{}\n")
		for i := range list {
			fmt.Fprintf(&b, " q%d(mut db, 1, 'a', [1], true, u, [u], Rec[City]{})!\n", i)
		}
		b.WriteString("}\n")
		return b.String()
	}
	refused, text := map[int]string{}, ""
	for range list {
		if err := os.WriteFile(path, []byte(source(refused)), 0o644); err != nil {
			r.bad("no file", path, "%v", err)
			return
		}
		ctx, cancel := context.WithTimeout(context.Background(), v.longest)
		cmd := exec.CommandContext(ctx, filepath.Join(v.root, "v"), "-gc", "none", "-no-skip-unused", "-o", out, path)
		cmd.Env = append(os.Environ(), "VCOLORS=never", "VMODULES="+filepath.Join(v.root, "none"))
		said, err := cmd.CombinedOutput()
		cancel()
		b, _ := os.ReadFile(out)
		if text = string(b); text != "" {
			break
		}
		n := len(refused)
		for _, m := range saidIn.FindAllStringSubmatch(string(said), -1) {
			line, _ := strconv.Atoi(m[1])
			if i := line - first; i >= 0 && i < len(list) && refused[i] == "" {
				refused[i] = m[2]
			}
		}
		if len(refused) == n && len(list) == 1 {
			r.skip("queries after which V does not read the rest of the file", 1, list[0]+": "+general(refusal(string(said))+fmt.Sprint(err)))
			return
		}
		if len(refused) == n { // it is one of them
			judgeDropped(r, s, v, dir+"a", list[:len(list)/2])
			judgeDropped(r, s, v, dir+"b", list[len(list)/2:])
			return
		}
	}
	if err := os.WriteFile(path, []byte(source(nil)), 0o644); err != nil {
		r.bad("no file", path, "%v", err)
		return
	}
	in := s.Check(path)
	f := s.File(path)
	wrong, left, fails, other := map[int]string{}, map[int]string{}, map[int]string{}, map[int]bool{}
	for _, e := range f.Unit().File.Errors() {
		if e.Msg != "" { // V does not go on
			line, _ := f.Lines().Position(int(e.Pos))
			wrong[int(line)+1-first] = e.Msg
		}
	}
	for _, d := range in.Diags() {
		line, _ := f.Lines().Position(d.Span.Pos())
		switch i := int(line) + 1 - first; {
		case d.Severity != sema.Error:
		case strings.HasPrefix(d.Msg, "V does not read `"):
			other[i] = true
		case strings.Contains(d.Msg, "V leaves out ") || strings.Contains(d.Msg, "V may leave out "):
			left[i] = d.Msg
		case strings.Contains(d.Msg, "always fails"):
			fails[i] = d.Msg
		default:
			wrong[i] = d.Msg
		}
	}
	full := map[int]bool{} // what V reads in another way
	for _, d := range f.Unit().File.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			if x, ok := n.(*syntax.Sql); ok && x.Full {
				line, _ := f.Lines().Position(x.Pos())
				full[int(line)+1-first] = true
			}
			return true
		})
	}
	for i, q := range list {
		at := fmt.Sprintf("%s:%d:1", filepath.Base(dir), i)
		if why := refused[i]; why != "" {
			switch {
			case wrong[i] != "" || fails[i] != "":
				r.ok("queries that both refuse", 1)
			case left[i] != "":
				r.miss("V refuses it, and vlupus says that it leaves it out: "+general(why), at, "%s: %s", q, left[i])
			default:
				r.miss("V refuses it: "+general(why), at, "%s", q)
			}
			continue
		}
		body := bodyInC(text, fmt.Sprintf("q%d", i))
		written := writtenIn.MatchString(body)
		switch {
		case body == "":
			r.bad("a function that is not in the C", at, "%s", q)
		case wrong[i] != "" && slices.Contains(goodQueries, q) && !slices.Contains(takenWrong, q):
			r.bad("an error where V has none: "+general(wrong[i]), at, "%s", q)
		case wrong[i] != "":
			r.tell("errors about what V takes", 1)
		case written && left[i] != "":
			r.bad("a query that V writes, and vlupus says that it leaves it out", at, "%s: %s", q, left[i])
		case written && fails[i] != "":
			r.tell("queries that V writes and that always fail", 1)
		case written:
			r.ok("queries that V writes", 1)
		case full[i] && left[i] == "":
			r.skip("queries that V leaves out, with something of a full query", 1)
		case left[i] == "" && other[i]:
			r.ok("queries that V leaves out, with a word that it does not read", 1)
		case left[i] == "":
			r.bad("nothing about a query that V leaves out", at, "%s", q)
		default:
			r.ok("queries that V leaves out", 1)
		}
	}
}

// bodyInC returns what a function of the program has in the C, "" if it is not there.
func bodyInC(c, name string) string {
	for at := 0; ; {
		i := strings.Index(c[at:], name+"(")
		if i < 0 {
			return ""
		}
		at += i + len(name)
		if end := partner(c, at+1); strings.HasPrefix(c[end:], ") {") {
			body, _, _ := strings.Cut(c[end:], "\n}")
			return body
		}
	}
}
