package ide_test

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestSignatures checks which call is described at each ¦, and which parameter is written
// there, between « and ».
func TestSignatures(t *testing.T) {
	const rest = `module main

fn add(a int, b int) int {
	return a + b
}

fn each(list []int, f fn (x int), last string) {}

struct Box[T] {}

fn (b Box[T]) put(name string, val T) {}

struct Pair {}

fn (p Pair) put(name string, val int) {}

type One = Box[int] | Pair

const one = One(Pair{})

struct Login {
	host string
	user string
}

@[params]
struct Pool {}

fn connect(to Login, pool Pool, tries int) {}

fn grow(shared list []string, by int) {}

fn missing(list []&Absent) []&Absent {
	return list
}

fn anonymous(p struct { x int }, mut list []string, more ...string) {}

`
	for code, want := range map[string]string{
		"add(¦)":                                              "fn add(«a int», b int) int",
		"add(1, ¦)":                                           "fn add(a int, «b int») int",
		"add(1¦, 2)":                                          "fn add(«a int», b int) int",
		"add(1, 2¦)":                                          "fn add(a int, «b int») int",
		"add(\n\t\t1\n\t\t¦2\n\t)":                            "fn add(a int, «b int») int",
		"add(add(¦1, 2), 3)":                                  "fn add(«a int», b int) int",
		"add(add(1, 2)¦, 3)":                                  "fn add(«a int», b int) int",
		"add(1, if true { 2 } else { 3 }¦)":                   "fn add(a int, «b int») int",
		"add(1, if true { ¦2 } else { 3 })":                   "",
		"add(int(¦3), 4)":                                     "fn add(«a int», b int) int",
		"add(unknown(¦3), 4)":                                 "",
		"add(1, nothing() or { 2 }¦)":                         "fn add(a int, «b int») int",
		"each([1], fn (x int) {}¦, '')":                       "fn each(list []int, «f fn (x int)», last string)",
		"each([1], fn (x int) {\n\t\t¦\n\t}, '')":             "",
		"[1].filter(¦it > 0)":                                 "fn filter(«predicate fn (voidptr) bool») []int",
		"[1].sort(¦a < b)":                                    "fn sort(«callback fn (voidptr, voidptr) int»)",
		"[1].sort_with_compare(¦)":                            "fn sort_with_compare(«callback fn (&int, &int) int»)",
		"[1].contains(¦1)":                                    "fn contains(«value int») bool",
		"Box[int]{}.put('a', ¦1)":                             "fn put(name string, «val int»)",
		"Box{}.put('a', ¦1)":                                  "fn put(name string, «val T»)",
		"match one {\n\t\tBox[int], Pair { one.put(¦) }\n\t}": "fn put(«name string», val int)",
		"connect(host: 'a', user: 'b'¦)":                      "fn connect(«to Login», pool Pool, tries int)",
		"connect(host: 'a', ¦)":                               "fn connect(«to Login», pool Pool, tries int)",
		"connect(host: 'a', user: 'b', Pool{}¦, 3)":           "fn connect(to Login, «pool Pool», tries int)",
		"connect(Login{}, ¦)":                                 "fn connect(to Login, «pool Pool», tries int)",
		"grow(shared names, ¦2)":                              "fn grow(shared list []string, «by int»)",
		"missing(¦)":                                          "fn missing(«list []&Absent») []&Absent",
		"anonymous(¦)":                                        "fn anonymous(«p struct { x int }», mut list []string, more ...string)",
		"anonymous(x, mut y, 'a', 'b'¦)":                      "fn anonymous(p struct { x int }, mut list []string, «more ...string»)",
	} {
		before, after, _ := strings.Cut(rest+"fn f() {\n\t"+code+"\n}\n", "¦")
		path := filepath.Join(vtest.Write(t, "-- main.v --\n"+before+after), "main.v")
		got := ""
		if s := ide.SignatureHelp(cache.New(vtest.Config()), path, len(before)); s != nil {
			got = s.Label
			if len(s.Params) > 0 {
				p := s.Params[s.Active]
				got = got[:p[0]] + "«" + got[p[0]:p[1]] + "»" + got[p[1]:]
			}
		}
		if got != want {
			t.Errorf("%s\n got %s\nwant %s", code, got, want)
		}
	}
}
