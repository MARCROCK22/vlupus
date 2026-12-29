package ide_test

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestUnfinished checks what is offered at the | while commas are missing, or the name after
// a dot, which V looks for in the next line.
func TestUnfinished(t *testing.T) {
	const decls = `module main

struct Cart {
	total int
}

enum Color {
	red
	green
}

fn send(cart Cart, color Color, count int) {}

@[params]
struct Look {
	color Color
	count int
}

fn paint(look Look) {}

fn f(c Cart) {
	mut color := Color.red
	`
	at := func(code string) (*cache.Snapshot, string, int) {
		src := decls + code + "\n}\n"
		off := strings.IndexByte(src, '|')
		path := filepath.Join(vtest.Write(t, "-- main.v --\n"+src[:off]+src[off+1:]), "main.v")
		return cache.New(vtest.Config()), path, off
	}
	for code, want := range map[string]string{
		"send(c Color.|)":                         "red",
		"send(c, .red c.|)":                       "total",
		"send(c, .r|)":                            "red",
		"paint(color: .|\n\t\tcount: 1)":          "green",
		"send(c, .red, c.|\n\tprintln(c)":         "total",
		"a := [c.total c.|]":                      "total",
		"a := {'b' c.|}":                          "total",
		"c.|\n\tprintln(c)":                       "total",
		"c.|\n\tcolor = .green":                   "total",
		"c.|\n\ta, b := 1, 2":                     "total",
		"c.t|\n\tprintln(c)":                      "total",
		"if c.|\n\t\tprintln(c)":                  "total",
		"color = .|\n\tprintln(c)":                "green",
		"color = Color.|\n\treturn":               "green",
		"match color {\n\t\t.|\n\t\telse {}\n\t}": "green",
		"color = .|\n\tn++":                       "green",
		"assert color == .| && !true":             "green",
		"assert color == .| || (c.total == 1)":    "green",
		"other := (.| | color)":                   "green",
		"color = .|\n\tn[0]":                      "green",
		"assert .| == color":                      "green",
		"$for x in Cart.fields {\n\t\t$if x.| is $int {\n\t\t}\n\t}":                           "name",
		"$for x in Cart.fields {\n\t\t$match $int {\n\t\t\tx.| {}\n\t\t\t$else {}\n\t\t}\n\t}": "name",
		"all := [color]\n\tprintln(all.any(it == .| && it.str() == 'a'))":                      "green",
		"all := [color]\n\tprintln(all.filter(it == . && it.|))":                               "str",
		"$for x in Cart.fields {\n\t\t$if x.| == 'a' && !x.is_mut {\n\t\t}\n\t}":               "name",
	} {
		s, path, off := at(code)
		for _, when := range []string{"", " once it has been checked"} {
			c := ide.Complete(s, path, off)
			if c == nil || !slices.ContainsFunc(c.Items, func(it ide.Choice) bool { return it.Label == want }) {
				t.Errorf("%q does not offer %s%s", code, want, when)
			}
			s.Check(path).Diags()
		}
	}
	for code, want := range map[string]int{
		"send(|c Color.red)":             0,
		"send(c| Color.red)":             0,
		"send(c |Color.red)":             1,
		"send(c Color.red|)":             1,
		"send(c Color.red 3|)":           2,
		"send(c\n\t\tColor.red\n\t\t3|)": 2,
		"send(c,|)":                      1,
		"send(c Color.red, |)":           2,
		"send(c, |\n\tprintln(c)":        1,
	} {
		s, path, off := at(code)
		if h := ide.SignatureHelp(s, path, off); h == nil || h.Active != want {
			t.Errorf("%q is at %+v, not at the parameter %d", code, h, want)
		}
	}
}
