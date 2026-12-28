package ide_test

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// offers completes at the ¦ of some code. The names in yes must be offered, each with its
// kind and detail if they follow it, and those in no must not.
type offers struct{ code, yes, no string }

func (c offers) check(t *testing.T, file, rest string) {
	t.Helper()
	code, after, _ := strings.Cut(c.code, "¦")
	dir := vtest.Write(t, "-- "+file+" --\n"+rest+code+after+"\n")
	got := map[string][]string{}
	if list := ide.Complete(cache.New(vtest.Config()), filepath.Join(dir, file), len(rest)+len(code)); list != nil {
		for _, it := range list.Items {
			got[it.Label] = append(got[it.Label], strings.TrimSpace(kindNames[it.Kind]+" "+it.Detail))
		}
	}
	for _, want := range strings.Split(c.yes, ", ") {
		name, what, said := strings.Cut(want, ": ")
		found := got[name] != nil && !said
		for _, g := range got[name] {
			found = found || g == what
		}
		if want != "" && !found {
			t.Errorf("%s\n%s is offered as %q", c.code, want, got[name])
		}
	}
	for _, name := range strings.Fields(c.no) {
		if got[name] != nil {
			t.Errorf("%s\n%s must not be offered", c.code, name)
		}
	}
}

var kindNames = map[ide.ItemKind]string{
	ide.KindMethod: "method", ide.KindFunction: "function", ide.KindField: "field", ide.KindVariable: "variable", ide.KindModule: "module",
	ide.KindKeyword: "keyword", ide.KindEnumMember: "value", ide.KindConstant: "constant", ide.KindStruct: "struct", ide.KindType: "type",
}

// TestOffersAfterDot completes a name that is not written yet in the middle of code.
func TestOffersAfterDot(t *testing.T) {
	const rest = `module main

import net.http

enum Color {
	red
	blue
}

struct Point {
	x int
	tags []string
	color Color
}

fn (p Point) where() Point {
	return p
}

`
	for _, c := range []offers{
		{"fn f(p Point) {\n\tprintln(p.¦.len)\n}", "x: field int, where", "println"},
		{"fn f(p Point) {\n\tprintln(p.where().¦.tags)\n}", "x, where", "println"},
		{"fn f(p Point) {\n\tif p.¦ in [1, 2] {}\n}", "x, tags", "println"},
		{"fn f(p Point) {\n\tif p.¦ is Point {}\n}", "x, tags", "println"},
		{"fn f(p Point) {\n\ty := p.¦ or { return }\n}", "x, tags", "println"},
		{"fn f(p Point) {\n\ty := p.¦ as int\n}", "x, tags", "println"},
		{"fn f(p Point) {\n\tif p.color == .¦ {}\n}", "red, blue", "x"},
		{"fn f(p Point) {\n\tif p.¦ {}\n}", "x, tags", "println"},
		{"fn f(p Point) {\n\tx := http.¦{}\n}", "Response", "println"},
		{"fn f(p Point, a []int) {\n\tx := a[p.¦..2]\n}", "x, tags", "println"},
		{"fn f(p Point, a []int) {\n\tx := a[1 + p.¦..]\n}", "x, tags", "println"},
		{"fn f(p Point, a []int) {\n\tx := a[1..p.¦]\n}", "x, tags", "println"},
	} {
		c.check(t, "main.v", rest)
	}
}
