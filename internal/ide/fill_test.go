package ide_test

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestFill gives the fields that are missing at the ¦.
func TestFill(t *testing.T) {
	const head = "module main\n\nimport things\n\nenum Side {\n\tleft\n\tright\n}\n\n@[flag]\nenum Bits {\n\tone\n}\n\nstruct P {\n\tx int\n\ty int\n}\n\n" +
		"struct Named {\n\tname string\n}\n\nstruct Card {\n\tNamed\n\tside Side\n\tat   &P\n}\n\n" +
		"struct Many {\n\ta []int\n\tb map[string]P\n\tc ?P\n\td Bits\n\te fn ()\n}\n\n" +
		"fn count() int {\n\treturn 1\n}\n\nstruct Defaults {\n\ta int = -1\n\tb string = 'x'\n\tc int = count()\n\td Side = .right\n\te int @[deprecated]\n}\n\n" +
		"type Maybe = ?int\n\nstruct Odd {\n\tn Maybe\n\ts string\n}\n\nstruct Holder {\n\th things.Hidden\n\tn int\n}\n\n" +
		"union U {\n\ta int\n\tb f64\n}\n\nstruct Box[T] {\n\tv T\n\tn int\n}\n\n@[params]\nstruct Style {\n\tbold bool\n\tsize int\n}\n\n" +
		"struct Pin {\n\tp &P = 0\n\tn int\n}\n\n@[heap]\nstruct Heap {\n\tp &P = 0\n}\n\ntype Mine = things.Half\n\n" +
		"$if fast ? {\n\tstruct Twin {\n\t\ta int\n\t}\n} $else {\n\tstruct Twin {\n\t\tc int\n\t}\n}\n\n" +
		"fn draw(s string, o Style) {}\n\nfn plain(p P) {}\n\nfn many(o Many) {}\n\nfn fit[T](v T, o Style) {}\n\n"
	for _, c := range []struct{ code, title, want string }{
		{"p := P{¦}", "P", "p := P{ x: 0, y: 0 }"},
		{"p := ¦P{}", "P", "p := P{ x: 0, y: 0 }"},
		{"p := P{}¦", "P", "p := P{ x: 0, y: 0 }"},
		{"p := P{ x: 1¦ }", "P", "p := P{ x: 1, y: 0 }"},
		{"p := P{x: 1¦}", "P", "p := P{x: 1, y: 0}"},
		{"p := P{\n\t\tx: 1¦\n\t}", "P", "p := P{\n\t\tx: 1\n\t\ty: 0\n\t}"},
		{"p := P{\n\t\t¦\n\t}", "P", "p := P{\n\t\tx: 0\n\t\ty: 0\n\t}"},
		{"p := P{ // no¦thing\n\t}", "P", "p := P{ // nothing\n\t\tx: 0\n\t\ty: 0\n\t}"},
		{"p := P{ x: 1, y: 2¦ }", "", ""},
		{"p := P{1¦, 2}", "", ""},
		{"p := P{ ...q¦, x: 1 }", "", ""},

		{"x := 1\n\tp := P{¦}", "P", "x := 1\n\tp := P{ x: x, y: 0 }"},
		{"shared x := 1\n\tp := P{¦}", "P", "shared x := 1\n\tp := P{ x: 0, y: 0 }"},
		{"x := ''\n\tp := P{¦}", "P", "x := ''\n\tp := P{ x: 0, y: 0 }"},
		{"x := P{¦}", "P", "x := P{ x: 0, y: 0 }"},
		{"p := P{¦}\n\tx := 1", "P", "p := P{ x: 0, y: 0 }\n\tx := 1"},
		{"x := 1\n\tf := fn () P { return P{¦} }", "P", "x := 1\n\tf := fn () P { return P{ x: 0, y: 0 } }"},
		{"x := 1\n\tf := fn [x] () P { return P{¦} }", "P", "x := 1\n\tf := fn [x] () P { return P{ x: x, y: 0 } }"},

		{"c := Card{¦}", "Card", "c := Card{ side: .left, at: &P{}, Named: Named{} }"},
		{"c := Card{ name: ''¦ }", "Card", "c := Card{ name: '', side: .left, at: &P{} }"},
		{"c := Card{ at: &P{¦} }", "P", "c := Card{ at: &P{ x: 0, y: 0 } }"},
		{"c := Card{ at: &P{ x: 1, y: 2¦ } }", "Card", "c := Card{ at: &P{ x: 1, y: 2 }, side: .left, Named: Named{} }"},
		{"m := Many{¦}", "Many", "m := Many{\n\t\ta: []\n\t\tb: {}\n\t\tc: none\n\t\td: Bits.zero()\n\t\te: unsafe { nil }\n\t}"},
		{"m := Many{ a: [1]¦ }", "Many", "m := Many{\n\t\ta: [1]\n\t\tb: {}\n\t\tc: none\n\t\td: Bits.zero()\n\t\te: unsafe { nil }\n\t}"},
		{"m := Many{ /* one */ a: [1]¦ }", "Many", "m := Many{ /* one */ a: [1], b: {}, c: none, d: Bits.zero(), e: unsafe { nil } }"},
		{"d := Defaults{¦}", "Defaults", "d := Defaults{ a: -1, b: 'x', d: .right }"},
		{"o := Odd{¦}", "Odd", "o := Odd{ s: '' }"},
		{"h := Holder{¦}", "", ""}, // h needs what only its module can give
		{"h := Holder{ h: things.hidden()¦ }", "Holder", "h := Holder{ h: things.hidden(), n: 0 }"},
		{"u := U{¦}", "", ""},
		{"l := []int{¦}", "", ""},
		{"b := Box[int]{¦}", "Box[int]", "b := Box[int]{ v: 0, n: 0 }"},
		{"o := things.Opts{¦}", "things.Opts", "o := things.Opts{ a: 0 }"},
		{"b := things.Box[int]{¦}", "", ""}, // its field is private
		{"b := Box{¦}", "", ""},             // of what, V cannot know
		{"b := Box{ v: 'a'¦ }", "Box[string]", "b := Box{ v: 'a', n: 0 }"},
		{"m := Mine{¦}", "Mine", "m := Mine{ m: 0 }"},
		{"m := C.half{¦}", "C.half", "m := C.half{ n: 0, m: 0 }"},
		{"t := Twin{¦}", "Twin", "t := Twin{ c: 0 }"},
		{"t := Twin{ a: 1¦ }", "", ""}, // it is the other one
		{"x := Pin{¦}", "Pin", "x := Pin{ p: unsafe { nil }, n: 0 }"},
		{"f := fn (p &P) Pin { return Pin{¦} }", "Pin", "f := fn (p &P) Pin { return Pin{ p: unsafe { p }, n: 0 } }"},
		{"f := fn (p &P) Heap { return Heap{¦} }", "Heap", "f := fn (p &P) Heap { return Heap{ p: p } }"},
		{"f := fn (p &P) Pin { return unsafe { Pin{¦} } }", "Pin", "f := fn (p &P) Pin { return unsafe { Pin{ p: p, n: 0 } } }"},

		{"draw('', ¦)", "Style", "draw('', bold: false, size: 0)"},
		{"draw(''¦)", "Style", "draw('', bold: false, size: 0)"},
		{"draw('', bold: true¦)", "Style", "draw('', bold: true, size: 0)"},
		{"draw('',\n\t\tbold: true¦\n\t)", "Style", "draw('',\n\t\tbold: true\n\t\tsize: 0\n\t)"},
		{"size := 2\n\tdraw('', ¦)", "Style", "size := 2\n\tdraw('', bold: false, size: size)"},
		{"draw('', bold: true, ¦)", "Style", "draw('', bold: true, size: 0)"},
		{"dr¦aw('')", "", ""},
		{"draw(¦)", "", ""}, // it needs a text first
		{"draw('', Style{}¦)", "Style", "draw('', Style{ bold: false, size: 0 })"},
		{"plain(¦)", "P", "plain(x: 0, y: 0)"},
		{"many(¦)", "Many", "many(\n\t\ta: []\n\t\tb: {}\n\t\tc: none\n\t\td: Bits.zero()\n\t\te: unsafe { nil }\n\t)"},
		{"fit(1, ¦)", "Style", "fit(1, bold: false, size: 0)"},
		{"println(¦)", "", ""},
		{"println(P{ x: 1, y: 2 }¦)", "", ""},
		{"s := '${P{¦}}'", "", ""},
		{"println¦('')", "", ""},
	} {
		before, after, _ := strings.Cut(head+"fn main() {\n\t"+c.code, "¦")
		dir := vtest.Write(t, "-- v.mod --\nModule {}\n-- main.v --\n"+before+after+"\n}\n"+things)
		at := syntax.Span{P: int32(len(before)), E: int32(len(before))}
		a := ide.Fill(cache.New(vtest.Config()), filepath.Join(dir, "main.v"), at)
		title, got := "", ""
		if a != nil {
			title = strings.TrimPrefix(a.Title, "Fill ")
			for _, text := range edited(a.Edits) {
				_, got, _ = strings.Cut(text, "fn main() {\n\t")
				got = strings.TrimSpace(strings.TrimSuffix(strings.TrimSpace(got), "}"))
			}
		}
		if want := strings.TrimSpace(c.want); title != c.title || got != want {
			t.Errorf("%s\nfill %q is %q\nwant %q %q", c.code, title, got, c.title, want)
		}
	}
}

// TestFillImports adds the module that a value needs.
func TestFillImports(t *testing.T) {
	dir := vtest.Write(t, "-- v.mod --\nModule {}\n-- main.v --\nmodule main\n\nimport things\n\nfn main() {\n\tw := things.Wall{}\n}\n"+
		"-- things/things.v --\nmodule things\n\nimport inks\n\npub struct Wall {\npub:\n\tink inks.Ink\n}\n-- inks/inks.v --\nmodule inks\n\npub struct Ink {\npub:\n\tn int\n}\n")
	path := filepath.Join(dir, "main.v")
	s := cache.New(vtest.Config())
	at := int32(strings.Index(s.File(path).Text(), "{}"))
	a := ide.Fill(s, path, syntax.Span{P: at, E: at + 2})
	if a == nil {
		t.Fatal("there is nothing to fill")
	}
	texts := edited(a.Edits)
	want := "module main\n\nimport things\nimport inks\n\nfn main() {\n\tw := things.Wall{ ink: inks.Ink{} }\n}\n"
	got := ""
	for _, text := range texts {
		got = text
	}
	if len(texts) != 1 || got != want {
		t.Errorf("got %q\nwant %q", got, want)
	}
}
