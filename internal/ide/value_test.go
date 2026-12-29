package ide_test

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// accept completes at the ¦ of main.v in an archive and takes the item called label. It returns
// what this inserts in an editor with snippets, if it is known there, and the lines that it adds
// elsewhere.
func accept(t *testing.T, archive, label string) (snippet, plain, added string) {
	t.Helper()
	files := vtest.Split(archive)
	at := 0
	for i := range files {
		if j := strings.Index(files[i].Text, "¦"); j >= 0 {
			at = j
		}
	}
	dir := vtest.Write(t, strings.Replace(archive, "¦", "", 1))
	list := ide.Complete(cache.New(vtest.Config()), filepath.Join(dir, "main.v"), at)
	if list == nil {
		return "nothing", "nothing", ""
	}
	for _, it := range list.Items {
		if it.Label != label {
			continue
		}
		if plain = it.Insert; plain == "" {
			plain = it.Label
		}
		if snippet = it.Snippet; snippet == "" {
			snippet = plain
		}
		for _, e := range it.Edits {
			added += e.New
		}
		return snippet, plain, added
	}
	return "nothing", "nothing", ""
}

const things = `
-- things/things.v --
module things

pub struct Opts {
pub mut:
	a int
}

pub fn Opts.new() Opts {
	return Opts{}
}

pub fn default_opts() Opts {
	return Opts{}
}

fn hidden_opts() Opts {
	return Opts{}
}

pub struct Box[T] {
	v T
}

pub type Other = Opts
pub type List = []int
pub type Table = map[string]int
pub type Four = [4]int
pub type Ref = &Opts
pub type Sum = Opts | int

struct Private {}

@[noinit]
pub struct Closed {}

pub struct Needs {
pub:
	a string @[required]
	b int
	r &Opts
	q ?&Opts
	d &Opts = unsafe { nil }
}

pub struct Inside {
pub:
	n Needs
}

pub struct Embeds {
	Needs
}

pub struct Hidden {
	r &Opts
}

pub struct Half {
	n int
pub:
	m int
}

pub struct C.half {
	n int
pub:
	m int
}

pub fn hidden() Hidden {
	return Hidden{&Opts{}}
}

pub enum Color {
	red
	green
}

pub interface Shape {
	area() int
}
`

// TestFieldValues accepts the name of a field of each type: it comes with what a value of it
// looks like, when there is only one way to begin it that V takes.
func TestFieldValues(t *testing.T) {
	for _, c := range []struct{ typ, want string }{
		{"things.Opts", "things.Opts{$1}$0"},
		{"?things.Opts", "things.Opts{$1}$0"},
		{"&things.Opts", "&things.Opts{$1}$0"},
		{"?&things.Opts", "&things.Opts{$1}$0"},
		{"shared things.Opts", "things.Opts{$1}$0"},
		{"things.Box[things.Opts]", "things.Box[things.Opts]{$1}$0"},
		{"things.Other", "things.Other{$1}$0"},
		{"things.Ref", "&things.Opts{$1}$0"},
		{"?things.Ref", ""}, // V wants a cast for it
		{"[]things.Opts", "[$1]$0"},
		{"?[]string", "[$1]$0"},
		{"things.List", "[$1]$0"},
		{"&[]int", ""},
		{"map[string]things.Opts", "{$1}$0"},
		{"?map[string]int", "{$1}$0"},
		{"things.Table", "{$1}$0"},
		{"[3]int", "[3]int{$1}$0"},
		{"things.Four", "things.Four{$1}$0"},
		{"struct { a int }", "struct{$1}$0"},
		{"[2]struct { a int }", ""},
		{"Own", "Own{$1}$0"},
		{"&Own", "&Own{$1}$0"},
		{"C.thing", "C.thing{$1}$0"},
		{"C.unknown", ""},

		// Only what V accepts, with what it asks for.
		{"things.Needs", "things.Needs{a: ${1:''}, r: ${2:&things.Opts{\\}}}$0"},
		{"things.Inside", "things.Inside{n: ${1:things.Needs{a: '', r: &things.Opts{\\}\\}}}$0"},
		{"things.Embeds", "things.Embeds{a: ${1:''}, r: ${2:&things.Opts{\\}}}$0"},
		{"things.Hidden", ""},
		{"things.Private", ""},
		{"things.Closed", ""},

		// These can be anything.
		{"int", ""},
		{"?string", ""},
		{"bool", ""},
		{"things.Color", ""},
		{"things.Shape", ""},
		{"things.Sum", ""},
		{"fn (int) string", ""},
		{"chan int", ""},
		{"voidptr", ""},
		{"Unknown", ""},
	} {
		archive := "-- v.mod --\nModule {}\n-- main.v --\nmodule main\n\nimport things\n\nstruct C.thing {}\n\nstruct Own {}\n\nstruct S {\n\tx " + c.typ + "\n}\n\nfn f() {\n\t_ := S{\n\t\t¦\n\t}\n}\n" + things
		if got, plain, added := accept(t, archive, "x"); got != "x: "+c.want || added != "" || strings.Contains(plain, "$") {
			t.Errorf("a field of type %s writes %q, or %q, and %q; want %q", c.typ, got, plain, added, "x: "+c.want)
		}
	}
}

// TestFieldValuesOfModules writes a type of a module that the file calls in another way, or that
// it does not import.
func TestFieldValuesOfModules(t *testing.T) {
	const app = `
-- app/app.v --
module app

import things

@[params]
pub struct Options {
pub:
	content string
	mentions ?things.Opts
	quiet bool
}

pub fn write(o Options) ! {}
`
	for _, c := range []struct{ imports, rest, want, added string }{
		{"import app\nimport things\n", things, "things.Opts{$1}$0", ""},
		{"import app\nimport things as t\n", things, "t.Opts{$1}$0", ""},
		{"import app\nimport things { Opts }\n", things, "Opts{$1}$0", ""},
		{"import app\n", things, "things.Opts{$1}$0", "import things\n"},
		{"import app\n", "\nfn f(things int) {}\n" + things, "", ""},
		{"import app\n", "\nfn f() {\n\tthings, _ := 1, 2\n}\n" + things, "", ""},
		{"import app\n", "\nstruct S {\n\tthings int\n}\n" + things, "things.Opts{$1}$0", "import things\n"},
		{"import app\nimport other.things\n", things + "\n-- other/things/things.v --\nmodule things\n", "", ""}, // the name is taken
	} {
		archive := "-- v.mod --\nModule {}\n-- main.v --\nmodule main\n\n" + c.imports + "\nfn main() {\n\tapp.write(\n\t\tcontent: 'a',\n\t\tquiet: true,\n\t\tment¦\n\t)!\n}\n" + c.rest + app
		if got, _, added := accept(t, archive, "mentions"); got != "mentions: "+c.want || added != c.added {
			t.Errorf("with %q it writes %q and %q", c.imports, got, added)
		}
	}
}

// TestFieldValuesWritten leaves alone what follows a name that has its colon.
func TestFieldValuesWritten(t *testing.T) {
	for code, want := range map[string]string{"li¦: []": "list", "li¦st: []": "list", "li¦ : []": "list", "li¦": "list: [$1]$0"} {
		archive := "-- main.v --\nstruct S {\n\tlist []int\n}\n\nfn f[T]() {\n\t_ := S{" + code + "}\n}\n"
		if got, _, _ := accept(t, archive, "list"); got != want {
			t.Errorf("%s writes %q, want %q", code, got, want)
		}
	}
	// V does not find out what a generic function is for from an empty list.
	archive := "-- main.v --\n@[params]\nstruct Two[T] {\n\tlist []int\n\tone T\n}\n\nfn g[T](o Two[T]) {}\n\nfn f() {\n\tg(one: 1, ¦)\n}\n"
	if got, _, _ := accept(t, archive, "list"); got != "list: " {
		t.Errorf("in the options of a generic function it writes %q", got)
	}
	// A type of a generic function can be named inside of it.
	archive = "-- main.v --\nstruct Box[T] {\n\tv T\n}\n\nstruct Two[T] {\n\tone Box[T]\n}\n\nfn f[T]() {\n\t_ := Two[T]{¦}\n}\n"
	if got, _, _ := accept(t, archive, "one"); got != "one: Box[T]{$1}$0" {
		t.Errorf("in a generic function it writes %q", got)
	}
	archive = strings.Replace(strings.Replace(archive, "fn f[T]", "fn f", 1), "Two[T]{¦}", "Two{¦}", 1)
	if got, _, _ := accept(t, archive, "one"); got != "one: " {
		t.Errorf("where nothing says what T is it writes %q", got)
	}
	// With an @ V takes the other one of two fields with that name.
	archive = "-- main.v --\nstruct C.Rec {\n\ttype u32\n}\n\nstruct Plain {\n\ttype []int\n}\n\nstruct Twins {\n\tPlain\n\tC.Rec\n}\n\nfn f() {\n\t_ := Twins{ @t¦ }\n}\n"
	if got, _, _ := accept(t, archive, "type"); got != "type: " {
		t.Errorf("after an @ it writes %q", got)
	}
	if got, _, _ := accept(t, strings.Replace(archive, "@t", "t", 1), "type"); got != "type: [$1]$0" {
		t.Errorf("without an @ it writes %q", got)
	}
}
