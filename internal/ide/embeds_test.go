package ide_test

import (
	"fmt"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestNotThere looks for the files that the code asks for while it is compiled, and that do not exist: each line with a comment
// has one.
func TestNotThere(t *testing.T) {
	root := vtest.Write(t, `
-- project/v.mod --
Module {
	name: 'project'
}
-- project/templates/deep/page.html --
hello
-- project/web/index.html --
hello
-- project/web/part.c --
int part;
-- project/web/main.v --
module main

#flag @DIR/part.o @VMODROOT/web/part.c
#flag @DIR/other.o // @DIR/other.o
#flag windows @DIR/other.o
#flag linux -I @DIR/include @VMODROOT/part.c // @VMODROOT/part.c
#insert "part.c"
#insert "nope.h"
#include "@DIR/part.c"
#include "@DIR/part.h" // @DIR/part.h
#include "nope.h"
#include <nope.h>

$if windows {
	#include "@DIR/windows.h"
} $else {
	#include "@DIR/others.h" // @DIR/others.h
}

const page = 'index.html'
const other = 'nope.html'

fn index() {
	$veb.html()
}

fn deep_page() {
	$veb.html()
}

fn lost_page() {
	$veb.html() // lost_page.html
	$veb.html('deep/page.html')
	$veb.html('deep/other.html') // deep/other.html
}

fn main() {
	println($tmpl('index.html'))
	println($tmpl(page))
	println($tmpl(other)) // nope.html
	println($tmpl('deep/page.html'))
	println($tmpl('web/index.html'))
	println($tmpl('page.html')) // page.html
	println($embed_file('index.html'))
	println($embed_file('@VMODROOT/web/index.html'))
	println($embed_file('@VMODROOT/index.html')) // @VMODROOT/index.html
	println($embed_file('.')) // .
	println($embed_dir('.'))
	println($embed_dir('../templates'))
	println($embed_dir('templates')) // templates
	println($embed_dir('index.html')) // index.html
	println($embed_files('*.html', 'main.v'))
	println($embed_files('*.html', '*.css')) // *.css
	println($embed_files('../templates/**/*.html'))
	println($embed_files('pages/**/*.html')) // pages/**/*.html
	$if windows {
		println($tmpl('windows.html'))
	} $else {
		println($tmpl('others.html')) // others.html
	}
	println(@VMOD_FILE)
}
-- alone/main.v --
module main

#insert "nope.h" // nope.h
#insert "main.v"

fn main() {
	println(@VMOD_FILE) // @VMOD_FILE
	println('${@VMODHASH}') // @VMODHASH
	println(@VMODROOT)
	println($embed_dir('@VMODROOT'))
}
`)
	cfg := vtest.Config()
	cfg.Target.OS = "linux"
	s := cache.New(cfg)
	for _, name := range []string{"project/web/main.v", "alone/main.v"} {
		path := filepath.Join(root, filepath.FromSlash(name))
		f := s.File(path)
		var want, got []string
		for i, line := range strings.Split(f.Text(), "\n") {
			if _, what, ok := strings.Cut(line, " // "); ok {
				want = append(want, fmt.Sprint(i+1, " ", what))
			}
		}
		for _, d := range ide.NotThere(s, f) {
			line, _ := f.Lines().Position(d.Span.Pos())
			what := strings.Split(d.Msg, "`")[1]
			if got = append(got, fmt.Sprint(line+1, " ", what)); (d.Severity == sema.Warning) != strings.Contains(strings.Split(f.Text(), "\n")[line], "$embed_file(") {
				t.Errorf("%s:%d: %v", name, line+1, d)
			}
		}
		if !slices.Equal(got, want) {
			t.Errorf("%s:\n got %s\nwant %s", name, strings.Join(got, "\n     "), strings.Join(want, "\n     "))
		}
	}
}
