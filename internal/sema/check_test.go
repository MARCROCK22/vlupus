package sema_test

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"vpls/internal/cache"
	"vpls/internal/sema"
	"vpls/internal/vtest"
)

// want returns the errors a file announces in comments, by line.
func want(src string) map[int][]string {
	out := map[int][]string{}
	for i, line := range strings.Split(src, "\n") {
		if _, list, ok := strings.Cut(strings.TrimRight(line, "\r"), " // ERROR "); ok {
			out[i+1] = strings.Split(list, " // ERROR ")
		}
	}
	return out
}

func verify(t *testing.T, s *cache.Snapshot, path string) {
	t.Helper()
	f := s.File(path)
	in := s.Check(path)
	if in == nil {
		t.Fatalf("%s was not checked", path)
	}
	for _, e := range f.Unit().File.Errors {
		t.Errorf("%s: syntax error: %s", filepath.Base(path), e.Msg)
	}
	got := map[int][]string{}
	for _, d := range in.Diags {
		if d.Severity == sema.Error {
			line, _ := f.Lines().Position(d.Span.Pos())
			got[int(line)+1] = append(got[int(line)+1], d.Msg)
		}
	}
	all := want(f.Src)
	for line, msgs := range got {
		slices.Sort(msgs)
		slices.Sort(all[line])
		if !slices.Equal(msgs, all[line]) {
			t.Errorf("%s:%d: got %q, want %q", filepath.Base(path), line, msgs, all[line])
		}
		delete(all, line)
	}
	for line, msgs := range all {
		t.Errorf("%s:%d: nothing reported, want %q", filepath.Base(path), line, msgs)
	}
}

// TestPrograms runs over small programs that V 0.5.3 was asked about: it compiles
// those in accepted.txt and refuses those in rejected.txt.
func TestPrograms(t *testing.T) {
	for _, name := range []string{"accepted.txt", "rejected.txt"} {
		b, err := os.ReadFile(filepath.Join("testdata", name))
		if err != nil {
			t.Fatal(err)
		}
		s := cache.New(vtest.Config())
		dir := vtest.Write(t, strings.ReplaceAll(string(b), "\r\n", "\n"))
		for _, f := range vtest.Split(string(b)) {
			verify(t, s, filepath.Join(dir, f.Name))
		}
	}
}

// TestModules checks what one module may use of another.
func TestModules(t *testing.T) {
	dir := vtest.Write(t, `
-- v.mod --
Module {
	name: 'demo'
}
-- lib/lib.v --
module lib

const secret = 5

pub const answer = 42

struct Priv {
pub:
	a int
}

pub struct Pub {
	x int
pub:
	y int
pub mut:
	z int
}

enum Color {
	red
}

fn hidden() int {
	return secret
}

fn (p Pub) quiet() int {
	return p.x
}

pub fn (p Pub) loud() int {
	return p.quiet()
}
-- lib/lib_test.v --
module lib

fn test_private() {
	assert hidden() == 5
	assert Pub{}.quiet() == 0
	assert Pub{x: 1}.x == 1
}
-- lib/outside_test.v --
import lib

fn test_public() {
	assert lib.Pub{}.loud() == 0
	assert lib.hidden() == 5 // V lets tests call private functions
	assert lib.Pub{}.x == 0 // ERROR field `+"`x`"+` is private
}
-- main.v --
module main

import lib
import os
import missing.thing // ERROR cannot find module `+"`missing.thing`"+`

struct Wrap {
	lib.Pub
}

fn main() {
	println(lib.answer)
	println(lib.secret) // ERROR constant `+"`lib.secret`"+` is private
	println(lib.nothing) // ERROR module `+"`lib`"+` has no `+"`nothing`"+`
	println(lib.Color.red) // ERROR enum `+"`lib.Color`"+` is private
	println(lib.Priv{a: 1}) // ERROR struct `+"`lib.Priv`"+` is private
	mut p := lib.Pub{y: 1, z: 2}
	println(p.x) // ERROR field `+"`x`"+` is private
	println(p.quiet()) // ERROR method `+"`quiet`"+` is private
	p.z = 3
	p.y = 3 // ERROR field `+"`y`"+` is immutable: declare it after `+"`mut:`"+` in `+"`Pub`"+`
	println(Wrap{}.x)
	println(os.args.len + p.loud())
	thing.run()
	helper()
}
-- helper.v --
module main

fn helper() {}
-- helper_linux.c.v --
module main

fn only_linux() {
	helper()
}
`)
	s := cache.New(vtest.Config())
	for _, name := range []string{"lib/lib.v", "lib/lib_test.v", "lib/outside_test.v", "main.v", "helper.v", "helper_linux.c.v"} {
		verify(t, s, filepath.Join(dir, filepath.FromSlash(name)))
	}
}
