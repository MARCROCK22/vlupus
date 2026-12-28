package ide

import (
	"context"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// TestImplementations checks that a type implements an interface only when V says so.
func TestImplementations(t *testing.T) {
	const src = `
-- v.mod --
Module {}
-- file.v --
module main

struct File {
	name string
mut:
	size int
}

type Handle = File

struct Log {
	Error
	File
	code string
}
-- more.v --
module main

fn (f File) read(n int) !int {
	return n
}

fn (mut f File) write(s string) int {
	return s.len
}
-- main.v --
module main

interface Reader {
	read(n int) !int
}

interface Writer {
mut:
	write(s string) int
}

interface Both {
	Reader
	Writer
}

interface Sized {
mut:
	size int
}

interface Named {
mut:
	name string
}

interface Coded {
	code() int
}

interface Iter[T] {
	next() ?T
	last() T
}

interface Shape {
	scaled(by f64) Shape
	points() []int
}

interface Texted {
	str() string
	read(n int) !int
}

struct Wrong {
	size i64
}

fn (w Wrong) read(n string) !int {
	return 1
}

fn (w Wrong) write(s string) ?int {
	return 1
}

struct Opaque {
	C.thing
}

struct Runes {}

fn (r Runes) next() ?rune {
	return none
}

fn (r Runes) last() rune {
	return 0
}

struct Mixed {}

fn (m Mixed) next() ?int {
	return none
}

fn (m Mixed) last() string {
	return ''
}

struct Square {}

fn (s Square) scaled(by f64) Shape {
	return s
}

fn (s Square) points() []int {
	return []
}

struct Circle {}

fn (c Circle) scaled(by f64) Circle {
	return c
}

fn (c Circle) points() []u8 {
	return []
}

type Figure = &Mixed | Circle | Square | []Runes | int

fn main() {}
`
	dir := vtest.Write(t, src)
	c := vtest.Config()
	s := cache.New(c)
	for mark, want := range map[string]string{
		"main.v: interface Rea|der":  "File Handle Log",
		"main.v: interface Wri|ter":  "File Handle Log",
		"main.v: interface Bo|th":    "File Handle Log",
		"main.v: interface Siz|ed":   "File Handle Log Wrong",
		"main.v: interface Nam|ed":   "",
		"main.v: interface Cod|ed":   "Error Log",
		"main.v: interface It|er":    "Runes",
		"main.v: interface Sha|pe":   "Square",
		"main.v: interface Tex|ted":  "File Handle Log",
		"file.v: struct Fi|le":       "Both Reader Sized Texted Writer",
		"file.v: struct Lo|g":        "Both Coded IError Reader Sized Texted Writer",
		"main.v: struct Wro|ng":      "Sized",
		"main.v: struct Opa|que":     "",
		"main.v: struct Mix|ed":      "",
		"main.v: struct Cir|cle":     "",
		"main.v: type Fig|ure":       "Circle Mixed Square",
		"main.v: \twr|ite(s string)": "write",
		"more.v: File) re|ad":        "read read",
	} {
		name, at, _ := strings.Cut(mark, ": ")
		path := filepath.Join(dir, name)
		before, after, _ := strings.Cut(at, "|")
		off := strings.Index(s.File(path).Text(), before+after) + len(before)
		var got []string
		for _, l := range Implementations(context.Background(), s, []string{dir, c.VRoot}, path, off) {
			got = append(got, l.Span.Text(l.File.Text()))
		}
		slices.Sort(got)
		if got := strings.Join(got, " "); got != want {
			t.Errorf("%s gives %q, want %q", mark, got, want)
		}
	}
}
