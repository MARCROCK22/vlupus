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
mut:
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

struct Couple {}

fn (c Couple) next() ?(int, int) {
	return none
}

fn (c Couple) last() int {
	return 0
}

type Make = fn (n int) string

type Create = fn (n int) string

interface Maker {
	maker() ?Make
}

struct Factory {}

fn (f Factory) maker() ?Create {
	return none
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

type Figure = &Mixed | Circle | Square | []Runes | int | string

type Chain = &Chain | Square

type Tree = Branch([]Tree) | Leaf(Square) | Nothing

interface Printed {
	str() string
}

type Number = int

struct Label {}

fn (l Label) str() string {
	return ''
}

struct Holder[T] {
	value T
}

fn (h Holder[T]) held() T {
	return h.value
}

fn (h Holder[T]) held_count() int {
	return 1
}

struct IntHolder {
	Holder[int]
}

interface Held {
	held() int
}

interface HeldAny[T] {
	held() T
}

interface Counted {
	held_count() int
}

type Three = [3]int

type Many = []int

interface Cloner {
	clone() Cloner
}

interface Lasting {
	last() bool
}

interface Inserter {
mut:
	insert(i int, val ?string)
}

interface Clearer {
mut:
	clear()
}

struct Meter {}

fn (m &Meter) measured() f64 {
	return 1
}

type MeterRef = &Meter

fn (r MeterRef) unit() string {
	return 'm'
}

type MeterRefRef = &&Meter

interface Measured {
	measured() f64
}

interface Labelled {
	measured() f64
	unit() string
}

fn main() {}
`
	dir := vtest.Write(t, src)
	c := vtest.Config()
	s := cache.New(c)
	for mark, want := range map[string]string{
		"main.v: interface Rea|der":   "File Handle Log",
		"main.v: interface Wri|ter":   "File Handle Log",
		"main.v: interface Bo|th":     "File Handle Log",
		"main.v: interface Siz|ed":    "File Handle Log Wrong",
		"main.v: interface Nam|ed":    "",
		"main.v: interface Cod|ed":    "Error Log",
		"main.v: interface It|er":     "Runes",
		"main.v: interface Mak|er":    "Factory",
		"main.v: interface Sha|pe":    "Square",
		"main.v: interface Tex|ted":   "File Handle Log",
		"file.v: struct Fi|le":        "Both Reader Sized Texted Writer",
		"file.v: struct Lo|g":         "Both Coded IError Reader Sized Texted Writer",
		"main.v: struct Wro|ng":       "Sized",
		"main.v: struct Opa|que":      "",
		"main.v: struct Mix|ed":       "",
		"main.v: struct Cir|cle":      "",
		"main.v: type Fig|ure":        "Circle Mixed Square string",
		"main.v: type Cha|in":         "Square",
		"main.v: type Tr|ee":          "",
		"main.v: interface Print|ed":  "Label",
		"main.v: type Num|ber":        "",
		"main.v: interface Hel|d ":    "Holder",
		"main.v: interface Held|Any":  "Holder",
		"main.v: interface Coun|ted":  "Holder IntHolder",
		"main.v: interface Clo|ner":   "",
		"main.v: interface Last|ing":  "",
		"main.v: interface Ins|erter": "",
		"main.v: interface Clear|er":  "Many",
		"main.v: \twr|ite(s string)":  "write",
		"more.v: File) re|ad":         "read read",
		// What an interface finds through the alias of a reference is more than x.name does.
		"main.v: interface Meas|ured": "Meter MeterRef MeterRefRef",
		"main.v: interface Lab|elled": "MeterRef",
		"main.v: type Meter|Ref =":    "Labelled Measured",
		"main.v: Meter) meas|ured":    "measured measured",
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

// TestImplementationsOfTest asks about an interface of a test that is next to builtin. It
// is for that program only, which has all of builtin.
func TestImplementationsOfTest(t *testing.T) {
	dir := vtest.Write(t, `
-- vlib/builtin/builtin.v --
module builtin

pub struct string {
	str &u8
	len int
}
-- vlib/builtin/data_d_other.v --
module builtin

struct Data {
	len int
}
-- vlib/builtin/size_test.v --
interface Sized {
	len int
}

fn test_size() {}
-- other/main.v --
struct Thing {
	len int
}

fn main() {}
`)
	c := vtest.Config()
	c.VRoot = dir
	s := cache.New(c)
	for name, want := range map[string]string{"vlib/builtin/size_test.v": "Data string", "other/main.v": ""} {
		path := filepath.Join(dir, filepath.FromSlash(name))
		off := strings.Index(s.File(path).Text(), " {") - 1
		var got []string
		for _, l := range Implementations(context.Background(), s, []string{dir}, path, off) {
			got = append(got, l.Span.Text(l.File.Text()))
		}
		slices.Sort(got)
		if got := strings.Join(got, " "); got != want {
			t.Errorf("%s gives %q, want %q", name, got, want)
		}
	}
}

// TestImplementationsOfModule asks about a type whose interface is of a module outside of the
// project, which only the file beside it imports, and about what that module has for one here.
func TestImplementationsOfModule(t *testing.T) {
	dir := vtest.Write(t, `
-- vlib/builtin/builtin.v --
module builtin

pub struct string {
	str &u8
	len int
}
-- vlib/sink/sink.v --
module sink

pub interface Writer {
	put(n int) int
}

-- vlib/sink/null.v --
module sink

pub struct Null {}

pub fn (n Null) put(x int) int {
	return 0
}
-- vlib/unused/unused.v --
module unused

pub struct Void {}

pub fn (v Void) put(x int) int {
	return 0
}
-- app/v.mod --
Module {}
-- app/file.v --
module main

struct File {
	name string
}

fn (f File) put(n int) int {
	return n
}
-- app/disk.v --
module main

struct Disk {}
-- app/disk_linux.v --
module main

fn (d Disk) spin() {}
-- app/disk_windows.v --
module main

fn (d Disk) spin() {}
-- app/main.v --
module main

import sink

interface Putter {
	put(n int) int
}

interface Spinner {
	spin()
}

fn main() {
	mut w := sink.Writer(File{})
	println(w.put(1))
}
-- other/main.v --
struct Other {}

fn (o Other) put(n int) int {
	return n
}

fn main() {}
`)
	c := vtest.Config()
	c.VRoot = dir
	s := cache.New(c)
	roots := []string{filepath.Join(dir, "app"), filepath.Join(dir, "other")}
	for _, x := range []struct{ file, at, want string }{
		{"app/file.v", "File {", "Putter Writer"}, {"app/file.v", "put(", "put put"}, {"app/main.v", "Writer(", "File Null"},
		{"app/main.v", "Putter {", "File Null"}, {"app/main.v", "put(", "put put put"}, {"other/main.v", "Other {", ""},
		{"app/disk_linux.v", "spin(", "spin"}, {"app/disk_windows.v", "spin(", "spin"}, {"app/main.v", "spin(", "spin spin"},
	} {
		path := filepath.Join(dir, filepath.FromSlash(x.file))
		var got []string
		for _, l := range Implementations(context.Background(), s, roots, path, strings.Index(s.File(path).Text(), x.at)) {
			got = append(got, l.Span.Text(l.File.Text()))
		}
		if got := strings.Join(got, " "); got != x.want {
			t.Errorf("%s in %s gives %q, want %q", x.at, x.file, got, x.want)
		}
	}
}
