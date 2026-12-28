package ide

import (
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
)

// TestListed checks the details, the order and the limits of what a file declares.
func TestListed(t *testing.T) {
	src := `module main

@[deprecated]
pub const one = 1

const (
	two = 2
)

__global three int

const C.FOUR int

union Five {
	Base
	pub:
	C.Six
	m.Seven[int]
	six &int @[skip]
	@[a]
	seven int = 2 @[b]
}

interface Eight {
	Nine
	ten() !int
mut:
	eleven int
	twelve(a int, ...string)
	Thirteen
}

enum Fourteen {
	@[a]
	fifteen = 1
}

$match @OS {
	'linux' {
		const sixteen = 1
	}
	$else {
		fn sixteen() {}
	}
}
`
	var got []string
	var show func(list []Symbol, in string)
	show = func(list []Symbol, in string) {
		for _, s := range list {
			got = append(got, fmt.Sprintf("%s%s|%s|%s", in, s.Name, s.Detail, oneLine(s.Span.Text(src))))
			if text := s.NameSpan.Text(src); s.Name != text && s.Name != "C."+text {
				t.Errorf("%s is at %q", s.Name, text)
			}
			if len(s.Children) > 0 {
				got[len(got)-1] = in + s.Name + "|" + s.Detail
				show(s.Children, in+"  ")
			}
		}
	}
	show(Symbols(cache.NewFile("a.v", src)), "")
	want := []string{
		"one|const|@[deprecated] pub const one = 1",
		"two|const|two = 2",
		"three|__global|__global three int",
		"C.FOUR|const|const C.FOUR int",
		"Five|union",
		"  Base|Base|Base",
		"  Six|C.Six|C.Six",
		"  Seven|m.Seven[int]|m.Seven[int]",
		"  six|&int|six &int @[skip]",
		"  seven|int|@[a] seven int = 2 @[b]",
		"Eight|interface",
		"  Nine|Nine|Nine",
		"  ten|fn () !int|ten() !int",
		"  eleven|int|eleven int",
		"  twelve|fn (a int, ...string)|twelve(a int, ...string)",
		"  Thirteen|Thirteen|Thirteen",
		"Fourteen|enum",
		"  fifteen||@[a] fifteen = 1",
		"sixteen|const|const sixteen = 1",
		"sixteen|fn ()|fn sixteen() {}",
	}
	if !slices.Equal(got, want) {
		t.Errorf("got\n%s\nwant\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
}

func TestFolds(t *testing.T) {
	src := `module main

import os
import math { // 4
	abs,
}

$if linux { // 8
	import time

	import rand
} // 12

@[params]
struct Point // 15
{
	x int // of one
	// of two
	// and three
	y int
} // 21

const one = $if linux { // 23
	1
} $else { // 25
	2
}

__global ( // 29
	three int
)

fn main() { // about it
	// 34
	// below
	text := 'a // 36
b ${if one == 1 {
		'c'
	} else {
		'd'
	}}
'
	sql db { // 43
		dynamic select from Point where { // 44
			if one == 1 { // 45
				x == 1
			}
		}
	}!
	asm amd64 { // 50
		nop
	}
}
`
	var got []string
	f := cache.NewFile("a.v", src)
	for _, fold := range Folds(f) {
		from, _ := f.Lines().Position(fold.Span.Pos())
		to, _ := f.Lines().Position(fold.Span.End())
		got = append(got, fmt.Sprintf("%02d-%02d %s", from+1, to+1, fold.Kind))
	}
	slices.Sort(got)
	want := []string{
		"03-06 imports", "04-06 ", "08-12 ", "09-11 imports", "16-21 ", "18-19 comment", "23-25 ", "25-27 ", "29-31 ", "33-53 ",
		"34-35 comment", "36-42 ", "37-39 ", "39-41 ", "43-49 ", "44-48 ", "45-47 ", "50-52 ",
	}
	if !slices.Equal(got, want) {
		t.Errorf("got  %q\nwant %q", got, want)
	}
}

func TestOneLine(t *testing.T) {
	for _, code := range []string{
		"", " ", "a", " a", "a ", "a b", "a  b", "a\tb", "a\nb", "a \n b", "(a int, b string) !int", "a\x01b", "a \x01 b", "\u00f1 a", "a\u00a0b", "a\u0085b", "a \xff", "a b ", "\n",
	} {
		if got, want := oneLine(code), strings.Join(strings.Fields(code), " "); got != want {
			t.Errorf("%q gives %q, want %q", code, got, want)
		}
	}
}
