// What typeof says in a program that runs, where the hover of V says another thing. The
// reasons in known/types.txt count on it.
import time

struct Point {
mut:
	x int
}

interface Shape {
	x int
}

type Bytes = []u8
type Table = map[string]int
type Sum = Point | int
type MaybeNumber = ?int
type Meters = f64

enum Mark {
	first
}

fn (_ Mark) first() {}

struct Holder {
mut:
	face Shape
}

struct Box[T] {
	a T
}

fn (b Box[T]) get() T {
	return b.a
}

fn half(n int) int {
	return n / 2
}

fn test_branches() {
	n, w := i32(1), u64(3)
	b := n > 0
	first := if b { 0 } else { n + 1 }
	assert typeof(first).name == 'int'
	last := if b { n + 1 } else { 0 }
	assert typeof(last).name == 'i32'
	wide := if b { 0 } else { w }
	assert typeof(wide).name == 'int'
	matched := match b {
		true { 8 }
		false { n }
	}
	assert typeof(matched).name == 'i32'
}

fn test_operations() {
	n, w := i32(1), u64(3)
	added := n + w
	assert typeof(added).name == 'i32'
	real := int(10) + f32(127)
	assert typeof(real).name == 'f32'
	shifted := ((u32(3) >> int(24)) - 1) << 1
	assert typeof(shifted).name == 'u32'
	for j in 1 .. n + 1 {
		k := j - 1
		assert typeof(k).name == 'i32'
	}
	mean := time.Duration(10) / 5
	assert typeof(mean).name == 'i64'
}

fn after_or(o ?int, skip bool) string {
	if o == none || skip {
		return ''
	}
	y := o
	return typeof(y).name
}

fn after_assert(o ?int) string {
	assert o != none
	y := o
	return typeof(y).name + ' and ' + typeof(o).name
}

fn after_if(o ?int) string {
	if o != none {
		y := o
		return typeof(y).name + ' and ' + typeof(o).name
	}
	return ''
}

fn guard(mut a ?Point) string {
	if mut v := a {
		w := v
		v.x = 1
		return typeof(v).name + ' and ' + typeof(w).name
	}
	return ''
}

fn test_options() {
	assert after_or(1, false) == '?int'
	assert after_assert(1) == '?int and int'
	assert after_if(1) == 'int and int'
	mut p := ?Point(Point{ x: 1 })
	assert guard(mut p) == '&Point and Point'
	values := map[string]?int{}
	value := values['x'] or { none }
	assert typeof(value).name == '?int'
	entries := {
		'first': ?MaybeNumber(7)
	}
	for _, entry in entries {
		assert typeof(entry or { 0 }).name == 'int'
	}
}

fn of_sum(s Sum) string {
	if s is Point {
		c := s
		return typeof(c).name
	}
	return ''
}

fn of_interface(mut h Holder, s Shape) string {
	mut out := ''
	if s is Point {
		c := s
		out += typeof(c).name + ' and ' + typeof(s).name
	}
	if mut h.face is Point {
		out += ', field: ' + typeof(h.face).name
	}
	return out
}

fn test_smart_casts() {
	assert of_sum(Point{}) == 'Point'
	mut holder := Holder{
		face: Point{ x: 1 }
	}
	assert of_interface(mut holder, Point{ x: 1 }) == '&Point and &Point, field: &Point'
}

fn test_aliases() {
	list := Bytes([u8(1)])
	copy := list.clone()
	assert typeof(copy).name == '[]u8'
	table := Table({
		'a': 1
	})
	copied := table.clone()
	assert typeof(copied).name == 'Table'
	far := [Meters(1)]
	at := unsafe { &far[0] }
	first := unsafe { at[0] }
	assert typeof(first).name == 'f64'
}

fn test_functions() {
	pointers := [voidptr(half), voidptr(half)]
	assert typeof(pointers).name == '[]fn (int) int'
	x := Mark.first
	assert typeof(x).name == 'fn (Mark)'
	fns := [fn () string {
		return ''
	}]
	texts := fns.map(it())
	assert typeof(texts).name == '[]string'
	methods := [1, 2].map(it.hex)
	assert typeof(methods).name == '[]fn () string'
	nested := Box{
		a: Box{ a: 1 }
	}
	assert typeof(nested).name == 'Box[Box[int]]'
	assert typeof(nested.get().a).name == 'int'
}
