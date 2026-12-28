// What typeof says in a program that runs, for what the hover of V tells in another way.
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
type Edge = int | string

union Both {
	a int
	b f32
}

struct Holder {
mut:
	face Shape
	opt  ?int
	sum  Sum
}

struct Box[T] {
	a T
}

fn (b Box[T]) get() T {
	return b.a
}

fn say(what string, name string) {
	println('${what}: ${name}')
}

fn maybe(n int) ?int {
	return if n > 0 { n } else { none }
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

fn guard_mut(mut a ?Point) string {
	if mut v := a {
		w := v
		v.x = 1
		return typeof(v).name + ' and ' + typeof(w).name
	}
	return ''
}

fn guard_mut_int(mut a ?int) string {
	if mut v := a {
		w := v
		v = 2
		return typeof(v).name + ' and ' + typeof(w).name
	}
	return ''
}

fn change(mut p Point) {
	p.x++
}

fn change_ref(mut p &Point) {
	p.x++
}

fn of_match(s Sum) string {
	match s {
		Point {
			c := s
			return typeof(c).name
		}
		int {
			c := s
			return typeof(c).name
		}
	}
}

fn sums(a []Sum) string {
	if a[0] is Point {
		c := a[0]
		return typeof(c).name
	}
	return ''
}

fn faces(mut h Holder, s Shape) string {
	mut out := ''
	if s is Point {
		c := s
		out += typeof(c).name + ' and ' + typeof(s).name
	}
	if mut h.face is Point {
		c := h.face
		out += ', field: ' + typeof(c).name + ' and ' + typeof(h.face).name
	}
	mut m := s
	if m is Point {
		c := m
		out += ', without mut: ' + typeof(c).name
	}
	return out
}

fn returned[T](v T) []T {
	return [v]
}

fn test_say() {
	i := i32(1)
	n := u32(3)
	b := i > 0
	w := u64(3)
	say('if 0 else i32', typeof(if b { 0 } else { i + 1 }).name)
	branch := if b { 0 } else { i + 1 }
	say('x := if 0 else i32', typeof(branch).name)
	branch2 := if b { i + 1 } else { 0 }
	say('x := if i32 else 0', typeof(branch2).name)
	branch3 := if b { 0 } else { w }
	say('x := if 0 else u64', typeof(branch3).name)
	added := i - 1 + if b { 1 } else { 0 }
	say('x := i32 + if 1 else 0', typeof(added).name)
	matched := match b {
		true { 8 }
		false { i }
	}
	say('x := match 8 else i32', typeof(matched).name)
	for j in 0 .. n {
		say('for j in 0 .. u32', typeof(j).name)
		break
	}
	for j in 0 .. i {
		say('for j in 0 .. i32', typeof(j).name)
		break
	}
	for j in 0 .. w {
		say('for j in 0 .. u64', typeof(j).name)
		break
	}
	for j in 1 .. i + 1 {
		k := j - 1
		say('for j in 1 .. i32 + 1, and j - 1', typeof(j).name + ' ' + typeof(k).name)
		break
	}
	shifted := ((n >> 2) - 1) << 1
	say('((u32 >> 2) - 1) << 1', typeof(shifted).name)
	hash := 24
	probe := ((n >> hash) - 1) << 1
	say('((u32 >> int) - 1) << 1', typeof(probe).name)
	bytes := [u8(1), 2]
	offset := 1
	unsafe {
		at := &bytes[0]
		pos := at + offset
		say('&u8 + int', typeof(pos).name)
	}
	say('o == none || skip', after_or(1, false))
	say('assert o != none', after_assert(1))
	say('if o != none', after_if(1))
	m := map[string]?int{}
	value := m['x'] or { none }
	say('m[] or { none }', typeof(value).name)
	mut p := ?Point(Point{ x: 1 })
	say('if mut v := a, of a ?Point', guard_mut(mut p))
	mut q := ?int(1)
	say('if mut v := a, of a ?int', guard_mut_int(mut q))
	list := Bytes([u8(1)])
	copy := list.clone()
	say('alias of an array, clone', typeof(copy).name)
	table := Table({
		'a': 1
	})
	copied := table.clone()
	say('alias of a map, clone', typeof(copied).name)
	say('match of a sum', of_match(Point{}))
	say('if of an element', sums([Sum(Point{})]))
	mut holder := Holder{
		face: Point{
			x: 1
		}
	}
	say('interface', faces(mut holder, Point{ x: 1 }))
	by := change
	say('fn (mut Point)', typeof(by).name)
	by_ref := change_ref
	say('fn (mut &Point)', typeof(by_ref).name)
	made := union {
		a: 1
	}
	say('union { a: 1 }', typeof(made).name)
	box := Box{
		a: 'x'
	}
	say('Box{ a: string }', typeof(box).name + ' ' + typeof(box.a).name + ' ' + typeof(box.get()).name)
	nested := Box{
		a: Box{
			a: 1
		}
	}
	say('Box{ a: Box{ a: 1 } }', typeof(nested).name + ' ' + typeof(nested.a.a).name)
	fns := [fn () string {
		return ''
	}]
	mapped := fns.map(it())
	say('fns.map(it())', typeof(mapped).name)
	mut counted := []int{len: 2, init: index * 2}
	total := counted.map(it + 1)
	say('map(it + 1)', typeof(total).name)
	many := returned(?int(1))
	say('T of ?int', typeof(many).name)
	mut e := Edge(1)
	if mut e is int {
		e++
		say('sum after e++', typeof(e).name)
	}
	one, two := i, w
	big := one + two
	say('i32 + u64', typeof(big).name)
	opt := maybe(1)
	say('option', typeof(opt).name)
}
