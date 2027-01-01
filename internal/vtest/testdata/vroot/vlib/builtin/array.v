module builtin

pub struct array {
pub mut:
	data voidptr
	len  int // length of the array in elements.
	cap  int
pub:
	element_size int
}

type FnExitCb = fn ()

pub type FnSortCB = fn (const_a voidptr, const_b voidptr) int

pub fn (a array) repeat(count int) array {
	return a
}

pub fn (mut a array) insert(i int, val voidptr) {
}

pub fn (mut a array) delete(i int) {
}

pub fn (mut a array) clear() {
}

pub fn (mut a array) trim(index int) {
}

pub fn (mut a array) drop(num int) {
}

// first returns the first element of the `array`.
pub fn (a array) first() voidptr {
	return a.data
}

fn (a array) get(i int) ?voidptr {
	return a.data
}

pub fn (a array) last() voidptr {
	return a.data
}

pub fn (mut a array) pop() voidptr {
	return a.data
}

pub fn (a &array) clone() array {
	return *a
}

pub fn (a array) reverse() array {
	return a
}

// filter creates a new array with the elements that pass the test.
pub fn (a array) filter(predicate fn (voidptr) bool) array

pub fn (a array) any(predicate fn (voidptr) bool) bool

pub fn (a array) all(predicate fn (voidptr) bool) bool

pub fn (a array) map(callback fn (voidptr) voidptr) array

pub fn (mut a array) sort(callback fn (voidptr, voidptr) int)

pub fn (a &array) sorted(callback fn (voidptr, voidptr) int) array

pub fn (mut a array) sort_with_compare(callback FnSortCB) {
}

pub fn (a array) contains(value voidptr) bool

pub fn (a array) index(value voidptr) int

pub fn (a []string) free() {}

pub fn (a []string) join_lines() string {
	return ''
}

pub fn (b []u8) hex() string {
	return ''
}

pub fn (a []string) join(sep string) string {
	return ''
}

pub fn (a array) count(predicate fn (voidptr) bool) int

pub fn (mut a array) prepend(val voidptr) {
}
