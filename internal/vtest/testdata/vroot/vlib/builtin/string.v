module builtin

pub struct string {
pub:
	str &u8 = 0
	len int
mut:
	is_lit int
}

// contains returns `true` if the string contains `substr`.
pub fn (s string) contains(substr string) bool {
	return false
}

pub fn (s string) int() int {
	return 0
}

// split splits the string into an array of strings at the given delimiter.
// Example: assert 'a b'.split(' ') == ['a', 'b']
pub fn (s string) split(delim string) []string {
	return []
}

pub fn (s string) trim_space() string {
	return s
}

pub fn (s string) to_upper() string {
	return s
}

pub fn (s string) starts_with(p string) bool {
	return false
}

pub fn (s string) runes() []rune {
	return []
}

fn (s string) secret() int {
	return 0
}

pub fn (b bool) str() string {
	return ''
}

pub fn (n int) str() string {
	return ''
}

pub fn (n int) hex() string {
	return ''
}

pub fn (s string) hex() string {
	return ''
}

pub fn (p &u8) vstring() string {
	return ''
}

pub fn (p byteptr) vstring() string {
	return ''
}

pub fn (p &u8) vstring_literal() string {
	return ''
}

pub fn (p byteptr) vstring_literal() string {
	return ''
}
