module strings

// Builder is used to efficiently append many strings to a large dynamically
// growing buffer.
pub type Builder = []u8

// new_builder returns a new string builder, with an initial capacity of
// `initial_size`.
pub fn new_builder(initial_size int) Builder {
	return Builder([]u8{cap: initial_size})
}

// write_string appends the string `s` to the buffer.
pub fn (mut b Builder) write_string(s string) {
}

pub fn (mut b Builder) str() string {
	return ''
}
