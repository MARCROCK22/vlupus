module builtin

pub struct map {
	key_bytes int
pub mut:
	len int
}

pub fn (mut m map) clear() {
}

pub fn (mut m map) delete(key voidptr) {
}

pub fn (m &map) keys() array {
	return array{}
}

pub fn (m &map) values() array {
	return array{}
}

pub fn (m &map) clone() map {
	return *m
}
