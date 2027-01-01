module builtin

pub enum ChanState {
	success
	not_ready
	closed
}

pub fn (ch chan) try_push(obj voidptr) ChanState {
	return .success
}

pub fn (ch chan) try_pop(obj voidptr) ChanState {
	return .success
}
