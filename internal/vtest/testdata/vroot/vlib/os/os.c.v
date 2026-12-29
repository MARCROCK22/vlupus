module os

pub const args = []string{}

// read_file reads all text from the file at `path`.
pub fn read_file(path string) !string {
	return error(path)
}

pub struct File {}

pub fn exists(path string) bool {
	return is_there(path)
}

pub fn getenv_opt(key string) ?string {
	return none
}
