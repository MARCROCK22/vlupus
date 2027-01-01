module builtin

// IError holds information about an error instance.
pub interface IError {
	msg() string
	code() int
}

pub struct Error {}

pub fn (err Error) msg() string {
	return ''
}

pub fn (err Error) code() int {
	return 0
}

// error returns a default error instance containing the error given in `message`.
pub fn error(message string) IError {
	return Error{}
}

pub fn error_with_code(message string, code int) IError {
	return Error{}
}

pub struct VAttribute {
pub:
	name string
	arg  string
}

pub struct FieldData {
pub:
	name          string
	typ           int
	unaliased_typ int

	attrs      []string
	attributes []VAttribute
	is_pub     bool
	is_mut     bool
	is_embed   bool

	is_shared bool
	is_atomic bool
	is_option bool

	is_array  bool
	is_map    bool
	is_chan   bool
	is_enum   bool
	is_struct bool
	is_alias  bool

	indirections u8
}

// println prints a message with a line end, to stdout.
pub fn println(s string) {
}

pub fn print(s string) {
}

pub fn eprintln(s string) {
}

pub fn copy(mut dst []u8, src []u8) int {
	return 0
}

@[noreturn]
pub fn panic(s string) {
	for {}
}

@[noreturn]
pub fn exit(code int) {
	for {}
}

pub struct VAttribute {
pub:
	name string
}

pub struct VariantData {
pub:
	typ int
}

// EnumData is what `$for` goes over in the values of an enum.
pub struct EnumData {
pub:
	name       string
	value      i64
	attrs      []string
	attributes []VAttribute
}
