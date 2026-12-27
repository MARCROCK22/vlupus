module http

pub enum Method {
	get
	post
}

@[params]
pub struct FetchConfig {
pub:
	url    string @[required]
	method Method
	data   string
}

pub struct Response {
pub:
	body        string
	status_code int
}

// fetch sends an HTTP request.
pub fn fetch(config FetchConfig) !Response {
	return error('')
}
