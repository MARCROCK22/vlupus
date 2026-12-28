module main

struct Point {
	x int
}

fn main() {
	p := Point{
		x:  1
	}
	println(os.args)
	println(p.x)
}
