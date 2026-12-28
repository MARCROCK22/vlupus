// The comments that `v doc` gives to each declaration of a file: a line for each one has
// where it is and its text, with \\ and \n escaped.
module main

import document as doc
import os

fn show(node doc.DocNode) {
	text := node.comments.map(it.text.trim_left('\x01')).join('\n')
	println('${node.pos.offset}\t' + text.replace('\\', '\\\\').replace('\n', '\\n'))
	for child in node.children {
		show(child)
	}
	for other in node.variants {
		show(other)
	}
}

fn main() {
	// It leaves out the tests and what is for another system, which it knows by the name.
	folder := os.join_path(os.temp_dir(), 'docs-${os.getpid()}')
	os.mkdir(folder)!
	defer {
		os.rmdir_all(folder) or {}
	}
	os.cp(os.args[1], os.join_path(folder, 'file.v'))!
	d := doc.generate(folder, false, true, .auto)!
	for _, node in d.contents {
		show(node)
	}
}
