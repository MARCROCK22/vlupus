// What the parser of V makes of many small programs. In the file they come one after the
// other, each after a line with its length. For each there is a line with a hash of its tree
// without the places, the line of the first error, or 0, and what it says.
module main

import os
import strings
import v.flat
import v.parser
import v.pref

fn main() {
	text := os.read_file(os.args[1])!
	mut prefs := pref.new_preferences()
	prefs.preserve_comptime_conditionals = true // or it does not read the code for others
	mut at := 0
	for at < text.len {
		from := text.index_after('\n', at) or { break } + 1
		to := from + text[at..from - 1].int()
		mut p := parser.Parser.new(prefs)
		a := p.parse_text('a.v', text[from..to])
		at = to
		mut line := 0
		mut said := ''
		for d in p.diagnostics {
			if d.severity !in ['warning:', 'notice:'] {
				line, said = d.line, d.message.replace('\n', ' ')
				break
			}
		}
		mut out := strings.new_builder(1000)
		write(a, flat.NodeId(a.nodes.len - 1), mut out)
		for n in a.nodes {
			if n.kind == .directive { // the attributes of a declaration are out of the tree
				out.write_string('${flat.source_type_name(n.typ)} ${n.generic_params()}')
			}
		}
		tree := out.str()
		println('${tree.hash():x} ${line} ${said}')
		if os.args.len > 2 {
			println(tree)
		}
		flush_stdout() // the parser may not come back from the next one
	}
}

fn write(a &flat.FlatAst, id flat.NodeId, mut out strings.Builder) {
	n := a.node(id)
	out.write_string('(${n.kind} ${n.op} ${n.is_mut} ${flat.source_type_name(n.typ)} ${n.value_text()} ${n.generic_params()} ${n.generic_constraints()} ${flat.source_type_name(n.enum_backing_type_id())}')
	for i in 0 .. n.children_count {
		write(a, a.child(n, i), mut out)
	}
	out.write_u8(`)`)
}
