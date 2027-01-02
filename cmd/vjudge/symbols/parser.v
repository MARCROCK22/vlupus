module parser

import strings
import v.flat
import v.pref
import v.scanner
import v.token

// symbols.sh adds this file to the parser of V, to know where each declaration begins and
// ends. That goes in the tables of the formatter, with negative numbers, which it does not use.

fn (mut p Parser) top_level_stmt() flat.NodeId {
	start := p.tok_pos
	id := p.top_level_stmt_of_v()
	if int(id) >= 0 { // attributes and `pub` ask again, and the first one that asks ends last
		p.a.formatter_node_ends[-2 - 2 * int(id)] = start
		p.a.formatter_node_ends[-3 - 2 * int(id)] = p.prev_tok_end
	}
	return id
}

// judged_match parses the declarations in the branches of a `$match`, which the formatter
// only copies.
fn (mut p Parser) judged_match(start int) flat.NodeId {
	for p.tok != .lcbr && p.tok != .eof {
		p.next()
	}
	p.next()
	mut ids := []flat.NodeId{}
	for p.tok != .rcbr && p.tok != .eof {
		if p.tok == .lcbr {
			ids << p.top_level_block_stmt()
		} else {
			p.next()
		}
	}
	p.next()
	children := p.add_children(ids)
	return p.a.add_node(flat.Node{
		kind:           .comptime_if
		children_start: children
		children_count: flat.child_count(ids.len)
		pos:            token.new_span(p.cur_file_id, start, p.prev_tok_end)
	})
}

// judge prints what a file has, each thing in a line, with places in bytes.
pub fn judge(path string, prefs &pref.Preferences) {
	mut p := Parser.new(prefs)
	p.parse_into(path)
	mut wrong := ''
	for d in p.diagnostics {
		if d.severity in ['', 'error:'] {
			wrong = d.message.replace('\n', ' ').replace('\t', ' ')
			break
		}
	}
	mut out := strings.new_builder(4096)
	out.writeln('F\t${path}\t${wrong}')
	for c in p.a.comments {
		out.writeln('C\t${c.pos.offset}\t${c.pos.end}')
	}
	if p.a.file_node_ids.len > 1 {
		file := p.a.node(flat.NodeId(int(p.a.file_node_ids.last())))
		for id in p.a.children_of(file) {
			p.judge_decl(mut out, id)
		}
	}
	p.judge_brackets(mut out)
	print(out.str())
}

// judge_decl prints a declaration as D, level, kind, start, end, place of the name, end of
// the signature, and type, which is that of the receiver for a method.
fn (p &Parser) judge_decl(mut out strings.Builder, id flat.NodeId) {
	node := p.a.node(id)
	at := int(node.pos.offset)
	start := p.a.formatter_node_ends[-2 - 2 * int(id)]
	end := p.a.formatter_node_ends[-3 - 2 * int(id)]
	noted := p.a.formatter_param_list_end[-1 - at]
	match node.kind {
		.fn_decl, .c_fn_decl {
			value := node.value_text().trim_string_left('V:')
			mut kind := 'fn'
			mut typ := ''
			if value.contains(flat.static_type_method_name_marker) {
				kind = 'static'
				typ = value.all_before(flat.static_type_method_name_marker)
				if typ == 'WASM' { // which are imported, as those of C
					kind = 'foreign'
				}
			} else if value.contains(':') {
				kind = 'foreign' // JS:console.log
				typ = value.replace_once(':', '.').all_before_last('.')
			} else if node.children_count > 0 && p.a.child_node(node, 0).kind == .param
				&& p.a.child_node(node, 0).op == .dot {
				kind = 'method'
				typ = p.a.child_node(node, 0).typ_text()
			}
			out.writeln('D\t0\t${kind}\t${start}\t${end}\t${at}\t${noted}\t${typ}')
		}
		.struct_decl {
			kind := if 'union' in node.typ_text().split(',') { 'union' } else { 'struct' }
			out.writeln('D\t0\t${kind}\t${start}\t${end}\t${at}\t0\t')
			for child in p.a.children_of(node) {
				field := p.a.node(child)
				flags := field.generic_params()
				what := if (flags.len > 0 && flags[0].contains('e')) || field.typ_text() == '' {
					'embed'
				} else {
					'field'
				}
				p.judge_field(mut out, what, child)
			}
		}
		.interface_decl {
			out.writeln('D\t0\tinterface\t${start}\t${end}\t${at}\t0\t')
			for child in p.a.children_of(node) {
				field := p.a.node(child)
				kind := if field.op == .dot {
					'required'
				} else if field.typ_text() == '' {
					'embed'
				} else {
					'field'
				}
				p.judge_field(mut out, kind, child)
			}
		}
		.enum_decl {
			out.writeln('D\t0\tenum\t${start}\t${end}\t${at}\t0\t')
			// Those inside a `$if` are no children of anything.
			mut fields := []flat.NodeId{}
			for i := int(id) - 1; i >= 0; i-- {
				field := p.a.node(flat.NodeId(i))
				if field.kind == .enum_field {
					if int(field.pos.offset) < at {
						break
					}
					fields << flat.NodeId(i)
				}
			}
			for field in fields.reverse() {
				p.judge_field(mut out, 'value', field)
			}
		}
		.type_decl {
			out.writeln('D\t0\ttype\t${start}\t${end}\t${noted}\t0\t')
		}
		.const_decl, .global_decl {
			kind := if node.kind == .const_decl { 'const' } else { 'global' }
			word := if node.kind == .const_decl { 'const' } else { '__global' }
			grouped := p.s.src[at + word.len..].trim_space().starts_with('(')
			for child in p.a.children_of(node) {
				if grouped {
					p.judge_field(mut out, kind, child)
				} else {
					out.writeln('D\t0\t${kind}\t${start}\t${end}\t${p.a.node(child).pos.offset}\t0\t')
				}
			}
		}
		.comptime_if, .block, .expr_stmt {
			for child in p.a.children_of(node) {
				if p.a.node(child).kind != .block || node.kind == .comptime_if {
					p.judge_decl(mut out, child)
				}
			}
		}
		.import_decl {
			out.writeln('I\t${start}\t${end}')
		}
		.module_decl {
			out.writeln('M\t${node.value_text()}')
		}
		else {}
	}
}

fn (p &Parser) judge_field(mut out strings.Builder, kind string, id flat.NodeId) {
	field := p.a.node(id)
	level := if kind in ['const', 'global'] { 0 } else { 1 }
	typ := field.typ_text().replace('\n', ' ').replace('\t', ' ')
	at := p.after_attributes(int(field.pos.offset))
	end := if at == int(field.pos.offset) {
		int(field.pos.end)
	} else {
		at + field.value_text().len
	}
	out.writeln('D\t${level}\t${kind}\t${at}\t${end}\t${at}\t${end}\t${typ}')
}

// after_attributes returns where the name of a method of an interface is, which V has in the attributes before it.
fn (p &Parser) after_attributes(from int) int {
	src := p.s.src
	mut at := from
	for src[at..].starts_with('@[') {
		close := src[at..].index(']') or { return from }
		at += close + 1
		for at < src.len && src[at].is_space() {
			at++
		}
	}
	return at
}

// judge_brackets prints the attributes, and the pairs of brackets and the strings that take
// more than one line.
fn (p &Parser) judge_brackets(mut out strings.Builder) {
	file := p.a.source_files[p.cur_file_id] or { return }
	src := p.s.src
	mut s := scanner.new_scanner(p.prefs, .scan_comments)
	s.init(file, src)
	mut open := []int{}
	mut texts := []int{} // strings that an interpolation has interrupted
	for {
		goes_on := s.in_str_incomplete && texts.len > 0
		tok := s.scan()
		if tok == .eof {
			break
		}
		if tok == .hash && src[..s.pos].all_after_last('\n').trim_space() != '' {
			s.offset = s.pos + 1 // a number in assembly
		}
		if tok in [.lcbr, .lsbr, .lpar, .attribute] {
			open << s.pos
		} else if tok in [.rcbr, .rsbr, .rpar] && open.len > 0 {
			from := open.pop()
			interpolation := from > 0 && src[from - 1] == `$`
			if src[from] == `@` || (!interpolation && src[from..s.offset].contains('\n')) {
				out.writeln('B\t${from}\t${s.offset}')
			}
		} else if tok == .string {
			from := if goes_on { texts.pop() } else { s.pos }
			mut unfinished := s.str_parent_quotes.len
			if s.in_str_inter {
				unfinished++
			}
			if unfinished > texts.len {
				texts << from
			} else if src[from..s.offset].contains('\n') {
				out.writeln('S\t${from}\t${s.offset}')
			}
		}
	}
}

// judge_names prints every name of a file as N, where it begins and ends, and what it
// declares there, which is nothing for most of them.
pub fn judge_names(path string, prefs &pref.Preferences) {
	mut p := Parser.new(prefs)
	p.parse_into(path)
	file := p.a.source_files[p.cur_file_id] or { return }
	mut methods := map[int]bool{}
	mut types := map[int]string{}
	mut declared := p.judge_locals(mut methods, mut types)
	mut idents := map[int]bool{} // a keyword can be one
	for i in 0 .. p.a.nodes.len {
		node := p.a.node(flat.NodeId(i))
		if node.kind in [.ident, .field_init] && int(node.pos.offset) > 0 {
			idents[int(node.pos.offset)] = true
		}
	}
	mut names := [][]int{}
	mut s := scanner.new_scanner(p.prefs, .normal)
	s.init(file, p.s.src)
	mut before := token.Token.eof
	mut receiver := -1
	mut typ := '' // what kind of type the next name declares
	for {
		tok := s.scan()
		if tok == .eof {
			break
		}
		if s.pos in methods { // V does not keep where the name of its receiver is
			declared[receiver] = 'parameter'
		}
		if tok == .lpar && before == .key_fn {
			receiver = 0
		} else if tok == .name && receiver == 0 {
			receiver = s.pos
		}
		if s.pos in types {
			typ = types[s.pos]
		} else if typ != '' && tok == .name && !p.s.src[s.offset..].starts_with('.') {
			declared[s.pos] = typ
			typ = ''
		} else if tok == .lcbr {
			typ = ''
		}
		if tok == .name || s.pos in declared
			|| (tok.is_keyword() && (before == .dot || s.pos in idents)) {
			names << [s.pos, s.offset]
		}
		before = tok
	}
	mut out := strings.new_builder(names.len * 16)
	out.writeln('F\t${path}\t')
	for name in names {
		out.writeln('N\t${name[0]}\t${name[1]}\t${declared[name[0]] or { '' }}')
	}
	print(out.str())
}

// judge_locals returns where the names of variables, parameters, labels and fields are, and
// tells which functions have a receiver, and where the keywords that declare a type are.
fn (p &Parser) judge_locals(mut methods map[int]bool, mut types map[int]string) map[int]string {
	mut declared := map[int]string{}
	for i in 0 .. p.a.nodes.len {
		node := p.a.node(flat.NodeId(i))
		mut kind := 'variable'
		mut ids := []flat.NodeId{}
		match node.kind {
			.param {
				mut at := int(node.pos.offset)
				if p.s.src[at..].starts_with('mut ') {
					at += 4
				}
				if node.op != .dot && node.value_text() !in ['', '_']
					&& p.s.src[at..].starts_with(node.value_text())
					&& !p.s.src[at + node.value_text().len..].trim_left(' ').starts_with(')') { // the type
					declared[at] = 'parameter'
				}
			}
			.struct_decl, .interface_decl {
				if p.a.contextual_anon_struct_types[flat.source_type_id(node.value_text())] {
					continue // it is made from the arguments of a call
				}
				if node.kind == .interface_decl {
					types[int(node.pos.offset)] = 'interface'
				} else if p.s.src[int(node.pos.offset)..].starts_with('struct') {
					types[int(node.pos.offset)] = 'struct'
				}
				for child in p.a.children_of(node) {
					field := p.a.node(child)
					flags := field.generic_params()
					if field.pos.end <= field.pos.offset {
						continue // of a variant
					}
					declared[p.after_attributes(int(field.pos.offset))] = if field.op == .dot {
						'required'
					} else if (flags.len > 0 && flags[0].contains('e')) || field.typ_text() == '' {
						'embed'
					} else {
						'field'
					}
				}
			}
			.select_branch {
				if node.value_text() == 'recv' {
					ids << p.a.child(node, 0)
				}
			}
			.match_branch { // `Sum.Variant(x)`
				for n in 0 .. node.value_text().int() {
					cond := p.a.child_node(node, n)
					if cond.kind == .call && p.a.child_node(cond, 0).kind == .selector
						&& p.a.child_node(cond, 0).value_text().starts_with_capital() {
						for arg in 1 .. int(cond.children_count) {
							ids << p.a.child(cond, arg)
						}
					}
				}
			}
			.comptime_for {
				mut at := int(node.pos.offset) + 4 // after `$for`
				for p.s.src[at] == ` ` {
					at++
				}
				if p.s.src[at] != `_` {
					declared[at] = 'variable'
				}
			}
			.fn_decl, .c_fn_decl {
				if node.children_count > 0 && p.a.child_node(node, 0).kind == .param
					&& p.a.child_node(node, 0).op == .dot
					&& p.a.child_node(node, 0).value_text() !in ['', '_'] {
					methods[int(node.pos.offset)] = true
				}
			}
			.label_stmt {
				declared[int(node.pos.offset)] = 'label'
			}
			.lambda_expr {
				kind = 'parameter'
				for n in 0 .. int(node.children_count) - 1 {
					ids << p.a.child(node, n)
				}
			}
			.for_in_stmt {
				ids << p.a.child(node, 0)
				ids << p.a.child(node, 1)
			}
			.decl_assign { // `a, b := c, d` is a, c, b, d; and `a, b := c()` is a, c, b
				all := int(node.children_count)
				mut left := if all <= 2 { 1 } else { all - 1 }
				count := node.value_text().int()
				if node.value_text().is_int() && count > 0 && count <= all {
					left = count
				}
				right := all - left
				for n in 0 .. left {
					ids << p.a.child(node, if n < right { 2 * n } else { right + n })
				}
			}
			else {}
		}
		for id in ids {
			if int(id) >= 0 && p.a.node(id).kind == .ident && p.a.node(id).value_text() != '_'
				&& !p.s.src[int(p.a.node(id).pos.offset)].is_digit() {
				declared[int(p.a.node(id).pos.offset)] = kind
			}
		}
	}
	return declared
}
