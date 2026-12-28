module types

import os
import strings
import v.flat
import v.pref
import v.scanner

// VlsAsked is what the questions about all the names of a program share. V walks its nodes
// for each question, which is only fine for one.
@[heap]
pub struct VlsAsked {
mut:
	nodes_len int
	by_file   map[int][]int // the nodes of each file
	ranges    map[int]int   // the slice whose bound a node is
	fns       map[string]int
	methods   map[string]int
	sources   map[int]string
	ends      map[int]int // where each declaration ends
	// Of the file that is asked about:
	file_id     int = -1
	conditional bool
	names       []int  // the node whose name is at each byte, or -1
	around      []int  // the innermost node around each byte, or -1
	text        []bool // whether each byte is in a comment or a string
	decls       []VlsPos // each function or type, its node as the file, and where it begins
}

struct VlsAnswer {
	hover string
	at    VlsPos
	found bool
}

struct VlsWord {
	at      int
	text    string
	keyword bool
}

// How many names a process answers about: the memory that answers take is never freed.
const vls_names_at_once = 20_000

// vls_answer_all writes in the file $V_ANSWERS the hover and the definition of the names
// of the files that $V_ASK lists, from the one with the number $V_FROM on. It ends with a
// line Z when there are no more.
pub fn (mut tc TypeChecker) vls_answer_all() {
	mut x := &VlsAsked{}
	for i in tc.top_level_idx {
		node := tc.a.nodes[i]
		if node.kind !in [.fn_decl, .c_fn_decl] {
			continue
		}
		if node.value !in x.methods {
			x.methods[node.value] = i
		}
		if node.kind == .fn_decl {
			file := tc.a.source_files[int(node.pos.id)] or { continue }
			key := '${node.value}\t${file.name}'
			if key !in x.fns {
				x.fns[key] = i
			}
		}
	}
	for id, _ in tc.a.source_files {
		x.sources[id] = tc.vls_source(id)
	}
	mut paths := map[int]string{}
	for id, file in tc.a.source_files {
		paths[id] = os.real_path(file.name)
	}
	tc.vls_asked = x
	answers := os.getenv('V_ANSWERS')
	from := os.getenv('V_FROM').int()
	to := from + vls_names_at_once
	mut before := 0 // the names of the files that come first
	for path in os.read_lines(os.getenv('V_ASK')) or { panic(err) } {
		mut file_id := -1
		for id, name in paths {
			if name == path {
				file_id = id
				break
			}
		}
		if file_id < 0 {
			continue
		}
		words := vls_words(x.sources[file_id])
		first, end := from - before, to - before
		before += words.len
		if end <= 0 || first >= words.len && first > 0 {
			continue
		}
		if first <= 0 {
			vls_append(answers, 'F\t${path}\n')
		}
		tc.vls_asked_file(file_id)
		vls_append(answers, tc.vls_answer_words(file_id, words[int_max(first, 0)..int_min(end, words.len)], paths))
		if end >= words.len {
			vls_append(answers, 'E\n')
		}
	}
	if before <= to {
		vls_append(answers, 'Z\n')
	}
}

fn vls_append(path string, text string) {
	mut f := os.open_append(path) or { panic(err) }
	f.write_string(text) or { panic(err) }
	f.close()
}

fn (mut tc TypeChecker) vls_answer_words(file_id int, words []VlsWord, paths map[int]string) string {
	source := tc.vls_source(file_id)
	mut b := strings.new_builder(1 << 20)
	for word in words {
		answer := tc.vls_answer_name(file_id, word.at, source)
		if word.keyword && !answer.found && answer.hover == '' {
			continue
		}
		b.write_string('${word.at}\t${word.text}\t')
		if answer.found {
			b.write_string('${paths[answer.at.file_id] or { '?' }}:${answer.at.offset}')
		}
		b.write_string('\t')
		b.writeln(answer.hover.replace_each(['\\', '\\\\', '\n', '\\n', '\t', '\\t', '\r', '\\r']))
	}
	return b.str()
}

fn vls_words(source string) []VlsWord {
	mut words := []VlsWord{}
	mut s := scanner.new_scanner(&pref.Preferences{}, .normal)
	s.init(unsafe { nil }, source)
	for _ in 0 .. 2 * source.len + 2 {
		tok := s.scan()
		if tok == .eof {
			break
		}
		if tok == .name || tok.is_keyword() {
			words << VlsWord{s.pos, s.lit, tok != .name}
		}
	}
	return words
}

// vls_answer_name is vls_answer for a hover and a definition at once.
fn (mut tc TypeChecker) vls_answer_name(file_id int, offset int, source string) VlsAnswer {
	mut target := tc.vls_target_at(file_id, offset, source) or {
		VlsTarget{
			id: flat.NodeId(-1)
		}
	}
	if int(target.id) < 0 && tc.vls_asked.conditional && tc.vls_add_skipped_branches(file_id) {
		target = tc.vls_target_at(file_id, offset, source) or { target }
	}
	if int(target.id) >= 0 {
		tc.vls_type_generic_body(target.id)
		hover := tc.vls_hover_declaration(target)
		at := tc.vls_definition_at(target) or {
			return VlsAnswer{
				hover: hover
			}
		}
		return VlsAnswer{hover, at, true}
	}
	if tc.vls_asked.text[offset] {
		return VlsAnswer{}
	}
	if id := tc.vls_node_around(file_id, offset) {
		tc.vls_type_generic_body(id)
	}
	tc.vls_enter_file(file_id)
	words := vls_type_words_at(source, offset)
	mut hover := ''
	for word in words {
		if text := tc.vls_type_param_hover_at(file_id, offset, word) {
			hover = text
			break
		}
		if text := tc.vls_condition_value_hover_at(file_id, offset, source, word) {
			hover = text
			break
		}
		if text := tc.vls_type_declaration(word) {
			hover = text
			break
		}
	}
	for word in words {
		if at := tc.vls_type_param_definition_at(file_id, offset, word) {
			return VlsAnswer{hover, at, true}
		}
		if at := tc.vls_type_definition(word) {
			return VlsAnswer{hover, at, true}
		}
	}
	return VlsAnswer{
		hover: hover
	}
}

// What follows answers as the functions of these names, which patch.sh calls *_slow.

fn (tc &TypeChecker) vls_asked_file(file_id int) &VlsAsked {
	mut x := tc.vls_asked
	if x.nodes_len != tc.a.nodes.len {
		first := int_max(x.nodes_len, tc.a.user_code_start) // questions only add nodes
		x.nodes_len = tc.a.nodes.len
		x.file_id = -1
		for idx in first .. tc.a.nodes.len {
			node := tc.a.nodes[idx]
			x.by_file[int(node.pos.id)] << idx
			if node.kind != .index || node.value != 'range' {
				continue
			}
			for i in 1 .. node.children_count {
				child := int(tc.a.child(&node, i))
				if child !in x.ranges {
					x.ranges[child] = idx
				}
			}
		}
	}
	if x.file_id == file_id {
		return x
	}
	x.file_id = file_id
	source := tc.vls_source(file_id)
	x.conditional = source.contains('\$if')
	x.names = []int{len: source.len + 1, init: -1}
	x.around = []int{len: source.len + 1, init: -1}
	x.text = []bool{len: source.len + 1}
	x.decls = []VlsPos{}
	mut name_len := []int{len: source.len + 1, init: max_int}
	mut around_len := []int{len: source.len + 1, init: max_int}
	for idx in x.by_file[file_id] {
		node := tc.a.nodes[idx]
		if node.kind in [.fn_decl, .struct_decl, .interface_decl, .type_decl] {
			x.decls << VlsPos{idx, vls_decl_start(source, node)}
		}
		from, to := int(node.pos.offset), int(node.pos.end)
		for at in int_max(from, 0) .. int_min(to, source.len) + 1 {
			if to - from < around_len[at] {
				around_len[at] = to - from
				x.around[at] = idx
			}
		}
		start, end := tc.vls_node_name(idx, source) or { continue }
		for at in int_max(start, 0) .. int_min(end, source.len) + 1 {
			if end - start < name_len[at] {
				name_len[at] = end - start
				x.names[at] = idx
			}
		}
	}
	mut s := scanner.new_scanner(&pref.Preferences{}, .scan_comments)
	s.init(unsafe { nil }, source)
	for _ in 0 .. 2 * source.len + 2 {
		tok := s.scan()
		if tok == .eof {
			break
		}
		if tok in [.comment, .string, .char] {
			for at in s.pos .. int_min(s.offset, source.len) {
				x.text[at] = true
			}
		}
	}
	return x
}

fn (tc &TypeChecker) vls_node_name(idx int, source string) ?(int, int) {
	node := tc.a.nodes[idx]
	if node.kind == .field_init {
		start, end := tc.vls_field_init_name_span(node, source)?
		return start, end
	}
	if node.kind == .param && !vls_spells_its_name(node, source) {
		start, end := tc.vls_receiver_name_span(flat.NodeId(idx), node, source)?
		return start, end
	}
	start, end := vls_name_span(node, source)?
	return start, end
}

fn (tc &TypeChecker) vls_target_at(file_id int, offset int, source string) ?VlsTarget {
	if isnil(tc.vls_asked) {
		return tc.vls_target_at_slow(file_id, offset, source)
	}
	idx := tc.vls_asked_file(file_id).names[offset]
	if idx < 0 {
		return none
	}
	start, end := tc.vls_node_name(idx, source)?
	return VlsTarget{
		id:      flat.NodeId(idx)
		file_id: file_id
		start:   start
		end:     end
		source:  source
	}
}

fn (tc &TypeChecker) vls_node_around(file_id int, offset int) ?flat.NodeId {
	if isnil(tc.vls_asked) {
		return tc.vls_node_around_slow(file_id, offset)
	}
	idx := tc.vls_asked_file(file_id).around[offset]
	if idx < 0 {
		return none
	}
	return flat.NodeId(idx)
}

fn (tc &TypeChecker) vls_decl_at(file_id int, offset int) ?flat.NodeId {
	if isnil(tc.vls_asked) {
		return tc.vls_decl_at_slow(file_id, offset)
	}
	mut x := tc.vls_asked_file(file_id)
	source := tc.vls_source(file_id)
	mut best := -1
	mut best_start := -1
	for decl in x.decls {
		if decl.offset <= offset && decl.offset > best_start {
			best = decl.file_id
			best_start = decl.offset
		}
	}
	if best < 0 {
		return none
	}
	// It reads the whole declaration to tell if an offset is inside: look for its end once.
	if best !in x.ends {
		mut low, mut high := best_start - 1, source.len + 1
		for high - low > 1 {
			middle := (low + high) / 2
			if tc.vls_decl_contains_offset(tc.a.nodes[best], middle) {
				low = middle
			} else {
				high = middle
			}
		}
		x.ends[best] = low
	}
	if offset > x.ends[best] {
		return none
	}
	return flat.NodeId(best)
}

// vls_known_parent is direct_parent_id without a look at every node for those that have
// no parent: what a question adds comes with the index of its parents.
fn (tc &TypeChecker) vls_known_parent(id flat.NodeId) flat.NodeId {
	idx := int(id)
	if isnil(tc.vls_asked) || idx < 0 {
		return tc.direct_parent_id(id)
	}
	if idx < tc.direct_parent_ids.len {
		return tc.direct_parent_ids[idx]
	}
	return if idx < tc.rewritten_parent_ids.len {
		tc.rewritten_parent_ids[idx]
	} else {
		tc.direct_parent_id(id)
	}
}

fn (tc &TypeChecker) vls_parent_id(id flat.NodeId) flat.NodeId {
	parent := tc.vls_known_parent(id)
	if !tc.valid_node_id(parent) || tc.a.node(parent).kind != .range
		|| tc.valid_node_id(tc.vls_known_parent(parent)) {
		return parent
	}
	if isnil(tc.vls_asked) || tc.vls_asked.nodes_len != tc.a.nodes.len {
		return tc.vls_parent_id_slow(id)
	}
	return flat.NodeId(tc.vls_asked.ranges[int(id)] or { return parent })
}

fn (tc &TypeChecker) vls_source(file_id int) string {
	if !isnil(tc.vls_asked) {
		return tc.vls_asked.sources[file_id] or { '' }
	}
	return tc.vls_source_slow(file_id)
}

fn (tc &TypeChecker) vls_builtin_method_decl(method string) ?flat.NodeId {
	if isnil(tc.vls_asked) {
		return tc.vls_builtin_method_decl_slow(method)
	}
	return flat.NodeId(tc.vls_asked.methods[method] or { return none })
}

fn (tc &TypeChecker) vls_fn_decl_id(resolved string) ?flat.NodeId {
	if isnil(tc.vls_asked) {
		return tc.vls_fn_decl_id_slow(resolved)
	}
	file := tc.fn_type_files[resolved] or { return none }
	module_name := tc.fn_type_modules[resolved] or { '' }
	local := if module_name !in ['', 'main', 'builtin'] && resolved.starts_with('${module_name}.') {
		resolved[module_name.len + 1..]
	} else {
		resolved
	}
	return flat.NodeId(tc.vls_asked.fns['${local}\t${file}'] or { return none })
}
