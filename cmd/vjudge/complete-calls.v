module types

import v.flat

// vjudge_calls writes every call of a file, as vls_signature_help would describe each: where
// it is, where each argument is, what it calls, and the name, the parameters and the
// result of that.
fn (mut tc TypeChecker) vjudge_calls(file_id int) string {
	mut signatures := map[string]string{}
	mut out := []string{}
	for skipped in [false, true] {
		from := if skipped { tc.a.nodes.len } else { 0 }
		if skipped && !tc.vls_add_skipped_branches(file_id) {
			break
		}
		for idx in from .. tc.a.nodes.len {
			node := tc.a.nodes[idx]
			if node.kind != .call || node.pos.id != file_id || node.children_count == 0 {
				continue
			}
			id := flat.NodeId(idx)
			tc.vls_type_generic_body(id)
			tc.vls_enter_file(file_id)
			call := tc.a.node(id)
			mut args := []string{}
			for i in 1 .. call.children_count {
				arg := tc.a.child_node(call, i)
				kind := if arg.kind == .field_init { 1 } else { 0 }
				args << '${arg.pos.offset}-${arg.pos.end}-${kind}'
			}
			resolved := tc.vls_call_target(id, tc.a.child(call, 0)) or { '' }
			if resolved != '' && resolved !in signatures {
				signatures[resolved] = if sig := tc.vls_signature(resolved) {
					'${sig.name}\x02${sig.params.join('\x03')}\x02${sig.ret}'
				} else {
					''
				}
			}
			out << '${skipped} ${call.pos.offset} ${call.pos.end} ${args.join(',')}\x02${resolved}\x02${signatures[resolved]}'.replace('\n', ' ')
		}
	}
	return out.join('\x01')
}
