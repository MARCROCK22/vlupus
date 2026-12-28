// Lists what the files named in another file have, as the parser of V understands them:
// what they declare or, after `names`, all their names.
module main

import os
import v.parser
import v.pref

fn main() {
	mut prefs := pref.new_preferences()
	prefs.is_fmt = true
	prefs.preserve_comptime_conditionals = true
	prefs.supports_inline_asm = true
	for path in os.read_lines(os.args[1])! {
		if os.args.len > 2 {
			parser.judge_names(path, prefs)
		} else {
			parser.judge(path, prefs)
		}
	}
}
