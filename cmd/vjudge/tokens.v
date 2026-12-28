// What V itself reads in a file. For each token of its scanner a line has where it is, its
// length and what it is; a `;` without length is one that V adds. Then come a line with a ?
// and where the scanner found something wrong, if it did, and one with a ! for each
// error of its parser, with the line of the file.
module main

import os
import strings
import v.parser
import v.pref
import v.scanner
import v.token

fn main() {
	path := os.args[1]
	prefs := pref.new_preferences()
	print(tokens(prefs, path, os.read_file(path)!))
	flush_stdout() // the parser may not come back
	mut p := parser.Parser.new(prefs)
	p.parse_file(path)
	for d in p.diagnostics {
		if d.file == path && d.severity !in ['warning:', 'notice:'] {
			println('! ${d.line} ${d.message.replace('\n', ' ')}')
		}
	}
	println('.')
}

fn tokens(prefs &pref.Preferences, path string, src string) string {
	mut files := token.FileSet.new()
	mut s := scanner.new_scanner(prefs, .scan_comments)
	s.init(files.add_file(path, src.len), src)
	mut out := strings.new_builder(src.len * 4)
	mut wrong := -1
	mut inside := []int{} // how many brackets are open in each interpolation
	mut piece := -1 // the end of the last token, if it was a string
	for {
		mut tok := s.scan()
		if tok == .colon && inside.len > 0 && inside.last() == 1 {
			// What follows is a format. The parser reads it in the same way.
			out.write_string('${s.pos} 1 :\n')
			from := s.offset
			s.in_str_inter_format = true
			for tok !in [.rcbr, .eof] {
				tok = s.scan()
			}
			out.write_string('${from} ${s.pos - from} format\n')
		}
		if wrong < 0 && s.diagnostics.any(it.severity != 'warning:') {
			wrong = s.pos
		}
		if tok == .eof {
			break
		}
		mut kind := tok.str()
		mut from := s.pos
		if tok == .semicolon && (from >= src.len || src[from] != `;`) {
			from = s.offset
		} else if tok == .comment {
			kind = 'comment'
		} else if tok == .lsbr && s.lit == '#' {
			kind = '#['
		} else if tok == .str_dollar {
			kind = '$'
			if from == piece {
				kind = '\${'
				inside << 0
			}
		}
		if inside.len > 0 {
			if tok in [.lpar, .lsbr, .lcbr, .attribute] {
				inside[inside.len - 1]++
			} else if tok in [.rpar, .rsbr, .rcbr] {
				inside[inside.len - 1]--
				if inside.last() == 0 && tok == .rcbr {
					inside.pop()
				}
			}
		}
		piece = if tok == .string { s.offset } else { -1 }
		out.write_string('${from} ${s.offset - from} ${kind}\n')
	}
	if wrong >= 0 {
		out.write_string('? ${wrong}\n')
	}
	return out.str()
}
