#!/bin/sh
# symbols.sh shard folder: lists what every file declares with the parser of V, to which it
# adds the places of the declarations, and compares it with what the server says.
set -eu
v=$RUNNER_TEMP/vlisting
cp -r "$VROOT" "$v"
parser=$v/vlib/v/parser/parser.v
hook() { # a pattern that has to be in the parser once, and what sed does there
	test "$(grep -c -- "$1" "$parser")" = 1 || { echo "the parser of V has changed: $1" >&2; exit 2; }
	sed -i "/$1/$2" "$parser"
}
signature='p.a.formatter_param_list_end[-1 - name_pos] = p.prev_tok_end'
hook '^fn (mut p Parser) top_level_stmt() flat.NodeId {$' 's/top_level_stmt/&_of_v/'
hook '^	\/\/ no body — extern\/C declaration$' "i $signature"
hook "^	name := '\${clean_type}.\${op_name}'\$" "i $signature"
hook '^	first_type_id := p.parse_type_name()$' 'i p.a.formatter_param_list_end[-1 - type_start] = int(name_pos.offset)'
hook '^			pos:            field_pos$' 's/field_pos/p.span_to(int(field_pos.offset))/'
sed -i '/^fn (mut p Parser) parse_top_level_comptime_if()/,/^}/s/p.parse_formatter_comptime_match(/p.judged_match(/' "$parser"
cp cmd/vjudge/symbols/parser.v "$v/vlib/v/parser/judge.v"
"$v/v" -o "$RUNNER_TEMP/listing" cmd/vjudge/symbols/main.v
find "$VROOT" \( -name '*.v' -o -name '*.vsh' \) | sort >"$RUNNER_TEMP/files.txt"
"$RUNNER_TEMP/listing" "$RUNNER_TEMP/files.txt" >"$RUNNER_TEMP/listing.tsv"
LISTING=$RUNNER_TEMP/listing.tsv go run ./cmd/vjudge -shard "$1" -out "$2" symbols "$VROOT"
