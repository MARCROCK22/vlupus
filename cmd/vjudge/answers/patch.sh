#!/bin/sh
# patch.sh folder: makes the V of that folder, of its master, answer about every name of the files
# that $V_ASK lists, and builds it as v_ask.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$1"
cp "$here/ask.v" vlib/v/types/vls_ask.v
slow() { # file function...
	file=vlib/v/types/$1; shift
	for f; do
		grep -q "^fn (tc &TypeChecker) $f(" "$file"
		sed -i "s/^fn (tc &TypeChecker) $f(/fn (tc \&TypeChecker) ${f}_slow(/" "$file"
	done
}
slow vls_query.v vls_target_at vls_node_around vls_decl_at
slow vls_locals.v vls_parent_id
slow vls_definition.v vls_source
slow vls_hover.v vls_builtin_method_decl vls_fn_decl_id
sed -i 's/^\tvls_typed_bodies .*/&\n\tvls_asked \&VlsAsked = unsafe { nil }/' vlib/v/types/checker.v
grep -q 'vls_asked &VlsAsked' vlib/v/types/checker.v
sed -i "s/^\ttc.vls_prefs = prefs\$/&\n\tif os.getenv('V_ASK') != '' {\n\t\ttc.vls_answer_all()\n\t\treturn\n\t}/" vlib/v/driver/driver.v
grep -q 'vls_answer_all' vlib/v/driver/driver.v
change() { # file before after: one line of it, wherever it is
	grep -qF "$2" "$1"
	V_BEFORE=$2 V_AFTER=$3 perl -pi -e 's/\Q$ENV{V_BEFORE}\E/$ENV{V_AFTER}/' "$1"
}
driver=vlib/v/driver/driver.v
# For JS it takes the files of that backend in the place of the ones for C.
change vlib/v/pref/pref.v "if file.ends_with('.js.v') && backend !in ['js', 'ts'] {" "if (file.ends_with('.js.v') && backend !in ['js', 'ts']) || (file.ends_with('.c.v') && backend == 'js' && os.getenv('V_ASK') != '') {"
change $driver "builtin_dir := builtin_dir_for_vroot(prefs.vroot)" "builtin_dir := builtin_dir_for_vroot(prefs.vroot) + if prefs.backend == 'js' && os.getenv('V_ASK') != '' && os.getenv('V_ASK_C') == '' { '/js' } else { '' }"
# What it has of its own, before the code of the program, is only asked about in this way.
change $driver "	a.user_code_start = a.nodes.len" "	a.user_code_start = if os.getenv('V_ASK_OWN') == '' { a.nodes.len } else { 0 }"
# It checks for wasm without that backend.
change cmd/v/full_compiler.v "fn full_compiler_is_required(args []string) bool {" "fn full_compiler_is_required(args []string) bool { if os.getenv('V_ASK') != '' { return false }"
change $driver "define_name.starts_with('gcboehm')" "define_name == 'gcboehm'"
change $driver "if parser_has_errors {" "if parser_has_errors && os.getenv('V_ASK_ANYWAY') == '' {"
./v -o v_try cmd/v # tells what is wrong in a few seconds
# With what -autofree needs, or V builds another compiler for each program that has it.
VFLAGS= ./v_try -cc gcc -prod -parallel-cc -d ownership -gc none -prealloc -o v_ask cmd/v
rm v_try
