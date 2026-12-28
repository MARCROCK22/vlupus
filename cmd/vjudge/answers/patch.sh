#!/bin/sh
# patch.sh folder: makes the V 0.5.3 of that folder answer about every name of the files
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
./v -o v_try cmd/v # tells what is wrong in a few seconds
# With what -autofree needs, or V builds another compiler for each program that has it.
VFLAGS= ./v_try -cc gcc -prod -parallel-cc -d ownership -gc none -prealloc -o v_ask cmd/v
rm v_try
