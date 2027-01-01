#!/bin/sh
# errors.sh shard dir: checks the errors in the code of V, and in the examples that its documents have: each
# of those is a program. What vdoc writes, the changes of old versions and the contexts of memory only have
# the heads of functions, or bits of them.
set -eu
find "$VROOT" -name '*.md' ! -path '*/testdata/*' ! -path '*/changelogs*' ! -name allocator-contexts.md -print0 | LC_ALL=C sort -z | xargs -0 awk -v to="$VROOT/examples_in_documents" '
	/^[ \t]*```v([ \t]+(nofmt|okfmt))*[ \t\r]*$/ {
		dir = sprintf("%s/%04d", to, ++n)
		system("mkdir -p " dir)
		file = dir "/a.v"
		printf "// %s:%d\n", substr(FILENAME, length(to) - length("examples_in_documents") + 1), FNR >file
		next
	}
	/^[ \t]*```/ {
		if (file) close(file)
		file = ""
		next
	}
	file { print >file }
	END { print n, "examples in the documents" }'
go run ./cmd/vjudge -shard "$1" -out "$2" errors "$VROOT"
