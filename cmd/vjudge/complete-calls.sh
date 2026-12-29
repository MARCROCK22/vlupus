#!/bin/sh
# complete-calls.sh shard folder: builds a V that tells all it knows about the calls of a
# file, and compares it with the signatures that the server shows.
set -eu
types="$VROOT/vlib/v/types"
cp "$types/vls_query.v" "$RUNNER_TEMP/vls_query.v"
cp cmd/vjudge/complete-calls.v "$types/vjudge_calls.v"
sed -i -e 's/return tc.vls_signature_help(file_id, offset)/return tc.vjudge_calls(file_id)/' \
	-e "s/!path.ends_with('.vv'))/!path.ends_with('.vv') \&\& !path.ends_with('.vsh'))/" "$types/vls_query.v"
grep -q vjudge_calls "$types/vls_query.v"
time "$VROOT/v" -o "$VROOT/vcalls" "$VROOT/cmd/v"
time "$VROOT/v" -d ownership -gc none -o "$VROOT/vcalls_own" "$VROOT/cmd/v" # V leaves -ownership and -autofree to one like this
rm "$types/vjudge_calls.v" # the code to check is that of V
mv "$RUNNER_TEMP/vls_query.v" "$types/vls_query.v"
go run ./cmd/vjudge -shard "$1" -out "$2" complete-calls "$VROOT"
