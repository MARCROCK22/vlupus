#!/bin/sh
# tokens.sh shard folder: builds what asks the scanner and the parser of V, and judges
# with it.
set -eu
export VTOKENS="$RUNNER_TEMP/vtokens"
"$VROOT/v" -o "$VTOKENS" cmd/vjudge/tokens.v
go run ./cmd/vjudge -shard "$1" -out "$2" tokens "$VROOT"
