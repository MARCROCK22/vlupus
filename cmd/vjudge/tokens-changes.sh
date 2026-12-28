#!/bin/sh
# tokens-changes.sh shard folder: builds what asks the parser of V about many programs, and
# judges with it.
set -eu
export VCHANGES="$RUNNER_TEMP/vchanges"
"$VROOT/v" -o "$VCHANGES" cmd/vjudge/changes.v
go run ./cmd/vjudge -shard "$1" -out "$2" tokens-changes "$VROOT"
