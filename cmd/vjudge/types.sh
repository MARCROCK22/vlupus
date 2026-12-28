#!/bin/sh
# types.sh shard folder
set -eu
export ANSWERS="$RUNNER_TEMP/answers"
sh cmd/vjudge/answers.sh "$ANSWERS"
go run ./cmd/vjudge -shard "$1" -out "$2" types "$VROOT"
