#!/bin/sh
# names.sh shard folder
set -eu
export ANSWERS="$RUNNER_TEMP/answers" EXAMPLES="$2/unjudged.txt"
sh cmd/vjudge/answers.sh "$ANSWERS"
go run ./cmd/vjudge -shard "$1" -out "$2" names "$VROOT"
