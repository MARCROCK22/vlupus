#!/bin/sh
# run.sh track shard: checks a part of the code of V, which is in $VROOT. A track that
# needs more has its own script.
set -eu
mkdir -p "$RUNNER_TEMP/judge"
if [ -f "cmd/vjudge/$1.sh" ]; then
	sh "cmd/vjudge/$1.sh" "$2" "$RUNNER_TEMP/judge"
else
	go run ./cmd/vjudge -shard "$2" -out "$RUNNER_TEMP/judge" "$1" "$VROOT"
fi
