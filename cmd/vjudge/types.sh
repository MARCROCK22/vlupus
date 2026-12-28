#!/bin/sh
# types.sh shard folder
set -eu
export ANSWERS="$RUNNER_TEMP/answers"
sh cmd/vjudge/answers.sh "$ANSWERS"
go build -o "$RUNNER_TEMP/vjudge" ./cmd/vjudge
status=0
case $1 in 1/*) "$VROOT/v" -stats test cmd/vjudge/typeof || status=$? ;; esac
"$RUNNER_TEMP/vjudge" -shard "$1" -out "$2" types "$VROOT" >"$2/types.txt" || status=$?
cat "$2/types.txt"
exit $status
