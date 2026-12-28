#!/bin/sh
# types.sh shard folder
set -eu
export ANSWERS="$RUNNER_TEMP/answers"
sh cmd/vjudge/answers.sh "$ANSWERS"
go build -o "$RUNNER_TEMP/vjudge" ./cmd/vjudge
export VDOCS="$RUNNER_TEMP/vdocs"
"$VROOT/v" -path "$VROOT/cmd/tools/vdoc|@vlib|@vmodules" -o "$VDOCS" cmd/vjudge/docs.v
status=0
case $1 in 1/*) "$VROOT/v" -stats test cmd/vjudge/typeof || status=$? ;; esac
# It tells where it is if it hangs.
timeout -s QUIT 600 "$RUNNER_TEMP/vjudge" -shard "$1" -out "$2" types "$VROOT" >"$2/types.txt" || status=$?
cat "$2/types.txt"
exit $status
