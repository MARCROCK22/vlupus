#!/bin/sh
# symbols-colors.sh shard folder [track]
set -eu
export ANSWERS="$RUNNER_TEMP/answers"
sh cmd/vjudge/answers.sh "$ANSWERS"
exec sh "$(dirname "$0")/symbols.sh" "$1" "$2" "${3-symbols-colors}"
