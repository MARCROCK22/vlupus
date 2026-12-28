#!/bin/sh
# symbols-uses.sh shard folder
set -eu
export ANSWERS="$RUNNER_TEMP/answers"
sh cmd/vjudge/answers.sh "$ANSWERS"
exec sh "$(dirname "$0")/symbols.sh" "$1" "$2" symbols-uses
