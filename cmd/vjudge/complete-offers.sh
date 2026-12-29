#!/bin/sh
# complete-offers.sh shard folder
set -eu
export ANSWERS="$RUNNER_TEMP/answers"
sh cmd/vjudge/answers.sh "$ANSWERS" # with the flags that V needs for each file
go run ./cmd/vjudge -shard "$1" -out "$2" complete-offers "$VROOT"
