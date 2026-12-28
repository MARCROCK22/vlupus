#!/bin/sh
# symbols-refs.sh shard folder
exec sh "$(dirname "$0")/symbols.sh" "$1" "$2" symbols-refs
