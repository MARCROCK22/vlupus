#!/bin/sh
# base.sh folder: builds there the server of the commit $BASE.
set -eu
git worktree add -q --detach "$1/base" "$BASE"
mkdir -p "$1/srv/base"
cd "$1/base" && CGO_ENABLED=0 go build -o "$1/srv/base/" .
