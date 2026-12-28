#!/bin/sh
# answers.sh folder: puts there what V says about each name of its code, which the run of
# answers.yml whose number is in answers/run left.
set -eu
gh run download "$(cat "$(dirname "$0")/answers/run")" -R "$GITHUB_REPOSITORY" -D "$1" -p 'answers-*'
