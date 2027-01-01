#!/bin/sh
# answers.sh folder: puts there what V says about each name of its code, which the run
# $ANSWERS_RUN of answers.yml left.
set -eu
gh run download "$ANSWERS_RUN" -R "$GITHUB_REPOSITORY" -D "$1" -p 'answers-*'
