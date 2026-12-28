#!/bin/sh
# compare.sh rounds project... measures the servers in $SERVERS in turns, one at a time.
# $B has srv/<server>/<binary>, the questions in run/<project>.json, and home/.
# $MODES says what to measure: ask, diag or valid. table.py reads the results.
set -eu
rounds=$1; shift
cd "$B/run"
for r in $(seq "$rounds"); do
	list=$SERVERS
	[ $((r % 2)) = 1 ] || list=$(printf '%s\n' $SERVERS | tac)
	for p in "$@"; do
		for s in $list; do
			for f in "$B/srv/$s"/*; do
				[ -f "$f" ] && [ -x "$f" ] && binary=$f
			done
			for m in $MODES; do
				[ "$m" != valid ] || [ "$r" -le 1 ] || continue # it does not change
				mkdir -p "$B/home/$p-$s"
				./bench -mode "$m" -server "$s" -cmd "$binary" -home "$B/home/$p-$s" -targets "$p.json" -run "$r" -limit 200s >>log.txt
			done
		done
	done
done
