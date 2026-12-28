#!/bin/sh
# setup.sh folder project: puts there V, the servers, a project and the questions about it.
# Run it from the root of the repository, with the version to compare with in $BEFORE.
set -eu
B=$1 project=$2 repo=$PWD
mkdir -p "$B/srv/before" "$B/srv/now" "$B/srv/rival" "$B/work" "$B/home" "$B/run/results"
get() { # url sha256 file
	curl -fsSL --retry 3 -o "$3" "$1"
	echo "$2  $3" | sha256sum -c --quiet
}
get https://github.com/vlang/v/releases/download/0.5.3/v_linux.zip e4af4b5a14bba7c070e1a0fdf504b28e96ed9a040a7c6ffdbe7d4c9fed7501e7 "$B/v.zip"
unzip -q "$B/v.zip" -d "$B"
get https://github.com/plos-clan/vpls/releases/download/v0.2.0/vpls-linux-x86_64.tar.gz a997be45c2c987122ec9d2e229452128612ac977b5af627ae33faee19f2281e9 "$B/vpls.tar.gz"
tar -xzf "$B/vpls.tar.gz" -C "$B/srv/rival"
export CGO_ENABLED=0
go build -trimpath -ldflags="-s -w" -o "$B/srv/now/" .
git worktree add -q --detach "$B/before" "$BEFORE"
(cd "$B/before" && go build -trimpath -ldflags="-s -w" -o "$B/srv/before/" .)
(cd bench && go build -o "$B/run/bench" .)
clone() { # repository commit folder
	git init -q "$B/work/$3"
	git -C "$B/work/$3" fetch -q --depth 1 "https://github.com/$1" "$2"
	git -C "$B/work/$3" checkout -q FETCH_HEAD
}
ask() { # project folder file extra...
	p=$1 root=$B/work/$2 file=$3; shift 3
	"$B/run/bench" -mode targets -root "$root" -file "$file" "$@" -targets "$B/run/$p.json"
	printf 'PROJECT=%s\nFILE=%s\nQUESTIONS=%s\n' "$root" "$file" "$B/run/$p.json" >"$B/project.env"
}
case $project in
veyfert) # its folder must have this name, or V does not resolve veyfert.discord
	clone MARCROCK22/veyfert c433129cb75efecbc61d2ccb49b715ab8e9cf39b veyfert
	ask veyfert veyfert commands.v -vlib "$B/v/vlib" ;;
vlssrc)
	clone vlang/vls eed2269687cfcdb1a975d3cb8b1698473d397aea vls
	ask vlssrc vls main.v -vlib "$B/v/vlib" ;;
vrepo)
	clone vlang/v 5257a1d4f2f67927e59ba11f3a1089cec8ab0770 v
	ask vrepo v vlib/v/parser/parser.v -valid vlib/ ;;
types)
	mkdir -p "$B/work/types"
	cp bench/data/types.v "$B/work/types/main.v" ;;
esac
