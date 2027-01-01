#!/usr/bin/env python3
"""ask.py SHARD/SHARDS TABLE... OUT: what V and vlupus say of small programs, and what they do when they run.

Each line of a table is a program, with `⏎` for the ends of its lines. One that does not begin with `@@` is only the
body of `main`. VROOT is where V is, and VCHECK the command vcheck of this repository."""
import json, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

V = os.path.join(os.environ["VROOT"], "v")


def load(path):
    for n, line in enumerate(open(path, encoding="utf8").read().split("\n")):
        if line.strip():
            src = line.replace("⏎", "\n").replace("⇥", "\t")
            yield n + 1, line, src[2:].lstrip(" ") + "\n" if src.startswith("@@") else "fn main() {\n" + src + "\n}\n"


def call(args, cwd, seconds):
    try:
        r = subprocess.run(args, cwd=cwd, capture_output=True, text=True, errors="replace", timeout=seconds, stdin=subprocess.DEVNULL)
        return r.returncode, (r.stdout + r.stderr).replace(cwd + "/", "")
    except subprocess.TimeoutExpired:
        return 124, "it does not end"


def ask(at):
    code, out = call([V, "-check", "-nocolor", "a.v"], at, 30)
    said = [f"{m[1]} {m[2]}" for m in re.finditer(r"a\.v:(\d+:\d+): error: (.*)", out)]
    if code:
        return said or [out.strip()[:300]], None
    code, out = call([V, "-nocolor", "run", "a.v"], at, 60)
    lines = [l for l in out.split("\n") if l.strip()]
    told = next((l for l in lines if re.search("error|panic", l)), "")
    return [], [code, told[:200], "⏎".join(lines)[-200:]]


def main():
    shard, shards = map(int, sys.argv[1].split("/"))
    root = tempfile.mkdtemp()
    programs = []
    for table in sys.argv[2:-1]:
        name = os.path.splitext(os.path.basename(table))[0]
        for n, line, src in load(table):
            programs.append((name, n, line, src))
    programs = programs[shard - 1 :: shards]
    places = []
    for i, p in enumerate(programs):
        at = f"{root}/{i:06d}"
        os.mkdir(at)
        open(at + "/a.v", "w", encoding="utf8").write(p[3])
        places.append(at)
    r = subprocess.run([os.environ["VCHECK"], "-list", root], capture_output=True, text=True, errors="replace")
    if r.returncode:
        print(r.stderr[-4000:])
    ours = {}
    for m in re.finditer(r"(\d{6})/a\.v[\t:](\d+):(\d+)[\t:]+\s*(\S+)[\t ]+(.*)", r.stdout + r.stderr):
        ours.setdefault(int(m[1]), []).append([int(m[2]), int(m[3]), m[4], m[5]])
    with ThreadPoolExecutor(os.cpu_count()) as pool, open(sys.argv[-1], "w", encoding="utf8") as out:
        for i, (said, ran) in enumerate(pool.map(ask, places)):
            name, n, line, _ = programs[i]
            we = [f"{l}:{c} {msg}" for l, c, code, msg in sorted(ours.get(i, [])) if code != "unused"]
            out.write(json.dumps({"table": name, "n": n, "code": line, "v": said, "ran": ran, "we": we}, ensure_ascii=False) + "\n")
    print(len(programs), "programs")


main()
