"""cmp.py server...: how many types of data/types.v each server gets right. V printed data/types.txt."""
import json, os, re, sys
exp = dict(l.rstrip('\n').split(' ', 1) for l in open(os.path.join(os.path.dirname(__file__), '../data/types.txt'), encoding='utf-8'))
# The same types, as they can also be written.
also = {'http.Header': 'net.http.Header', 'fn (int) string': 'fn (a int) string'}
def text(raw):
    if raw.startswith('error') or raw in ('null', ''): return ''
    c = (json.loads(raw) or {}).get('contents', '')
    if isinstance(c, dict): return c['value']
    if isinstance(c, list): return '\n'.join(x if isinstance(x, str) else x['value'] for x in c)
    return c
def norm(s): return re.sub(r'\bmain\.', '', s)
def has(h, w): return re.search(r'(?<![\w.\]&?!\[])' + re.escape(w) + r'(?![\w.\[\]])', h)
for s in sys.argv[1:]:
    d = json.load(open(f'results/types-{s}.json'))
    ok, bad = 0, []
    for v, t in exp.items():
        h, w = norm(text(d[v])), norm(t)
        if has(h, w) or w in also and has(h, also[w]): ok += 1
        else: bad.append((v, w, re.sub(r'```v?|\n+', ' ', h).strip()[:80]))
    print(f'{s}: {ok} of {len(exp)}')
    for b in bad: print('    ', *b, sep=' | ')
