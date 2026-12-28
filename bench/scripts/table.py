"""table.py before now rival: compares what compare.sh measured, project by project."""
import glob, json, re, statistics as st, sys
before, now, rival = sys.argv[1:4]
OPS = ['definition', 'hover', 'completion', 'references', 'documentSymbol', 'workspaceSymbol', 'semanticTokens', 'edit+hover', 'edit+completion']
def rounds(mode, p, s): return [json.load(open(f)) for f in sorted(glob.glob(f'results/{mode}-{p}-{s}-*.json'))]
def med(v): v = [x for x in v if x is not None]; return st.median(v) if v else None
def collect(p, s):
    o, R = {}, rounds('ask', p, s)
    warm = R[1:] or R
    if R:
        o['first'] = [x['First'] for x in warm]
        o['ready'] = [x['Ready'] for x in warm]
        o['cpu until ready'] = [x['CPUReady'] * 1000 for x in warm]
        o['peak MB'] = [x['Peak'] for x in warm]
        for k in OPS:
            o[k] = [med(x['Stats'][k]['Ms'] or []) for x in R if k in x['Stats']]
            if k in ('completion', 'references'):
                o[k + ' p95'] = [sorted(x['Stats'][k]['Ms'])[int(.95 * (len(x['Stats'][k]['Ms']) - 1))] for x in R if x['Stats'].get(k, {}).get('Ms')]
        o['size'] = {k: med(sum((x['Stats'][k]['Bytes'] for x in R if k in x['Stats']), [])) for k in OPS}
        o['wrong'] = sorted({f'{k}: {f}'[:100] for x in R for k, v in x['Stats'].items() for f in v.get('Failed') or []})
    D = rounds('diag', p, s)
    if D:
        o['error shown'] = [med([v for v in x['Diag'].values() if v >= 0]) for x in D]
        o['error gone'] = [med([v for v in x['Clear'].values() if v >= 0]) for x in D]
        o['errors seen'] = [sum(v >= 0 for v in x['Diag'].values()) for x in D]
    V = rounds('valid', p, s)
    if V: o['false errors'] = [len(x['False'] or []) for x in V]
    o['died'] = [x['Died'] for x in R + D + V if x['Died']]
    return o
show = lambda v: '-' if v is None else f'{v:.2f}' if v < 10 else f'{v:.0f}'
for p in sorted({re.match(r'results/\w+-(\w+)-', f)[1] for f in glob.glob('results/*-*-*-*.json')}):
    A, N, V = (collect(p, s) for s in (before, now, rival))
    print(f'\n### {p}\n\n| | before | now | rival | now/before | now/rival | |\n|---|---:|---:|---:|---:|---:|---|')
    for k in dict.fromkeys([*N, *V]):
        if k in ('wrong', 'died', 'size'): continue
        a, n, v = (med(o.get(k, [])) for o in (A, N, V))
        r = lambda x: f'{n / x:.2f}' if n is not None and x else '-'
        span = N.get(k) or []
        mark = '' if k in ('errors seen', 'false errors') or n is None or not v or n <= v else '**behind**' if min(span) > min(V[k]) * 1.05 else 'noise'
        print(f'| {k} | {show(a)} | {show(n)} | {show(v)} | {r(a)} | {r(v)} | {mark} |')
    if 'size' in N:
        print('\nBytes of an answer: ' + ', '.join(f"{k} {N['size'][k]:.0f} (rival {V.get('size', {}).get(k) or 0:.0f})" for k in OPS if N['size'][k]))
    for name, o in (('before', A), ('now', N), ('rival', V)):
        for k in ('wrong', 'died'):
            for f in o.get(k, []): print(f'\n{name} {k}: {f}')
