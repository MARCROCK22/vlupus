"""chart.py folder table.md...: draws in the folder what table.py printed, for the README."""
import re, sys
ROWS = {'first': 'First answer', 'hover': 'Hover', 'definition': 'Go to definition', 'completion': 'Completion',
        'references': 'References', 'documentSymbol': 'File symbols', 'workspaceSymbol': 'Project symbols',
        'semanticTokens': 'Semantic tokens', 'edit+hover': 'Edit, then hover', 'edit+completion': 'Edit, then complete',
        'error shown': 'Error appears', 'error gone': 'Error goes away', 'peak MB': 'Peak memory'}
TITLES = {'vrepo': 'The repository of V', 'vlssrc': 'The code of vls', 'veyfert': 'veyfert'}
COLORS = {'light': ('#1f2328', '#59636e', '#d1d9e0', '#257de0'), 'dark': ('#f0f6fc', '#9198a1', '#3d444d', '#338ced')}
LEFT, FULL, TOP, STEP = 165, 350, 84, 27 # where the bars start, how long is 100 %, the first row, and between rows
folder, tables = sys.argv[1], {}
for f in sys.argv[2:]:
    for line in open(f):
        if m := re.match(r'### (\w+)', line): rows = tables.setdefault(m[1], {})
        cells = [c.strip() for c in line.split('|')]
        if len(cells) > 6 and cells[1] in ROWS: rows[cells[1]] = cells[3], cells[4], round(float(cells[6]) * 100), cells[7]
for project, rows in tables.items():
    for theme, (ink, soft, grid, blue) in COLORS.items():
        text = lambda x, y, s, more='': f'<text x="{x}" y="{y}" {more}>{s}</text>'
        end, dim, bold = 'text-anchor="end" ', f'fill="{soft}" ', 'font-weight="600" '
        bottom = TOP + STEP * len(ROWS)
        out = [text(0, 18, TITLES[project], bold + 'font-size="17"'),
               text(0, 39, 'Time and memory of vlupus, as a percentage of those of vpls. Shorter is better.', dim),
               text(745, TOP - 11, 'vlupus', end + dim), text(858, TOP - 11, 'vpls', end + dim)]
        for p in 0, 25, 50, 75:
            x = LEFT + FULL * p / 100
            out += [f'<path d="M{x} {TOP}V{bottom}" stroke="{grid}"/>', text(x, TOP - 11, f'{p}%', dim + 'text-anchor="middle"')]
        for i, (k, name) in enumerate(ROWS.items()):
            now, rival, percent, note = rows[k]
            y, w, unit = TOP + STEP * i, max(FULL * percent / 100, 4), 'MB' if k == 'peak MB' else 'ms'
            out += [text(0, y + 18, name), f'<path d="M{LEFT} {y + 7}h{w - 4:.1f}a4 4 0 0 1 4 4v5a4 4 0 0 1-4 4H{LEFT}z" fill="{blue}"/>',
                    text(630, y + 18, f'{percent}%', end + bold), text(745, y + 18, f'{now} {unit}', end), text(858, y + 18, f'{rival} {unit}', end + dim)]
            if note: out.append(text(632, y + 18, '*'))
        out += [f'<path d="M{LEFT + FULL} {TOP}V{bottom}" stroke="{soft}" stroke-width="1.5" stroke-dasharray="6 4"/>',
                text(LEFT + FULL, TOP - 11, 'vpls = 100%', bold + 'text-anchor="middle"')]
        height = bottom + 6
        if any(r[3] for r in rows.values()):
            height += 24
            out.append(text(0, height - 6, '* A tie: the difference is within the noise.', dim + 'font-size="12"'))
        with open(f'{folder}/{project}-{theme}.svg', 'w') as f:
            f.write(f'<svg xmlns="http://www.w3.org/2000/svg" width="860" height="{height}" viewBox="0 0 860 {height}" fill="{ink}" '
                    'font-family="-apple-system,BlinkMacSystemFont,\'Segoe UI\',\'Noto Sans\',Helvetica,Arial,sans-serif" font-size="14">\n' + '\n'.join(out) + '\n</svg>\n')
