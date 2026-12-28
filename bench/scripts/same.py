"""same.py before now root file: asks two servers the same about a file of a project, as it
is and after some edits, and prints the answers that are not the same."""
import json, pathlib, random, re, subprocess, sys, time
before, now, root, name = sys.argv[1:5]
path = pathlib.Path(root, name)
uri = lambda p: pathlib.Path(p).absolute().as_uri()

class Server:
    def __init__(self, exe):
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, cwd=root)
        self.id = 0
    def send(self, **m):
        b = json.dumps({'jsonrpc': '2.0', **m}, ensure_ascii=self.id % 2 == 0).encode()
        self.p.stdin.write(b'Content-Length: %d\r\n\r\n' % len(b) + b)
        self.p.stdin.flush()
    def ask(self, method, params):
        self.id += 1
        self.send(id=self.id, method=method, params=params)
        while True:
            size = 0
            while (line := self.p.stdout.readline().strip()) or not size:
                if line.lower().startswith(b'content-length:'):
                    size = int(line.split(b':')[1])
            m = json.loads(self.p.stdout.read(size))
            if 'method' not in m and m['id'] == self.id:
                return m.get('result'), m.get('error')

servers = [Server(before), Server(now)]
def notify(method, params):
    for s in servers: s.send(method=method, params=params)
count, empty, different = {}, {}, {}
def ask(method, params):
    a, b = (s.ask(method, params) for s in servers)
    count[method] = count.get(method, 0) + 1
    if not a[0]:
        empty[method] = empty.get(method, 0) + 1
    if a != b:
        different.setdefault(method, []).append((params, a, b))

caps = {'textDocument': {'completion': {'completionItem': {'snippetSupport': True}}, 'documentSymbol': {'hierarchicalDocumentSymbolSupport': '-flat' not in sys.argv},
                         'codeAction': {'codeActionLiteralSupport': {}}}, 'workspace': {'workspaceEdit': {'documentChanges': True}}}
for s in servers: s.ask('initialize', {'rootUri': uri(root), 'capabilities': caps})
notify('initialized', {})
text = path.read_text()
doc = {'uri': uri(path)}
notify('textDocument/didOpen', {'textDocument': {**doc, 'languageId': 'v', 'version': 1, 'text': text}})
pick = random.Random(7)
u16 = lambda s: len(s.encode('utf-16-le')) // 2
def place(at):
    line = text.count('\n', 0, at)
    return {'line': line, 'character': u16(text[text.rfind('\n', 0, at) + 1:at])}
def everything(places, few):
    words = [m.start() + pick.randrange(len(m[0]) + 1) for m in re.finditer(r'\w+', text)]
    words = pick.sample(words, min(places, len(words)))
    for i, at in enumerate(words):
        p = {'textDocument': doc, 'position': place(at)}
        for m in ('hover', 'definition', 'typeDefinition', 'documentHighlight', 'signatureHelp', 'prepareRename'):
            ask('textDocument/' + m, p)
        if i < few:
            ask('textDocument/completion', p)
            ask('textDocument/references', {**p, 'context': {'includeDeclaration': i % 2 == 0}})
            ask('textDocument/implementation', p)
    for m in ('documentSymbol', 'foldingRange', 'semanticTokens/full', 'documentSymbol'):
        ask('textDocument/' + m, {'textDocument': doc})
    ask('workspace/symbol', {'query': 'pars'})
everything(1200, 25)
starts = [m.start() + 1 for m in re.finditer('\n(?=fn |struct |const |import )', text)]
for version, (at, new) in enumerate([(a, n) for n in ("const zz_a = 'é𝕍 \\\\\"'\n", '// ñ\t€\n', "struct Zz { é int }\n", 'fn (', '@') for a in (pick.choice(starts), 0)], 2):
    p = place(at)
    text = text[:at] + new + text[at:]
    notify('textDocument/didChange', {'textDocument': {**doc, 'version': version}, 'contentChanges': [{'range': {'start': p, 'end': p}, 'text': new}]})
    everything(60, 3)
for s in servers: s.p.kill()
print('asked', count, '\nwith nothing to say', empty)
for method, list in different.items():
    print(f'{method}: {len(list)} of {count[method]} are different')
    for params, a, b in list[:5]:
        a, b = json.dumps(a), json.dumps(b)
        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), 0)
        print('  ', params.get('position'), '\n     before', a[max(0, i - 80):i + 200], '\n     now   ', b[max(0, i - 80):i + 200])
sys.exit(bool(different))
