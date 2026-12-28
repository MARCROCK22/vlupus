package server

import (
	"encoding/json"
	"slices"
	"strconv"
	"weak"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// The tokens of a file are asked for after every edit, and there can be many. In the
// protocol each says how far it is from the one before, so what is written for those of
// a declaration does not change when it moves, and is kept with it.

// tokenRun is what the tokens of a declaration are in the answer.
type tokenRun struct {
	at          int32 // where the first is
	first, last lsp.Position
	data        string // without the place of the first
}

func newTokenRun(lines *text.Lines, list []ide.Token) *tokenRun {
	run := &tokenRun{}
	cursor := lines.Cursor()
	b := make([]byte, 0, 14*len(list))
	number := func(n uint32) { b = strconv.AppendUint(append(b, ','), uint64(n), 10) }
	for _, t := range list {
		r := rangeAt(&cursor, t.Span)
		if r.End.Line != r.Start.Line {
			continue
		}
		switch {
		case len(b) == 0:
			run.at, run.first = t.Span.P, r.Start
		case r.Start.Line != run.last.Line:
			number(r.Start.Line - run.last.Line)
			number(r.Start.Character)
		default:
			number(0)
			number(r.Start.Character - run.last.Character)
		}
		number(r.End.Character - r.Start.Character)
		number(uint32(t.Type))
		number(uint32(t.Mods))
		run.last = r.Start
	}
	run.data = string(b)
	return run
}

type tokensKey struct{}

// tokensOf is an answer, and what it was made with.
type tokensOf struct {
	info weak.Pointer[sema.Info]
	data json.RawMessage
}

func semanticTokens(c *call, p *lsp.DocumentParams) (any, error) {
	f := c.file(p.TextDocument.URI)
	if f == nil {
		return nil, nil
	}
	if c.snap.Checked(f.Path) {
		info := weak.Make(c.snap.Known(f.Path))
		if kept, ok := f.Kept(tokensKey{}).(*tokensOf); ok && kept.info == info {
			return kept.data, nil
		}
	}
	if c.slow() {
		return nil, nil
	}
	out := json.RawMessage(appendTokens(nil, c.snap, f))
	f.Keep(tokensKey{}, &tokensOf{weak.Make(c.snap.Known(f.Path)), out})
	return out, nil
}

// appendTokens adds the lsp.SemanticTokens of a file to b as JSON.
func appendTokens(b []byte, snap *cache.Snapshot, f *cache.File) []byte {
	type placed struct {
		*tokenRun
		down uint32 // how many lines it is from where it says
	}
	var runs []placed
	size := 0
	now := f.Lines()
	var last placed
	var before cache.Names
	ide.TokensOf(snap, f.Path, func(n *cache.Names, tokens func() []ide.Token) {
		run, _ := n.Kept.Load().(*tokenRun)
		if run == nil {
			run = newTokenRun(n.Text, tokens())
			n.Kept.Store(run)
		}
		if run.data == "" {
			return
		}
		at := placed{run, last.down}
		if len(runs) == 0 || before.By != n.By || before.Text != n.Text {
			line, _ := now.Position(int(run.at + n.By))
			at.down = line - run.first.Line
		}
		last, before = at, *n
		runs = append(runs, at)
		size += len(run.data) + 16
	})
	b = append(slices.Grow(b, size+16), `{"data":[`...)
	var line, col uint32
	for i, run := range runs {
		if i > 0 {
			b = append(b, ',')
		}
		first := run.first
		first.Line += run.down
		if first.Line == line {
			first.Character -= col
		}
		b = strconv.AppendUint(b, uint64(first.Line-line), 10)
		b = strconv.AppendUint(append(b, ','), uint64(first.Character), 10)
		b = append(b, run.data...)
		line, col = run.last.Line+run.down, run.last.Character
	}
	return append(b, `]}`...)
}
