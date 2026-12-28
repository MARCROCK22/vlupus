package server

import (
	"encoding/json"
	"strconv"
	"unicode/utf8"

	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
)

// Completions are sent at every letter and most of their items were sent before, so
// they are written here out of pieces that each item keeps. What comes out is what the
// encoding of lsp.CompletionList would be.

// pieces is what does not change of an item, in JSON.
type pieces struct {
	head string // up to its place in the order
	// The texts that it can insert, without quotes. snippet is "" when it has none.
	label, insert, snippet string
}

func piecesOf(it *ide.Item) *pieces {
	if p, ok := it.Encoded.Load().(*pieces); ok {
		return p
	}
	b := quote([]byte(`{"label":`), it.Label)
	b = strconv.AppendInt(append(b, `,"kind":`...), int64(it.Kind), 10)
	if it.Detail != "" {
		b = quote(append(b, `,"detail":`...), it.Detail)
	}
	inner := func(s string) string {
		q := quote(nil, s)
		return string(q[1 : len(q)-1])
	}
	p := &pieces{head: string(append(b, `,"sortText":"`...)), label: inner(it.Label), snippet: inner(it.Snippet)}
	p.insert = p.label
	if it.Insert != "" {
		p.insert = inner(it.Insert)
	}
	it.Encoded.Store(p)
	return p
}

// quote writes a string in JSON.
func quote(b []byte, s string) []byte {
	for i := range len(s) {
		if c := s[i]; c < ' ' || c == '"' || c == '\\' || c >= utf8.RuneSelf {
			text, _ := json.Marshal(s) // a string cannot fail
			return append(b, text...)
		}
	}
	b = append(b, '"')
	b = append(b, s...)
	return append(b, '"')
}

func appendRange(b []byte, r lsp.Range) []byte {
	position := func(p lsp.Position) {
		b = strconv.AppendUint(append(b, `{"line":`...), uint64(p.Line), 10)
		b = strconv.AppendUint(append(b, `,"character":`...), uint64(p.Character), 10)
		b = append(b, '}')
	}
	b = append(b, `{"start":`...)
	position(r.Start)
	b = append(b, `,"end":`...)
	position(r.End)
	return append(b, '}')
}

func complete(c *call, p *lsp.TextDocumentPositionParams) (any, error) {
	path, off, ok := c.at(p)
	if !ok {
		return nil, nil
	}
	list := ide.Complete(c.snap, path, off)
	if list == nil {
		return nil, nil
	}
	c.s.mu.Lock()
	c.s.lists++
	id := c.s.lists
	c.s.last = list
	c.s.mu.Unlock()
	f := c.snap.File(path)
	edit := `"textEdit":{"range":` + string(appendRange(nil, rangeOf(f, list.Replace))) + `,"newText":"`
	plain, snippet := `",`+edit, `","insertTextFormat":2,`+edit
	data := `,"data":{"list":` + strconv.FormatUint(id, 10) + `,"item":`

	b := make([]byte, 0, 64+256*len(list.Items))
	b = strconv.AppendBool(append(b, `{"isIncomplete":`...), list.Partial)
	b = append(b, `,"items":[`...)
	for i, it := range list.Items {
		if i > 0 {
			b = append(b, ',')
		}
		p := piecesOf(it.Item)
		b = append(b, p.head...)
		n := strconv.Itoa(i)
		b = append(append(b, "0000"[min(4, len(n)):]...), n...) // editors sort by this text
		switch {
		case list.Bare && p.snippet != "":
			b = append(append(b, plain...), p.label...)
		case c.s.snippet && p.snippet != "":
			b = append(append(b, snippet...), p.snippet...)
		default:
			b = append(append(b, plain...), p.insert...)
		}
		b = append(b, `"}`...)
		for j, e := range it.Edits {
			b = append(b, []string{`,"additionalTextEdits":[`, `,`}[min(j, 1)]...)
			b = appendRange(append(b, `{"range":`...), rangeOf(f, e.Span))
			b = quote(append(b, `,"newText":`...), e.New)
			b = append(b, '}')
		}
		if len(it.Edits) > 0 {
			b = append(b, ']')
		}
		b = append(append(append(b, data...), n...), `}}`...)
	}
	return json.RawMessage(append(b, `]}`...)), nil
}

func resolve(c *call, p *lsp.CompletionItem) (any, error) {
	c.s.mu.Lock()
	id, list := c.s.lists, c.s.last
	c.s.mu.Unlock()
	if p.Data != nil && list != nil && p.Data.List == id && p.Data.Item >= 0 && p.Data.Item < len(list.Items) {
		if doc := list.Items[p.Data.Item].Doc(); doc != "" {
			p.Documentation = &lsp.MarkupContent{Kind: "markdown", Value: doc}
		}
	}
	return p, nil
}
