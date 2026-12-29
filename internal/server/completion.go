package server

import (
	"encoding/json"
	"strconv"
	"sync"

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

// piecesOf returns those of an item. With places, a call has one for each argument.
func piecesOf(it *ide.Item, places bool) *pieces {
	if p, ok := it.Encoded.Load().(*pieces); ok {
		return p
	}
	b := lsp.AppendString([]byte(`{"label":`), it.Label)
	b = strconv.AppendInt(append(b, `,"kind":`...), int64(it.Kind), 10)
	if it.Detail != "" {
		b = lsp.AppendString(append(b, `,"detail":`...), it.Detail)
	}
	inner := func(s string) string {
		q := lsp.AppendString(nil, s)
		return string(q[1 : len(q)-1])
	}
	p := &pieces{head: string(append(b, `,"sortText":"`...)), label: inner(it.Label), snippet: inner(it.Snippet)}
	if places {
		p.snippet = inner(it.Call())
	}
	p.insert = p.label
	if it.Insert != "" {
		p.insert = inner(it.Insert)
	}
	it.Encoded.Store(p)
	return p
}

// rooms has the memory of answers that were sent.
var rooms = sync.Pool{New: func() any { return new([]byte) }}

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
	c.s.recent[id%uint64(len(c.s.recent))] = list
	c.s.mu.Unlock()
	f := c.snap.File(path)
	edit := `"textEdit":{"range":` + string(lsp.AppendRange(nil, rangeOf(f, list.Replace))) + `,"newText":"`
	plain, snippet := `",`+edit, `","insertTextFormat":2,`+edit
	data := `,"data":{"list":` + strconv.FormatUint(id, 10) + `,"item":`

	room := rooms.Get().(*[]byte)
	b := strconv.AppendBool(append((*room)[:0], `{"isIncomplete":`...), list.Partial)
	b = append(b, `,"items":[`...)
	for i, it := range list.Items {
		if i > 0 {
			b = append(b, ',')
		}
		p := piecesOf(it.Item, c.s.opts.Placeholders)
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
			b = lsp.AppendRange(append(b, `{"range":`...), rangeOf(f, e.Span))
			b = lsp.AppendString(append(b, `,"newText":`...), e.New)
			b = append(b, '}')
		}
		if len(it.Edits) > 0 {
			b = append(b, ']')
		}
		b = append(append(append(b, data...), n...), `}}`...)
	}
	b = append(b, `]}`...)
	c.sent = func() {
		*room = b
		rooms.Put(room)
	}
	return json.RawMessage(b), nil
}

func resolve(c *call, p *lsp.CompletionItem) (any, error) {
	if p.Data == nil {
		return p, nil
	}
	var list *ide.Completion
	c.s.mu.Lock()
	if id, n := p.Data.List, uint64(len(c.s.recent)); id <= c.s.lists && id+n > c.s.lists {
		list = c.s.recent[id%n]
	}
	c.s.mu.Unlock()
	if list != nil && p.Data.Item >= 0 && p.Data.Item < len(list.Items) {
		if doc := list.Items[p.Data.Item].Doc(); doc != "" {
			p.Documentation = &lsp.MarkupContent{Kind: "markdown", Value: doc}
		}
	}
	return p, nil
}
