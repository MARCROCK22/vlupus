package server

import (
	"encoding/json"
	"strconv"

	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// outlineKey is where a file keeps the answer to textDocument/documentSymbol, which
// editors ask for again and again.
type outlineKey struct{}

func documentSymbols(c *call, p *lsp.DocumentParams) (any, error) {
	f := c.file(p.TextDocument.URI)
	if f == nil {
		return nil, nil
	}
	if kept := f.Kept(outlineKey{}); kept != nil {
		return kept, nil
	}
	if c.slow() {
		return nil, nil
	}
	if !c.s.nested { // these have the URI, which can be written in several ways
		return flatSymbols(p.TextDocument.URI, f.Lines(), ide.Symbols(f)), nil
	}
	lines := f.Lines().Cursor()
	list := ide.Symbols(f)
	out := json.RawMessage(appendSymbols(make([]byte, 0, sizeOf(list)), &lines, list))
	f.Keep(outlineKey{}, out)
	return out, nil
}

// sizeOf estimates how much appendSymbols adds, to have it in one piece from the start.
func sizeOf(list []ide.Symbol) int {
	n := 2
	for i := range list {
		s := &list[i]
		n += len(s.Name) + len(s.Detail) + 210 // which is all but the names, with long numbers
		if len(s.Children) > 0 {
			n += sizeOf(s.Children)
		}
	}
	return n
}

// appendSymbols adds a list of lsp.DocumentSymbol to b as JSON.
func appendSymbols(b []byte, lines *text.Cursor, list []ide.Symbol) []byte {
	b = append(b, '[')
	for i := range list {
		s := &list[i]
		if i > 0 {
			b = append(b, ',')
		}
		b = append(b, `{"name":`...)
		b = lsp.AppendString(b, s.Name)
		if s.Detail != "" {
			b = append(b, `,"detail":`...)
			b = lsp.AppendString(b, s.Detail)
		}
		b = append(b, `,"kind":`...)
		b = strconv.AppendInt(b, int64(s.Kind), 10)
		// From top to bottom, which is how the cursor has less to search.
		var whole lsp.Range
		span := s.Span.Union(s.NameSpan)
		whole.Start.Line, whole.Start.Character = lines.Position(span.Pos())
		name := rangeAt(lines, s.NameSpan)
		whole.End.Line, whole.End.Character = lines.Position(span.End())
		b = append(b, `,"range":`...)
		b = lsp.AppendRange(b, whole)
		b = append(b, `,"selectionRange":`...)
		b = lsp.AppendRange(b, name)
		if len(s.Children) > 0 {
			b = append(b, `,"children":`...)
			b = appendSymbols(b, lines, s.Children)
		}
		b = append(b, '}')
	}
	return append(b, ']')
}

// flatSymbols is for editors that cannot show a tree.
func flatSymbols(uri string, l *text.Lines, list []ide.Symbol) []lsp.SymbolInformation {
	lines := l.Cursor()
	out := []lsp.SymbolInformation{}
	var add func([]ide.Symbol, string)
	add = func(list []ide.Symbol, in string) {
		for _, s := range list {
			at := lsp.Location{URI: uri, Range: rangeAt(&lines, s.Span.Union(s.NameSpan))}
			out = append(out, lsp.SymbolInformation{Name: s.Name, Kind: int(s.Kind), Location: at, ContainerName: in})
			add(s.Children, s.Name)
		}
	}
	add(list, "")
	return out
}

// rangeAt is rangeOf for spans that are near each other.
func rangeAt(lines *text.Cursor, sp syntax.Span) lsp.Range {
	var r lsp.Range
	r.Start.Line, r.Start.Character = lines.Position(sp.Pos())
	r.End.Line, r.End.Character = lines.Position(sp.End())
	return r
}
