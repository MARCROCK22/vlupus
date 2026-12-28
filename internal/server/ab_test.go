package server

import (
	"bytes"
	"os"
	"path/filepath"
	"strconv"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/text"
)

func appendAnyhow(b []byte, lines *text.Cursor, list []ide.Symbol) []byte {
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
		b = append(b, `,"range":`...)
		b = lsp.AppendRange(b, rangeAt(lines, s.Span.Union(s.NameSpan)))
		b = append(b, `,"selectionRange":`...)
		b = lsp.AppendRange(b, rangeAt(lines, s.NameSpan))
		if len(s.Children) > 0 {
			b = append(b, `,"children":`...)
			b = appendAnyhow(b, lines, s.Children)
		}
		b = append(b, '}')
	}
	return append(b, ']')
}

func BenchmarkAB(b *testing.B) {
	raw, err := os.ReadFile(filepath.Join(os.Getenv("PROJECT"), os.Getenv("FILE")))
	if err != nil {
		b.Skip("PROJECT and FILE are not set")
	}
	f := cache.NewFile("a.v", string(raw))
	list := ide.Symbols(f)
	l := f.Lines()
	for _, v := range []struct {
		name string
		f    func([]byte, *text.Cursor, []ide.Symbol) []byte
		size func([]ide.Symbol) int
	}{
		{"anyhow", appendAnyhow, sizeOf},
		{"downwards", appendSymbols, sizeOf},
		{"downwards-growing", appendSymbols, func([]ide.Symbol) int { return 0 }},
	} {
		c, d := l.Cursor(), l.Cursor()
		if !bytes.Equal(v.f(nil, &c, list), appendAnyhow(nil, &d, list)) {
			b.Fatal(v.name, "is wrong")
		}
		b.Run(v.name, func(b *testing.B) {
			for b.Loop() {
				c := l.Cursor()
				v.f(make([]byte, 0, v.size(list)), &c, list)
			}
		})
	}
	b.Run("list", func(b *testing.B) {
		for b.Loop() {
			ide.Symbols(f)
		}
	})
}
