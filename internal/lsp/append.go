package lsp

import (
	"encoding/json"
	"slices"
	"strconv"
	"unicode/utf8"
)

// appendValue adds v to b as JSON. The answers that editors ask for all the time are
// written without encoding/json, which takes longer than finding them out.
func appendValue(b []byte, v any) ([]byte, error) {
	switch v := v.(type) {
	case nil:
		return append(b, "null"...), nil
	case json.RawMessage:
		if len(v) == 0 {
			return append(b, "null"...), nil
		}
		return append(slices.Grow(b, len(v)+1), v...), nil // with room for what closes the message
	case *Hover:
		if v != nil {
			b = append(b, `{"contents":{"kind":`...)
			b = AppendString(b, v.Contents.Kind)
			b = append(b, `,"value":`...)
			b = AppendString(b, v.Contents.Value)
			b = append(b, `},"range":`...)
			return append(AppendRange(b, v.Range), '}'), nil
		}
	case []Location:
		return appendList(b, v, func(b []byte, l *Location) []byte {
			b = append(b, `{"uri":`...)
			b = AppendString(b, l.URI)
			b = append(b, `,"range":`...)
			return append(AppendRange(b, l.Range), '}')
		}), nil
	case []DocumentHighlight:
		return appendList(b, v, func(b []byte, h *DocumentHighlight) []byte {
			b = append(b, `{"range":`...)
			b = AppendRange(b, h.Range)
			b = append(b, `,"kind":`...)
			return append(strconv.AppendInt(b, int64(h.Kind), 10), '}')
		}), nil
	case []FoldingRange:
		return appendList(b, v, func(b []byte, f *FoldingRange) []byte {
			b = append(b, `{"startLine":`...)
			b = strconv.AppendUint(b, uint64(f.StartLine), 10)
			b = append(b, `,"endLine":`...)
			b = strconv.AppendUint(b, uint64(f.EndLine), 10)
			if f.Kind != "" {
				b = append(b, `,"kind":`...)
				b = AppendString(b, f.Kind)
			}
			return append(b, '}')
		}), nil
	case PublishDiagnosticsParams:
		b = append(b, `{"uri":`...)
		b = AppendString(b, v.URI)
		if v.Version != nil {
			b = append(b, `,"version":`...)
			b = strconv.AppendInt(b, int64(*v.Version), 10)
		}
		b = append(b, `,"diagnostics":`...)
		return append(appendList(b, v.Diagnostics, appendDiagnostic), '}'), nil
	}
	raw, err := json.Marshal(v)
	return append(b, raw...), err
}

func appendDiagnostic(b []byte, d *Diagnostic) []byte {
	b = append(b, `{"range":`...)
	b = AppendRange(b, d.Range)
	b = append(b, `,"severity":`...)
	b = strconv.AppendInt(b, int64(d.Severity), 10)
	if d.Code != "" {
		b = append(b, `,"code":`...)
		b = AppendString(b, d.Code)
	}
	b = append(b, `,"source":`...)
	b = AppendString(b, d.Source)
	b = append(b, `,"message":`...)
	b = AppendString(b, d.Message)
	if len(d.Tags) > 0 {
		b = append(b, `,"tags":`...)
		b = appendList(b, d.Tags, func(b []byte, tag *int) []byte { return strconv.AppendInt(b, int64(*tag), 10) })
	}
	return append(b, '}')
}

func appendList[T any](b []byte, list []T, add func([]byte, *T) []byte) []byte {
	if list == nil {
		return append(b, "null"...)
	}
	b = append(b, '[')
	for i := range list {
		if i > 0 {
			b = append(b, ',')
		}
		b = add(b, &list[i])
	}
	return append(b, ']')
}

// AppendRange adds r to b as JSON.
func AppendRange(b []byte, r Range) []byte {
	b = append(b, `{"start":{"line":`...)
	b = strconv.AppendUint(b, uint64(r.Start.Line), 10)
	b = append(b, `,"character":`...)
	b = strconv.AppendUint(b, uint64(r.Start.Character), 10)
	b = append(b, `},"end":{"line":`...)
	b = strconv.AppendUint(b, uint64(r.End.Line), 10)
	b = append(b, `,"character":`...)
	b = strconv.AppendUint(b, uint64(r.End.Character), 10)
	return append(b, "}}"...)
}

// AppendString adds s to b as a JSON string. Bytes that are not UTF-8 become U+FFFD, as
// in encoding/json.
func AppendString(b []byte, s string) []byte {
	b = append(b, '"')
	from := 0 // what comes before is written
	for i := 0; i < len(s); {
		c := s[i]
		if c >= ' ' && c < utf8.RuneSelf && c != '"' && c != '\\' {
			i++
			continue
		}
		size := 1
		if c >= utf8.RuneSelf {
			var r rune
			if r, size = utf8.DecodeRuneInString(s[i:]); r != utf8.RuneError || size > 1 {
				i += size
				continue
			}
		}
		b = append(b, s[from:i]...)
		switch {
		case c == '"' || c == '\\':
			b = append(b, '\\', c)
		case c == '\n':
			b = append(b, `\n`...)
		case c == '\t':
			b = append(b, `\t`...)
		case c == '\r':
			b = append(b, `\r`...)
		case c < ' ':
			const hex = "0123456789abcdef"
			b = append(b, `\u00`...)
			b = append(b, hex[c>>4], hex[c&15])
		default:
			b = append(b, "\uFFFD"...)
		}
		i += size
		from = i
	}
	return append(append(b, s[from:]...), '"')
}
