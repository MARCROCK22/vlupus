package lsp

import (
	"bytes"
	"encoding/json"
	"slices"
	"strings"
	"unicode/utf8"
)

// scanner reads the JSON that editors usually write. Anything else, valid or not,
// makes it odd, and then encoding/json has the last word. So it never has to report an
// error, but what it does accept must mean the same to both.
type scanner struct {
	b     []byte
	i     int
	depth int
	odd   bool
}

// maxDepth is far less than what encoding/json allows.
const maxDepth = 64

func (s *scanner) space() {
	for s.i < len(s.b) && (s.b[s.i] == ' ' || s.b[s.i] == '\t' || s.b[s.i] == '\n' || s.b[s.i] == '\r') {
		s.i++
	}
}

// next skips spaces and then c, and reports whether it was there.
func (s *scanner) next(c byte) bool {
	s.space()
	if s.i < len(s.b) && s.b[s.i] == c {
		s.i++
		return true
	}
	return false
}

// done reports whether everything was read and understood.
func (s *scanner) done() bool {
	s.space()
	return !s.odd && s.i == len(s.b)
}

// object reads an object. It calls read with the index of each name that is in names,
// for it to read the value, and skips the others.
func (s *scanner) object(names []string, read func(int)) {
	if !s.next('{') {
		s.odd = true
		return
	}
	if s.next('}') {
		return
	}
	for !s.odd {
		name := s.plain()
		if s.odd || !s.next(':') {
			s.odd = true
			return
		}
		if i := slices.IndexFunc(names, func(n string) bool { return n == string(name) }); i >= 0 {
			read(i)
		} else if slices.ContainsFunc(names, func(n string) bool { return strings.EqualFold(n, string(name)) }) {
			s.odd = true // encoding/json takes it for that name
		} else {
			s.value()
		}
		if s.next('}') {
			return
		}
		if !s.next(',') {
			s.odd = true
		}
	}
}

// plain reads a string without escapes nor anything that is not ASCII, and returns
// what is between the quotes.
func (s *scanner) plain() []byte {
	b := s.quoted()
	for _, c := range b {
		if c == '\\' || c >= utf8.RuneSelf {
			s.odd = true
		}
	}
	return b
}

// text reads a string without escapes.
func (s *scanner) text() string {
	b := s.quoted()
	if bytes.IndexByte(b, '\\') >= 0 || !utf8.Valid(b) {
		s.odd = true
	}
	return string(b)
}

// quoted reads any string and returns what is between the quotes.
func (s *scanner) quoted() []byte {
	if !s.next('"') {
		s.odd = true
		return nil
	}
	for start := s.i; s.i < len(s.b); s.i++ {
		switch c := s.b[s.i]; {
		case c == '"':
			s.i++
			return s.b[start : s.i-1]
		case c < ' ':
			s.odd = true
			return nil
		case c == '\\':
			s.i++
			if s.i < len(s.b) && s.b[s.i] == 'u' {
				for range 4 {
					s.i++
					if s.i >= len(s.b) || !isHex(s.b[s.i]) {
						s.odd = true
						return nil
					}
				}
			} else if s.i >= len(s.b) || strings.IndexByte(`"\/bfnrt`, s.b[s.i]) < 0 {
				s.odd = true
				return nil
			}
		}
	}
	s.odd = true
	return nil
}

func isHex(c byte) bool { return isDigit(c) || c|0x20 >= 'a' && c|0x20 <= 'f' }

func isDigit(c byte) bool { return c >= '0' && c <= '9' }

// number reads a number that is a uint32 for sure.
func (s *scanner) number() uint32 {
	s.space()
	n, start := uint32(0), s.i
	for ; s.i < len(s.b) && isDigit(s.b[s.i]); s.i++ {
		n = n*10 + uint32(s.b[s.i]-'0')
	}
	if size := s.i - start; size == 0 || size > 9 || size > 1 && s.b[start] == '0' {
		s.odd = true
	}
	return n
}

// value reads any value and returns it as it is written.
func (s *scanner) value() json.RawMessage {
	s.space()
	start := s.i
	if start >= len(s.b) {
		s.odd = true
		return nil
	}
	switch s.b[start] {
	case '"':
		s.quoted()
	case '{':
		s.list('}', func() {
			s.quoted()
			if !s.next(':') {
				s.odd = true
			}
			s.value()
		})
	case '[':
		s.list(']', func() { s.value() })
	case 't':
		s.word("true")
	case 'f':
		s.word("false")
	case 'n':
		s.word("null")
	default:
		s.anyNumber()
	}
	return s.b[start:s.i:s.i]
}

// list reads the values between two brackets.
func (s *scanner) list(end byte, item func()) {
	s.i++
	s.depth++
	if s.depth > maxDepth {
		s.odd = true
	}
	if !s.next(end) {
		for !s.odd {
			item()
			if s.next(end) {
				break
			}
			if !s.next(',') {
				s.odd = true
			}
		}
	}
	s.depth--
}

func (s *scanner) word(w string) {
	end := min(s.i+len(w), len(s.b))
	s.odd = s.odd || string(s.b[s.i:end]) != w
	s.i = end
}

func (s *scanner) anyNumber() {
	digits := func() {
		start := s.i
		for s.i < len(s.b) && isDigit(s.b[s.i]) {
			s.i++
		}
		if s.i == start {
			s.odd = true
		}
	}
	at := func(chars string) bool { return s.i < len(s.b) && strings.IndexByte(chars, s.b[s.i]) >= 0 }
	if at("-") {
		s.i++
	}
	if at("0") {
		s.i++
	} else {
		digits()
	}
	if at(".") {
		s.i++
		digits()
	}
	if at("eE") {
		s.i++
		if at("+-") {
			s.i++
		}
		digits()
	}
}

var messageFields = []string{"id", "method", "params", "result", "error"}

// message reads a whole message.
func (s *scanner) message(m *Message) {
	s.object(messageFields, func(i int) {
		switch i {
		case 0:
			m.ID = s.value()
		case 1:
			m.Method = s.text()
		case 2:
			m.Params = s.value()
		case 3:
			m.Result = s.value()
		default:
			s.odd = true
		}
	})
}

// parse is json.Unmarshal for a message, which keeps parts of body.
func parse(body []byte) (*Message, error) {
	m := &Message{}
	s := scanner{b: body}
	if s.message(m); s.done() {
		return m, nil
	}
	m = &Message{}
	return m, json.Unmarshal(body, m)
}

// Decode reads the parameters of a request.
func Decode[P any](raw json.RawMessage) (*P, error) {
	p := new(P)
	s := scanner{b: raw}
	switch p := any(p).(type) {
	case *TextDocumentPositionParams:
		s.place(p, nil)
	case *ReferenceParams:
		s.place(&p.TextDocumentPositionParams, func() {
			s.object([]string{"includeDeclaration"}, func(int) { p.Context.IncludeDeclaration = s.boolean() })
		})
	case *DocumentParams:
		s.object([]string{"textDocument"}, func(int) { s.document(&p.TextDocument) })
	default:
		s.odd = true
	}
	if s.done() {
		return p, nil
	}
	p = new(P)
	return p, json.Unmarshal(raw, p)
}

var (
	placeFields = []string{"textDocument", "position", "context"}
	pointFields = []string{"line", "character"}
)

// place reads a position in a document. context reads the member of that name, nil when
// the parameters have none.
func (s *scanner) place(p *TextDocumentPositionParams, context func()) {
	names := placeFields
	if context == nil {
		names = names[:2]
	}
	s.object(names, func(i int) {
		switch i {
		case 0:
			s.document(&p.TextDocument)
		case 1:
			s.object(pointFields, func(i int) {
				if n := s.number(); i == 0 {
					p.Position.Line = n
				} else {
					p.Position.Character = n
				}
			})
		default:
			context()
		}
	})
}

func (s *scanner) document(d *TextDocumentIdentifier) {
	s.object([]string{"uri"}, func(int) { d.URI = s.text() })
}

func (s *scanner) boolean() bool {
	word := string(s.value())
	s.odd = s.odd || word != "true" && word != "false"
	return word == "true"
}
