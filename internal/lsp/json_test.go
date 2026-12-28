package lsp

import (
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"reflect"
	"strings"
	"testing"
)

const hoverMessage = `{"jsonrpc":"2.0","id":12,"method":"textDocument/hover","params":{"textDocument":{"uri":"file:///a%20b.v"},"position":{"line":3,"character":10}}}`

// oddMessages are read by one of the two ways, depending on how odd they are.
var oddMessages = []string{
	hoverMessage,
	` { "method" : "a" , "id" : "x\ny" , "params" : [ 1 , -0.5e+3 , true , false , null , { } , [ ] , "\u00e9\ud83d\ude00" ] } `,
	`{"id":null,"method":"n"}`, `{"id":{"a":1},"method":"n"}`, `{"id":1,"result":null}`, `{"id":1,"result":{"a":[{}]}}`,
	`{"id":1,"error":{"code":-32601,"message":"no"}}`, `{"id":1,"error":null,"result":2}`,
	`{"ID":1,"Method":"a","PARAMS":{}}`, `{"id":1,"id":2,"method":"a","method":"b","params":1,"params":2}`,
	`{"method":"a","method":null}`, `{"method":null}`, `{"method":3}`, `{"method":"a\/b"}`, `{"method":"\u0061"}`, `{"met\u0068od":"a"}`,
	"{\"method\":\"caf\u00e9\"}", "{\"method\":\"\xff\"}", "{\"method\":\"a\",\"params\":\"\xff\"}", "{\"\xff\":1}", "{\"\u212a\":1,\"re\u017fult\":2}",
	"{\"method\":\"a\tb\"}", "{\"params\":\"a\x01\"}", `{"params":"\ud800"}`, `{"params":"\x"}`, `{"params":"\u12g4"}`, `{"params":"\`,
	``, ` `, `null`, `1`, `"a"`, `[]`, `[{"id":1}]`, `{}`, `{} `, `{}{}`, `{},`, `{`, `{"`, `{"id"`, `{"id":`, `{"id":1`, `{"id":1,`, `{"id":1,}`, `{,}`, `{"id" 1}`, `{id:1}`,
	`{"params":01}`, `{"params":-}`, `{"params":-01}`, `{"params":-0}`, `{"params":1.}`, `{"params":.5}`, `{"params":1e}`, `{"params":1e5}`, `{"params":+1}`, `{"params":0x1}`,
	`{"params":tru}`, `{"params":truee}`, `{"params":nul`, `{"params":[1,]}`, `{"params":[1 2]}`, `{"params":[}`, `{"params":{"a":1,}}`, `{"params":{1:1}}`, `{"params":{"a"}}`,
	`{"params":` + strings.Repeat("[", 80) + strings.Repeat("]", 80) + `}`, `{"params":` + strings.Repeat("[", 80) + `}`,
	"\ufeff{}", "{\"a\":1}\x00", "{\"id\":1\u00a0}",
}

func same(t *testing.T, in string, got, want any, gotErr, wantErr error) {
	t.Helper()
	if fmt.Sprint(gotErr) != fmt.Sprint(wantErr) {
		t.Errorf("%q: got error %v, want %v", in, gotErr, wantErr)
	} else if wantErr == nil && !reflect.DeepEqual(got, want) {
		t.Errorf("%q:\n got %+v\nwant %+v", in, got, want)
	}
}

// spoiled calls f with s after every small damage.
func spoiled(s string, f func(string)) {
	for i := range len(s) {
		f(s[:i])
		f(s[:i] + s[i+1:])
		f(s[:i+1] + s[i:])
		for _, c := range []string{" ", "\n", "\x00", "\"", "\\", "{", "}", "[", "]", ",", ":", "0", "9", "-", ".", "e", "E", "n", "u", "\x7f", "\xff", "\u00e9"} {
			f(s[:i] + c + s[i+1:])
			f(s[:i] + c + s[i:])
		}
	}
}

func TestParse(t *testing.T) {
	check := func(in string) {
		want := &Message{}
		wantErr := json.Unmarshal([]byte(in), want)
		got, err := parse([]byte(in))
		same(t, in, got, want, err, wantErr)
	}
	for _, in := range oddMessages {
		check(in)
	}
	spoiled(hoverMessage, check)
	spoiled(oddMessages[1], check)
}

func checkDecode[P any](t *testing.T, in string) {
	t.Helper()
	want := new(P)
	wantErr := json.Unmarshal([]byte(in), want)
	got, err := Decode[P](json.RawMessage(in))
	same(t, in, got, want, err, wantErr)
}

func TestDecode(t *testing.T) {
	check := func(in string) {
		checkDecode[TextDocumentPositionParams](t, in)
		checkDecode[ReferenceParams](t, in)
		checkDecode[DocumentParams](t, in)
		checkDecode[RenameParams](t, in)
	}
	const usual = `{"textDocument":{"uri":"file:///a.v"},"position":{"line":30,"character":7},"context":{"includeDeclaration":true},"newName":"x"}`
	for _, in := range []string{
		usual, ``, `null`, `{}`, `[1]`, ` { } `, `{"textDocument":null,"position":null,"context":null}`,
		`{"textDocument":{"uri":null}}`, `{"textDocument":{"uri":1}}`, `{"textDocument":{"uri":"a","version":3},"workDoneToken":"t"}`, `{"textDocument":{"URI":"a"}}`,
		`{"textDocument":{"uri":"a"},"textDocument":{}}`, `{"position":{"line":1,"character":2},"position":{"line":3}}`, `{"Position":{"line":1}}`,
		`{"textDocument":{"uri":"file:\/\/\/a\u0020b"}}`, "{\"textDocument\":{\"uri\":\"file:///\u00f1.v\"}}", "{\"textDocument\":{\"uri\":\"file:///\xf1.v\"}}",
		`{"position":{"line":-1}}`, `{"position":{"line":1.0}}`, `{"position":{"line":1e3}}`, `{"position":{"line":"1"}}`, `{"position":{"line":00}}`, `{"position":{"line":0}}`,
		`{"position":{"line":999999999}}`, `{"position":{"line":4294967295}}`, `{"position":{"line":4294967296}}`,
		`{"context":{"includeDeclaration":false}}`, `{"context":{"includeDeclaration":1}}`, `{"context":{"includedeclaration":true}}`, `{"context":{"triggerKind":1}}`,
	} {
		check(in)
	}
	spoiled(usual, check)
}

// strangeStrings mixes what has to be escaped, and what does not, at random.
func strangeStrings() []string {
	parts := []string{"a", "word ", "\"", "\\", "/", "<b>&", "\n", "\r", "\t", "\b", "\f", "\x00", "\x1f", "\x7f", "\u00f1", "\u2028", "\u2029", "\ufffd", "\U0001F600", "\xff", "\xe2\x82", "\xed\xa0\x80", "\u0600"}
	out := append([]string{"", "plain"}, parts...)
	r := rand.New(rand.NewPCG(3, 4))
	for range 500 {
		var b strings.Builder
		for range r.IntN(12) {
			b.WriteString(parts[r.IntN(len(parts))])
		}
		out = append(out, b.String())
	}
	return out
}

// TestAppend checks that what is written by hand reads like what encoding/json writes.
func TestAppend(t *testing.T) {
	check := func(v any) {
		t.Helper()
		raw, err := appendValue([]byte("before"), v)
		if err != nil || string(raw[:6]) != "before" {
			t.Fatalf("%#v: %q, %v", v, raw, err)
		}
		wantRaw, _ := json.Marshal(v)
		var got, want any
		json.Unmarshal(wantRaw, &want)
		if err := json.Unmarshal(raw[6:], &got); err != nil || !reflect.DeepEqual(got, want) {
			t.Errorf("%#v gives %s, %v\nwant %s", v, raw[6:], err, wantRaw)
		}
	}
	at := Range{Position{1, 0}, Position{4294967295, 23}}
	version, zero := int32(-7), int32(0)
	for _, v := range []any{
		nil, json.RawMessage(nil), json.RawMessage(`{"a": [1, "<"]}`), (*Hover)(nil), 3, "a", map[string]any{"b": 1}, &SemanticTokens{Data: []uint32{1, 2}},
		[]Location(nil), []Location{}, []DocumentHighlight(nil), []DocumentHighlight{}, []DocumentHighlight{{at, 2}, {Range{}, 3}},
		[]FoldingRange{}, []FoldingRange{{1, 2, ""}, {0, 4294967295, "comment"}},
		PublishDiagnosticsParams{}, PublishDiagnosticsParams{Version: &version, Diagnostics: []Diagnostic{}}, PublishDiagnosticsParams{Version: &zero},
	} {
		check(v)
	}
	for _, s := range strangeStrings() {
		check(&Hover{MarkupContent{s, s}, at})
		check([]Location{{s, at}, {"", Range{}}})
		check([]FoldingRange{{1, 2, s}})
		check(PublishDiagnosticsParams{URI: s, Diagnostics: []Diagnostic{{at, 1, s, s, s, []int{1, 2}}, {at, -2, "", "", "", nil}}})
	}
}

// TestVerbatim checks that a raw result is not touched, which those that keep encoded
// answers count on.
func TestVerbatim(t *testing.T) {
	var out strings.Builder
	NewConn(strings.NewReader(""), &out).Reply([]byte(`"<\/>"`), json.RawMessage(`[ "<" , 1.0 ]`), nil)
	if _, got, _ := strings.Cut(out.String(), "\r\n\r\n"); got != `{"jsonrpc":"2.0","id":"<\/>","result":[ "<" , 1.0 ]}` {
		t.Errorf("got %s", got)
	}
}

// TestSizes sends messages around the sizes where buffers grow, one after the other.
func TestSizes(t *testing.T) {
	var out strings.Builder
	c := NewConn(strings.NewReader(""), &out)
	var sent []string
	for _, n := range []int{0, 1, 9, 60, 500, 4000, atOnce - 2, atOnce - 1, first + piece - 3, first + piece - 2, first + piece - 1, 70000, 1<<20 + 5, 3, 200000} {
		s := strings.Repeat("x", n)
		sent = append(sent, s)
		if err := c.Notify("m", s); err != nil {
			t.Fatal(err)
		}
		c.Reply([]byte("1"), json.RawMessage(`"`+s+`"`), nil)
	}
	back := NewConn(strings.NewReader(out.String()), &out)
	for _, want := range sent {
		for range 2 {
			m, err := back.Read()
			if err != nil {
				t.Fatal(err)
			}
			raw := m.Params
			if m.Method == "" {
				raw = m.Result
			}
			var got string
			if json.Unmarshal(raw, &got); got != want {
				t.Fatalf("a string of %d bytes came back with %d", len(want), len(got))
			}
		}
	}
}
