package lsp

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"strings"
	"testing"
)

func TestRead(t *testing.T) {
	in := "Content-Length: 40\r\nContent-Type: x; charset=utf-8\r\n\r\n" + `{"jsonrpc":"2.0","id":1,"method":"abcd"}` +
		"content-length:3\n\n{x}" +
		"Content-Length: 25\r\n\r\n" + `{"id":"a","result":[1,2]}`
	c := NewConn(strings.NewReader(in), io.Discard)
	m, err := c.Read()
	if err != nil || m.Method != "abcd" || !m.IsRequest() {
		t.Fatalf("got %+v, %v", m, err)
	}
	var e *Error
	if _, err = c.Read(); !errors.As(err, &e) || e.Code != ParseError {
		t.Fatalf("got %v, want a parse error", err)
	}
	m, err = c.Read()
	if err != nil || m.IsRequest() || string(m.ID) != `"a"` || string(m.Result) != "[1,2]" {
		t.Fatalf("got %+v, %v", m, err)
	}
	if _, err = c.Read(); err != io.EOF {
		t.Fatalf("got %v at the end", err)
	}
}

func TestReadBad(t *testing.T) {
	long := "X: " + strings.Repeat("x", 1<<17) // longer than the buffer
	m, err := NewConn(strings.NewReader(long+"\r\nContent-Length: 11\r\n\r\n"+`{"id":"12"}`), io.Discard).Read()
	if err != nil || string(m.ID) != `"12"` {
		t.Errorf("after a long header: %+v, %v", m, err)
	}
	for _, in := range []string{"Content-Length: 10\r\n\r\n{}", "Content-Length: -1\r\n\r\n", "Content-Length: x\r\n\r\n", "nonsense\r\n\r\n", "Content-Len", long, long[3:] + "\n"} {
		if _, err := NewConn(strings.NewReader(in), io.Discard).Read(); err == nil || errors.Is(err, io.EOF) && err == io.EOF {
			t.Errorf("%q: got %v", in, err)
		}
	}
}

func TestReply(t *testing.T) {
	var out bytes.Buffer
	c := NewConn(strings.NewReader(""), &out)
	c.Reply([]byte("7"), nil, nil)
	c.Reply([]byte(`"b"`), nil, errors.New("no"))
	c.Reply(nil, nil, &Error{ParseError, "bad"})
	want := ""
	for _, body := range []string{
		`{"jsonrpc":"2.0","id":7,"result":null}`,
		`{"jsonrpc":"2.0","id":"b","error":{"code":-32803,"message":"no"}}`,
		`{"jsonrpc":"2.0","id":null,"error":{"code":-32700,"message":"bad"}}`,
	} {
		want += fmt.Sprintf("Content-Length: %d\r\n\r\n%s", len(body), body)
	}
	if got := out.String(); got != want {
		t.Errorf("got %q\nwant %q", got, want)
	}
}
