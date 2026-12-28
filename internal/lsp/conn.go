// Package lsp implements the part of the Language Server Protocol the server
// speaks: message framing, and the types of the requests it answers.
package lsp

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"strconv"
	"sync"
)

// Error codes of JSON-RPC and the protocol.
const (
	ParseError           = -32700
	InvalidRequest       = -32600
	MethodNotFound       = -32601
	InvalidParams        = -32602
	InternalError        = -32603
	ServerNotInitialized = -32002
	RequestFailed        = -32803
	RequestCancelled     = -32800
	ContentModified      = -32801
)

// Error is a failure sent to the other side.
type Error struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

func (e *Error) Error() string { return e.Message }

// Message is any incoming message. A request has both ID and Method, a
// notification only Method, and a response only ID.
type Message struct {
	ID     json.RawMessage `json:"id"`
	Method string          `json:"method"`
	Params json.RawMessage `json:"params"`
	Result json.RawMessage `json:"result"`
	Error  *Error          `json:"error"`
}

// IsRequest reports whether the message wants an answer.
func (m *Message) IsRequest() bool {
	return m.Method != "" && len(m.ID) > 0 && string(m.ID) != "null"
}

// Conn exchanges messages over a pair of streams. Reading belongs to one
// goroutine at a time; writing is safe from any.
type Conn struct {
	r  *bufio.Reader
	mu sync.Mutex
	w  io.Writer
}

// NewConn returns a connection over r and w.
func NewConn(r io.Reader, w io.Writer) *Conn {
	if f, ok := w.(*os.File); ok {
		widen(f)
	}
	return &Conn{r: bufio.NewReaderSize(r, 1<<16), w: w}
}

const maxMessage = 1 << 28

// line returns the next line of a header, valid until the next read.
func (c *Conn) line() ([]byte, error) {
	line, err := c.r.ReadSlice('\n')
	if errors.Is(err, bufio.ErrBufferFull) {
		long := bytes.Clone(line)
		line, err = c.r.ReadBytes('\n')
		line = append(long, line...)
	}
	if errors.Is(err, io.EOF) && len(line) > 0 {
		err = io.ErrUnexpectedEOF
	}
	return bytes.TrimRight(line, "\r\n"), err
}

// Read returns the next message. A message that is not JSON gives a *Error, after
// which the connection still works; any other error is final.
func (c *Conn) Read() (*Message, error) {
	size := -1
	for {
		line, err := c.line()
		if err != nil {
			return nil, err
		}
		if len(line) == 0 {
			if size >= 0 {
				break
			}
			continue
		}
		name, value, ok := bytes.Cut(line, []byte(":"))
		if !ok {
			return nil, fmt.Errorf("bad header %q", line)
		}
		if bytes.EqualFold(bytes.TrimSpace(name), []byte("Content-Length")) {
			size, err = strconv.Atoi(string(bytes.TrimSpace(value)))
			if err != nil || size < 0 || size > maxMessage {
				return nil, fmt.Errorf("bad header %q", line)
			}
		}
	}
	body := make([]byte, size)
	if _, err := io.ReadFull(c.r, body); err != nil {
		return nil, err
	}
	m, err := parse(body)
	if err != nil {
		return nil, &Error{ParseError, "the message is not valid JSON: " + err.Error()}
	}
	return m, nil
}

// headerRoom is enough for the header of any message.
const headerRoom = len("Content-Length: \r\n\r\n") + 20

var buffers = sync.Pool{New: func() any { return new([]byte) }}

// send writes the message that body appends to a buffer. It goes at once, because every
// write may wake up the other side. If there is a rest, it is the end of a long result:
// it follows in pieces, straight from where it is, and then the brace that closes it.
func (c *Conn) send(body func([]byte) ([]byte, error), rest []byte) error {
	p := buffers.Get().(*[]byte)
	b, err := body(append((*p)[:0], make([]byte, headerRoom)...))
	if err != nil {
		return err
	}
	size := len(b) - headerRoom
	if len(rest) > 0 {
		size += len(rest) + len("}")
	}
	head := append(make([]byte, 0, headerRoom), "Content-Length: "...)
	head = strconv.AppendInt(head, int64(size), 10)
	head = append(head, "\r\n\r\n"...)
	start := headerRoom - len(head)
	copy(b[start:], head)
	c.mu.Lock()
	_, err = c.w.Write(b[start:])
	for ; len(rest) > piece && err == nil; rest = rest[piece:] {
		_, err = c.w.Write(rest[:piece])
	}
	if len(rest) > 0 && err == nil {
		b = append(append(b[:0], rest...), '}') // which is not worth a write
		_, err = c.w.Write(b)
	}
	c.mu.Unlock()
	if cap(b) <= 1<<20 { // the rare huge one is not worth keeping
		*p = b
		buffers.Put(p)
	}
	return err
}

// A result longer than atOnce is written in pieces, so that the other side reads the
// beginning while the server writes the rest. The first one is short, to wake it up soon.
const (
	atOnce = 16 << 10
	first  = 4 << 10
	piece  = 32 << 10
)

// Reply answers a request. A json.RawMessage as result is sent as it is.
func (c *Conn) Reply(id json.RawMessage, result any, err error) error {
	if len(id) == 0 {
		id = json.RawMessage("null")
	}
	if raw, ok := result.(json.RawMessage); ok && err == nil && len(raw) > atOnce {
		return c.send(func(b []byte) ([]byte, error) {
			b = append(b, `{"jsonrpc":"2.0","id":`...)
			b = append(b, id...)
			b = append(b, `,"result":`...)
			return append(b, raw[:first]...), nil
		}, raw[first:])
	}
	return c.send(func(b []byte) ([]byte, error) {
		b = append(b, `{"jsonrpc":"2.0","id":`...)
		b = append(b, id...)
		if err != nil {
			var e *Error
			if !errors.As(err, &e) {
				e = &Error{RequestFailed, err.Error()}
			}
			b = append(b, `,"error":{"code":`...)
			b = strconv.AppendInt(b, int64(e.Code), 10)
			b = append(b, `,"message":`...)
			b = AppendString(b, e.Message)
			return append(b, "}}"...), nil
		}
		b, err := appendValue(append(b, `,"result":`...), result)
		return append(b, '}'), err
	}, nil)
}

// Notify sends a notification.
func (c *Conn) Notify(method string, params any) error {
	return c.send(func(b []byte) ([]byte, error) {
		b = append(b, `{"jsonrpc":"2.0","method":`...)
		b = AppendString(b, method)
		b, err := appendValue(append(b, `,"params":`...), params)
		return append(b, '}'), err
	}, nil)
}

// Request sends a request. Its answer arrives through Read.
func (c *Conn) Request(id, method string, params any) error {
	return c.send(func(b []byte) ([]byte, error) {
		b = append(b, `{"jsonrpc":"2.0","id":`...)
		b = AppendString(b, id)
		b = append(b, `,"method":`...)
		b = AppendString(b, method)
		b, err := appendValue(append(b, `,"params":`...), params)
		return append(b, '}'), err
	}, nil)
}
