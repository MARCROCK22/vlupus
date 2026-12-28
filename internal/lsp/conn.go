// Package lsp implements the part of the Language Server Protocol the server
// speaks: message framing, and the types of the requests it answers.
package lsp

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"strconv"
	"strings"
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
// goroutine; writing is safe from any.
type Conn struct {
	r  *bufio.Reader
	mu sync.Mutex
	w  *bufio.Writer
}

// NewConn returns a connection over r and w.
func NewConn(r io.Reader, w io.Writer) *Conn {
	return &Conn{r: bufio.NewReaderSize(r, 1<<16), w: bufio.NewWriterSize(w, 1<<16)}
}

const maxMessage = 1 << 28

// Read returns the next message. A message that is not JSON gives a *Error, after
// which the connection still works; any other error is final.
func (c *Conn) Read() (*Message, error) {
	size := -1
	for {
		line, err := c.r.ReadString('\n')
		if err != nil {
			if errors.Is(err, io.EOF) && line != "" {
				err = io.ErrUnexpectedEOF
			}
			return nil, err
		}
		line = strings.TrimRight(line, "\r\n")
		if line == "" {
			if size >= 0 {
				break
			}
			continue
		}
		name, value, ok := strings.Cut(line, ":")
		if !ok {
			return nil, fmt.Errorf("bad header %q", line)
		}
		if strings.EqualFold(strings.TrimSpace(name), "Content-Length") {
			size, err = strconv.Atoi(strings.TrimSpace(value))
			if err != nil || size < 0 || size > maxMessage {
				return nil, fmt.Errorf("bad header %q", line)
			}
		}
	}
	body := make([]byte, size)
	if _, err := io.ReadFull(c.r, body); err != nil {
		return nil, err
	}
	m := &Message{}
	if err := json.Unmarshal(body, m); err != nil {
		return nil, &Error{ParseError, "the message is not valid JSON: " + err.Error()}
	}
	return m, nil
}

func (c *Conn) write(v any) error {
	body, err := json.Marshal(v)
	if err != nil {
		return err
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	c.w.WriteString("Content-Length: ")
	c.w.WriteString(strconv.Itoa(len(body)))
	c.w.WriteString("\r\n\r\n")
	c.w.Write(body)
	return c.w.Flush()
}

// Reply answers a request.
func (c *Conn) Reply(id json.RawMessage, result any, err error) error {
	if err != nil {
		var e *Error
		if !errors.As(err, &e) {
			e = &Error{RequestFailed, err.Error()}
		}
		if len(id) == 0 {
			id = json.RawMessage("null")
		}
		return c.write(struct {
			V     string          `json:"jsonrpc"`
			ID    json.RawMessage `json:"id"`
			Error *Error          `json:"error"`
		}{"2.0", id, e})
	}
	return c.write(struct {
		V      string          `json:"jsonrpc"`
		ID     json.RawMessage `json:"id"`
		Result any             `json:"result"`
	}{"2.0", id, result})
}

// Notify sends a notification.
func (c *Conn) Notify(method string, params any) error {
	return c.write(struct {
		V      string `json:"jsonrpc"`
		Method string `json:"method"`
		Params any    `json:"params"`
	}{"2.0", method, params})
}

// Request sends a request. Its answer arrives through Read.
func (c *Conn) Request(id, method string, params any) error {
	return c.write(struct {
		V      string `json:"jsonrpc"`
		ID     string `json:"id"`
		Method string `json:"method"`
		Params any    `json:"params"`
	}{"2.0", id, method, params})
}
