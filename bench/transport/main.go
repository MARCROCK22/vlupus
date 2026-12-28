// Command transport is an experiment: how long a request and its answer take between two
// processes, by how the server writes.
package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"slices"
	"strconv"
	"strings"
	"syscall"
	"time"
	"unsafe"
)

const ways = 8

func main() {
	if len(os.Args) > 2 {
		way, _ := strconv.Atoi(os.Args[1])
		size, _ := strconv.Atoi(os.Args[2])
		serve(way, size)
		return
	}
	names := []string{"copy", "copy, 1M pipe", "3 writes", "3 writes, 1M pipe", "writev, 1M pipe", "writev", "copy, 256K pipe", "copy, waits 100 us awake"}
	fmt.Print("| bytes |")
	for _, n := range names {
		fmt.Printf(" %s |", n)
	}
	fmt.Println()
	for _, size := range []int{300, 1000, 40000} {
		all := make([][]float64, ways)
		for range 5 {
			for w := range ways {
				all[w] = append(all[w], ask(w, size, 60)...)
			}
		}
		fmt.Printf("| %d |", size)
		for _, v := range all {
			slices.Sort(v)
			fmt.Printf(" %.0f (%.0f-%.0f) |", v[len(v)/2], v[len(v)/10], v[len(v)*9/10])
		}
		fmt.Println()
	}
}

func ask(way, size, n int) (out []float64) {
	cmd := exec.Command(os.Args[0], strconv.Itoa(way), strconv.Itoa(size))
	in, _ := cmd.StdinPipe()
	o, _ := cmd.StdoutPipe()
	cmd.Stderr = os.Stderr
	cmd.Start()
	defer cmd.Wait()
	defer in.Close()
	r := bufio.NewReaderSize(o, 1<<20)
	type done struct {
		at time.Time
		n  int
	}
	got := make(chan done, 1)
	go func() {
		for {
			size := 0
			for {
				line, err := r.ReadString('\n')
				if err != nil {
					return
				}
				line = strings.TrimSpace(line)
				if line == "" {
					break
				}
				_, v, _ := strings.Cut(line, ":")
				size, _ = strconv.Atoi(strings.TrimSpace(v))
			}
			body := make([]byte, size)
			if _, err := io.ReadFull(r, body); err != nil {
				return
			}
			at := time.Now()
			var m struct{ ID, Result json.RawMessage }
			if err := json.Unmarshal(body, &m); err != nil {
				panic(err)
			}
			got <- done{at, len(m.Result)}
		}
	}()
	for i := range n {
		from := time.Now()
		b, _ := json.Marshal(map[string]any{"jsonrpc": "2.0", "id": i, "method": "textDocument/documentSymbol", "params": map[string]any{"textDocument": map[string]any{"uri": "file:///home/runner/work/a.v"}}})
		fmt.Fprintf(in, "Content-Length: %d\r\n\r\n%s", len(b), b)
		d := <-got
		if d.n < size {
			panic("short")
		}
		if i > 4 {
			out = append(out, float64(d.at.Sub(from).Nanoseconds())/1000)
		}
	}
	return out
}

func serve(way, size int) {
	item := `{"name":"abc","detail":"fn (a int) string","kind":12,"range":{"start":{"line":1,"character":2},"end":{"line":3,"character":4}}}`
	raw := []byte("[" + item)
	for len(raw) < size {
		raw = append(append(raw, ','), item...)
	}
	raw = append(raw, ']')
	pipe := map[int]uintptr{1: 1 << 20, 3: 1 << 20, 4: 1 << 20, 6: 1 << 18}[way]
	if pipe > 0 {
		if _, _, e := syscall.Syscall(syscall.SYS_FCNTL, 1, 1031, pipe); e != 0 {
			fmt.Fprintln(os.Stderr, "no pipe", e)
		}
	}
	r := bufio.NewReaderSize(os.Stdin, 1<<16)
	var buf []byte
	for id := 0; ; id++ {
		if way == 7 {
			p := struct {
				fd              int32
				events, revents int16
			}{0, 1, 0}
			for from := time.Now(); time.Since(from) < 100*time.Microsecond; {
				if n, _, _ := syscall.Syscall(syscall.SYS_POLL, uintptr(unsafe.Pointer(&p)), 1, 0); n == 1 {
					break
				}
			}
		}
		line, err := r.ReadSlice('\n')
		if err != nil {
			return
		}
		n, _ := strconv.Atoi(strings.TrimSpace(string(line[len("Content-Length:"):])))
		r.ReadSlice('\n')
		body := make([]byte, n)
		io.ReadFull(r, body)
		prefix := fmt.Sprintf(`{"jsonrpc":"2.0","id":%d,"result":`, id)
		buf = append(buf[:0], fmt.Sprintf("Content-Length: %d\r\n\r\n%s", len(prefix)+len(raw)+1, prefix)...)
		switch way {
		case 0, 1, 6, 7:
			buf = append(append(buf, raw...), '}')
			os.Stdout.Write(buf)
		case 2, 3:
			first := min(len(raw), 1<<16-len(buf))
			buf = append(buf, raw[:first]...)
			if first == len(raw) {
				os.Stdout.Write(append(buf, '}'))
				break
			}
			os.Stdout.Write(buf)
			os.Stdout.Write(raw[first:])
			os.Stdout.Write([]byte{'}'})
		default:
			end := []byte{'}'}
			parts := [][]byte{buf, raw, end}
			for len(parts) > 0 {
				var vec [3]syscall.Iovec
				for i, p := range parts {
					vec[i] = syscall.Iovec{Base: &p[0], Len: uint64(len(p))}
				}
				n, _, e := syscall.Syscall(syscall.SYS_WRITEV, 1, uintptr(unsafe.Pointer(&vec)), uintptr(len(parts)))
				if e != 0 {
					panic(e)
				}
				for n > 0 && n >= uintptr(len(parts[0])) {
					n -= uintptr(len(parts[0]))
					parts = parts[1:]
				}
				if n > 0 {
					parts[0] = parts[0][n:]
				}
			}
		}
	}
}
