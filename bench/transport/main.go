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
)

const ways = 8

func main() {
	if len(os.Args) > 2 {
		way, _ := strconv.Atoi(os.Args[1])
		size, _ := strconv.Atoi(os.Args[2])
		serve(way, size)
		return
	}
	names := []string{"copy", "60K rest }", "60K rest 16K}", "copy, 64K each", "60K 64K.. }", "16K rest 16K}", "16K 32K.. }", "4K rest 16K}"}
	fmt.Print("| bytes |")
	for _, n := range names {
		fmt.Printf(" %s |", n)
	}
	fmt.Println()
	for _, size := range []int{40000, 67500, 212000, 470000} {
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
	if _, _, e := syscall.Syscall(syscall.SYS_FCNTL, 1, 1031, 1<<20); e != 0 {
		fmt.Fprintln(os.Stderr, "no pipe", e)
	}
	r := bufio.NewReaderSize(os.Stdin, 1<<16)
	var buf []byte
	for id := 0; ; id++ {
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
		const all = 1 << 30
		first := []int{all, 60 << 10, 60 << 10, all, 60 << 10, 16 << 10, 16 << 10, 4 << 10}[way]
		chunk := []int{all, all, all, 64 << 10, 64 << 10, all, 32 << 10, all}[way]
		last := []int{0, 0, 16 << 10, 0, 1, 16 << 10, 1, 16 << 10}[way]
		if first >= len(raw) {
			buf = append(append(buf, raw...), '}')
			for b := buf; len(b) > 0; {
				n := min(chunk, len(b))
				os.Stdout.Write(b[:n])
				b = b[n:]
			}
			continue
		}
		buf = append(buf, raw[:first]...)
		os.Stdout.Write(buf)
		rest := raw[first:]
		for len(rest) > max(last, 1) && len(rest) > chunk || last > 1 && len(rest) > last {
			n := min(chunk, len(rest)-last)
			os.Stdout.Write(rest[:n])
			rest = rest[n:]
		}
		if way == 1 {
			os.Stdout.Write(rest)
			rest = nil
		}
		buf = append(append(buf[:0], rest...), '}')
		os.Stdout.Write(buf)
	}
}
