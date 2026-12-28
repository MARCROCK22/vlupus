package server

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

const formatTimeout = 3 * time.Minute

var formatSlow = 3 * time.Second

// format runs `v fmt` over a file. Its output defines what formatted V is, so it
// is not worth imitating; it only runs when asked for.
//
// V compiles its formatter the first time and after each update. That can take a
// minute, and all of it is lost if the program is stopped. Editors wait much less
// when they format on save, so the program always runs to its end, even if nobody
// waits for it anymore, and never twice at once.
func (s *Server) format(ctx context.Context, vroot string, f *cache.File) ([]lsp.TextEdit, error) {
	if len(f.Unit().File.Errors()) > 0 {
		return nil, nil // v fmt would refuse it
	}
	if strings.Contains(filepath.Base(f.Path), "_vfmt_off") {
		return nil, nil // v fmt leaves those files alone, but it does not see the name
	}
	exe := vexe(vroot)
	if exe == "" {
		return nil, &lsp.Error{Code: lsp.RequestFailed, Message: "the V compiler was not found, so the file cannot be formatted"}
	}
	// V reads the types of a generated module, which may have any name, from the files next
	// to it. It cannot with a text that comes from here.
	saved := func() bool {
		b, err := os.ReadFile(f.Path)
		return err == nil && string(b) == f.Text()
	}
	what := "-"
	if f.Unit().File.Generated {
		if what = f.Path; !saved() {
			return nil, &lsp.Error{Code: lsp.RequestFailed, Message: "V can only format a file of a generated module once it is saved"}
		}
	}
	select {
	case s.formatting <- struct{}{}:
	case <-ctx.Done():
		return nil, ctx.Err()
	}
	limit, cancel := context.WithTimeout(context.Background(), formatTimeout)
	var stdout, stderr bytes.Buffer
	run := func(what string) error {
		args := []string{"fmt", what}
		if strings.HasSuffix(f.Path, ".js.v") {
			args = []string{"-b", "js", "fmt", what} // or c'text' is written in another way
		}
		cmd := exec.CommandContext(limit, exe, args...)
		cmd.Dir = filepath.Dir(f.Path)
		if what == "-" {
			cmd.Stdin = strings.NewReader(f.Text())
		}
		stdout.Reset()
		stderr.Reset()
		cmd.Stdout, cmd.Stderr = &stdout, &stderr
		cmd.WaitDelay = time.Second // the programs that V starts may outlive it
		hideWindow(cmd)
		return cmd.Run()
	}
	done := make(chan error, 1)
	go func() {
		timer := time.AfterFunc(formatSlow, func() {
			s.message(3, "V is building its formatter, which can take a minute. It does so once after each update.")
		})
		err := run(what)
		if err != nil && what == "-" && limit.Err() == nil && saved() {
			err = run(f.Path) // it may import a generated module
		}
		cancel()
		<-s.formatting
		if !timer.Stop() && ctx.Err() != nil && err == nil {
			s.message(3, "The formatter of V is ready.")
		}
		done <- err
	}()
	var err error
	select {
	case err = <-done:
	case <-ctx.Done():
		return nil, ctx.Err()
	}
	if err != nil {
		if errors.Is(limit.Err(), context.DeadlineExceeded) {
			return nil, fmt.Errorf("v fmt did not finish in %s", formatTimeout)
		}
		return nil, fmt.Errorf("v fmt failed: %s", strings.TrimSpace(firstLine(stderr.String())+" "+err.Error()))
	}
	out := stdout.String()
	if strings.TrimSpace(out) == "" && strings.TrimSpace(f.Text()) != "" {
		return nil, fmt.Errorf("v fmt gave no output: %s", firstLine(stderr.String()))
	}
	return diff(f, out), nil
}

func firstLine(s string) string {
	line, _, _ := strings.Cut(strings.TrimSpace(s), "\n")
	return line
}

func vexe(vroot string) string {
	for _, name := range []string{"v.exe", "v"} {
		p := filepath.Join(vroot, name)
		if st, err := os.Stat(p); err == nil && !st.IsDir() && vroot != "" {
			return p
		}
	}
	return ""
}

// diff returns the edit that turns the file into text, without the lines that are
// equal at both ends.
func diff(f *cache.File, text string) []lsp.TextEdit {
	if strings.Contains(f.Text(), "\r\n") {
		text = strings.ReplaceAll(strings.ReplaceAll(text, "\r\n", "\n"), "\n", "\r\n")
	}
	old := f.Text()
	if old == text {
		return nil
	}
	start := 0
	for i := 0; i < len(old) && i < len(text) && old[i] == text[i]; i++ {
		if old[i] == '\n' {
			start = i + 1
		}
	}
	a, b := old[start:], text[start:]
	end := 0
	for i := 1; i <= len(a) && i <= len(b) && a[len(a)-i] == b[len(b)-i]; i++ {
		if a[len(a)-i] == '\n' {
			end = i - 1
		}
	}
	return []lsp.TextEdit{{
		Range:   rangeOf(f, syntax.Span{P: int32(start), E: int32(len(old) - end)}),
		NewText: b[:len(b)-end],
	}}
}
