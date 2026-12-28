package main

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"time"

	"github.com/MARCROCK22/vlupus/internal/project"
)

// compiler is V itself.
type compiler struct {
	root string // a copy of its code
}

// said is something that V says about a place.
type said struct {
	File     string
	Line     int
	Col      int
	Severity string
	Message  string
}

// checked is what V says about a program.
type checked struct {
	list []said
	// loose is what it says about no place, or without saying it well.
	loose string
	took  time.Duration
}

// check lets V check a file or a folder for a platform.
func (v compiler) check(t project.Target, what string, flags ...string) checked {
	args := []string{"-check", "-json-errors", "-message-limit", "1000000"}
	if t.OS != project.Host().OS {
		args = append(args, "-os", t.OS)
	}
	if t.Arch != project.Host().Arch {
		args = append(args, "-arch", t.Arch)
	}
	if t.Define != "" {
		args = append(args, "-d", t.Define)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	defer cancel()
	cmd := exec.CommandContext(ctx, filepath.Join(v.root, "v"), append(append(args, flags...), what)...)
	cmd.Dir = v.root
	cmd.Env = append(os.Environ(), "VCOLORS=never", "VJOBS=1", "VMODULES="+filepath.Join(v.root, "none"))
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	start := time.Now()
	err := cmd.Run()
	r := checked{took: time.Since(start)}
	for line := range strings.Lines(out.String()) {
		var s said
		if json.Unmarshal([]byte(line), &s) != nil || s.File == "" {
			r.loose += line
			continue
		}
		if !filepath.IsAbs(s.File) {
			s.File = filepath.Join(v.root, s.File)
		}
		r.list = append(r.list, s)
	}
	if ctx.Err() != nil {
		r.loose += "it takes too long\n"
	} else if err != nil && !slices.ContainsFunc(r.list, func(s said) bool { return s.Severity == "error" }) {
		r.loose = "it fails: " + err.Error() + "\n" + r.loose
	}
	return r
}
