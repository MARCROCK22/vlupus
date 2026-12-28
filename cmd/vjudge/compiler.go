package main

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"github.com/MARCROCK22/vlupus/internal/project"
)

// patience is how long V can take for a program.
const patience = 40 * time.Second

// compiler is V itself.
type compiler struct {
	root string // a copy of its code
	few  bool   // it checks only the functions of the program, not those that it imports
}

// said is something that V says about a place.
type said struct {
	File     string
	Line     int
	Col      int
	Severity string
	Message  string
}

// verdict is what V says about a program.
type verdict struct {
	list []said
	// loose is what it says about no place, or without saying it well.
	loose string
	took  time.Duration
	late  bool // it did not finish
}

// check lets V check a file or a folder for a platform.
func (v compiler) check(t project.Target, what string, flags ...string) verdict {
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
	ctx, cancel := context.WithTimeout(context.Background(), patience)
	defer cancel()
	cmd := exec.CommandContext(ctx, filepath.Join(v.root, "v"), append(append(args, flags...), what)...)
	cmd.Dir = v.root
	cmd.Env = append(os.Environ(), "VCOLORS=never", "VJOBS=1", "VMODULES="+filepath.Join(v.root, "none"))
	if v.few {
		cmd.Env = append(cmd.Env, "V_CHECK_SELECTED_FILES_ONLY=1")
	}
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	start := time.Now()
	err := cmd.Run()
	r := verdict{took: time.Since(start)}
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
		r.late = true
	} else if err != nil && len(r.list) == 0 && r.loose == "" {
		r.loose = err.Error()
	}
	return r
}
