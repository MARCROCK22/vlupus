package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"io/fs"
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
	from string // the code itself
}

// said is something that V says about a place.
type said struct {
	File     string
	Line     int
	Col      int
	Severity string
	Message  string
}

// checking is what V says about a program.
type checking struct {
	list []said
	// loose is what it says about no place, or without saying it well.
	loose string
	took  time.Duration
}

// check lets V check a file or a folder for a platform.
func (v compiler) check(t project.Target, what string, flags ...string) checking {
	args := []string{"-check", "-json-errors", "-message-limit", "1000000"}
	if t.OS != project.Host().OS {
		args = append(args, "-os", t.OS)
	}
	if t.Arch != project.Host().Arch {
		args = append(args, "-arch", t.Arch)
	}
	switch {
	case t.Define == "vgc": // V does not take the flags of a garbage collector by themselves
		args = append(args, "-gc", t.Define)
	case strings.HasPrefix(t.Define, "gcboehm"):
		args = append(args, "-gc", "boehm")
	case t.Define != "":
		args = append(args, "-d", t.Define)
	}
	name := filepath.Join(v.root, "v")
	if t.Define == "ownership" {
		own, err := withOwnership(v.from)
		if name += "_own"; err == nil {
			err = os.Link(own, name)
		}
		if err != nil && !errors.Is(err, fs.ErrExist) {
			return checking{loose: err.Error()}
		}
	}
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	cmd := exec.CommandContext(ctx, name, append(append(args, flags...), what)...)
	cmd.Dir = v.root
	// The bodies of the modules that it imports could only have something wrong themselves.
	cmd.Env = append(os.Environ(), "VCOLORS=never", "VJOBS=1", "VMODULES="+filepath.Join(v.root, "none"), "V_CHECK_SELECTED_FILES_ONLY=1")
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	start := time.Now()
	err := cmd.Run()
	r := checking{took: time.Since(start)}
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
	} else if err != nil && r.loose == "" && !slices.ContainsFunc(r.list, func(x said) bool { return x.Severity == "error" }) {
		r.loose = err.Error()
	}
	return r
}
