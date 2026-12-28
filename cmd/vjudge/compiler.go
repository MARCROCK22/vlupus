package main

import (
	"bytes"
	"cmp"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
)

// usual is how long V can take for most programs.
const usual = 40 * time.Second

// compiler is V itself.
type compiler struct {
	root    string        // a copy of its code
	longest time.Duration // that it can take for a program
	from    string        // the code itself
	few     bool          // it checks only the functions of the program, not those that it imports
}

// said is something that V says about a place.
type said struct {
	File     string
	Line     int
	Col      int
	Severity string
	Message  string
	at       int // in the text of a copy
}

// ruling is what V says about a program.
type ruling struct {
	list []said
	// loose is what it says about no place, or without saying it well.
	loose string
	took  time.Duration
	late  bool // it did not finish
}

// check lets V check a file or a folder for a platform.
func (v compiler) check(t project.Target, what string, flags ...string) ruling {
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
	if t.Define == "ownership" && v.from != "" {
		own, err := withOwnership(v.from)
		if name += "_own"; err == nil {
			err = os.Link(own, name)
		}
		if err != nil && !errors.Is(err, fs.ErrExist) {
			return ruling{loose: err.Error()}
		}
	}
	ctx, cancel := context.WithTimeout(context.Background(), v.longest)
	defer cancel()
	cmd := exec.CommandContext(ctx, name, append(append(args, flags...), what)...)
	cmd.Dir = v.root
	cmd.Env = append(os.Environ(), "VCOLORS=never", "VJOBS=1", "VMODULES="+filepath.Join(v.root, "none"))
	if v.few {
		cmd.Env = append(cmd.Env, "V_CHECK_SELECTED_FILES_ONLY=1")
	}
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	start := time.Now()
	err := cmd.Run()
	r := ruling{took: time.Since(start)}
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
		r.loose += "it takes too long\n"
	} else if err != nil && !slices.ContainsFunc(r.list, func(s said) bool { return s.Severity == "error" }) {
		r.loose = "it fails: " + err.Error() + "\n" + r.loose
	}
	return r
}

// workshop is a copy of the code of V where files are changed. It is not a project, so
// that V checks only the functions of the program, as it does for its own editor.
type workshop struct {
	compiler
	from string
}

// workshops makes one for each thing that can be done at once.
func workshops(root string) ([]*workshop, error) {
	all := make([]*workshop, runtime.GOMAXPROCS(0))
	failed := make([]error, len(all))
	cache.Parallel(len(all), func(i int) { all[i], failed[i] = newWorkshop(root, i) })
	return all, errors.Join(failed...)
}

func newWorkshop(root string, n int) (*workshop, error) {
	to := filepath.Join(filepath.Dir(root), fmt.Sprintf("workshop%d", n))
	err := filepath.WalkDir(root, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(root, p)
		if d.IsDir() {
			return os.MkdirAll(filepath.Join(to, rel), 0o755)
		} else if rel == "v.mod" {
			return nil
		}
		return os.Link(p, filepath.Join(to, rel))
	})
	return &workshop{compiler{root: to, longest: usual, few: true}, root}, err
}

// check lets V check a program with some other texts.
func (w *workshop) check(t project.Target, what string, texts map[string]string, flags ...string) (ruling, error) {
	move := func(path, from, to string) string {
		if rel, err := filepath.Rel(from, path); err == nil && !strings.HasPrefix(rel, "..") {
			return filepath.Join(to, rel)
		}
		return path
	}
	for path, text := range texts {
		there := move(path, w.from, w.root)
		if err := os.Remove(there); err != nil {
			return ruling{}, err
		}
		if err := os.WriteFile(there, []byte(text), 0o644); err != nil {
			return ruling{}, err
		}
	}
	v := w.compiler.check(t, move(what, w.from, w.root), flags...)
	for i := range v.list {
		v.list[i].File = move(v.list[i].File, w.root, w.from)
	}
	for path := range texts {
		there := move(path, w.from, w.root)
		if err := cmp.Or(os.Remove(there), os.Link(path, there)); err != nil {
			return v, err
		}
	}
	return v, nil
}
