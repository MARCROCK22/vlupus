package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/sema"
)

// newCompiler copies the code of V, for programs to be written in it.
func newCompiler(root string) (compiler, error) {
	dir := filepath.Join(os.TempDir(), "vjudge")
	if err := os.RemoveAll(dir); err != nil {
		return compiler{}, err
	}
	cmd := exec.Command("cp", "-a", root, dir)
	cmd.Stderr = os.Stderr
	return compiler{dir, new(sync.Once)}, cmd.Run()
}

// in returns where a file of the project is in the copy.
func (v compiler) in(c *corpus, path string) string {
	return filepath.Join(v.root, filepath.FromSlash(c.rel(path)))
}

var quoted = regexp.MustCompile("`[^`]*`|\\d+")

// generalize leaves the names out of a message, to group it with others.
func generalize(s string) string { return quoted.ReplaceAllString(s, "_") }

func typeNamed(o *sema.Object) *sema.Named {
	return &sema.Named{Pkg: o.Pkg.Key, Mod: o.Pkg.Name, Name: o.Name}
}
