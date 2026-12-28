// Package vtest holds what the tests share: a tiny installation of V, and
// projects written inside a test.
package vtest

import (
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/project"
)

// Config returns the settings that use the installation in testdata.
func Config() project.Config {
	_, self, _, _ := runtime.Caller(0)
	return project.Config{VRoot: project.Clean(filepath.Join(filepath.Dir(self), "testdata", "vroot")), Target: project.Host()}
}

// File is one file of an archive.
type File struct{ Name, Text string }

// Split reads an archive, where each file follows a line such as `-- lib/a.v --`.
func Split(archive string) []File {
	var out []File
	for line := range strings.Lines(archive) {
		if name, ok := strings.CutPrefix(strings.TrimSpace(line), "-- "); ok && strings.HasSuffix(name, " --") {
			out = append(out, File{Name: strings.TrimSuffix(name, " --")})
		} else if len(out) > 0 {
			out[len(out)-1].Text += line
		}
	}
	return out
}

// Write puts the files of an archive in a new directory and returns it.
func Write(t testing.TB, archive string) string {
	t.Helper()
	dir := t.TempDir()
	if real, err := filepath.EvalSymlinks(dir); err == nil {
		dir = real
	}
	dir = project.Clean(dir)
	for _, f := range Split(archive) {
		path := filepath.Join(dir, filepath.FromSlash(f.Name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(f.Text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}
