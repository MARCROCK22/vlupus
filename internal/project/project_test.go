package project_test

import (
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"vpls/internal/project"
	"vpls/internal/vtest"
)

func TestSources(t *testing.T) {
	names := []string{
		"a.v", "a_test.v", "b_windows.c.v", "b_nix.c.v", "c_default.c.v", "c_linux.c.v", "d.js.v", "e_d_trace.v", "f_notd_trace.v",
		"g_arm64.v", "h.amd64.v", "i_darwin.c.v", "j_bsd.c.v", "k_android_outside_termux.c.v", "notes.md", "l_default.c.v",
	}
	tests := []struct {
		target project.Target
		want   []string
	}{
		{project.Target{OS: "windows", Arch: "amd64"}, []string{"a.v", "b_windows.c.v", "c_default.c.v", "f_notd_trace.v", "h.amd64.v", "l_default.c.v"}},
		{project.Target{OS: "linux", Arch: "arm64"}, []string{"a.v", "b_nix.c.v", "c_linux.c.v", "f_notd_trace.v", "g_arm64.v", "l_default.c.v"}},
		{project.Target{OS: "macos", Arch: "arm64", Define: "trace"}, []string{"a.v", "b_nix.c.v", "c_default.c.v", "e_d_trace.v", "g_arm64.v", "i_darwin.c.v", "j_bsd.c.v", "l_default.c.v"}},
	}
	for _, tt := range tests {
		got := tt.target.Sources(names)
		slices.Sort(got)
		slices.Sort(tt.want)
		if !slices.Equal(got, tt.want) {
			t.Errorf("%v:\n got %q\nwant %q", tt.target, got, tt.want)
		}
	}
}

func TestFor(t *testing.T) {
	win := project.Target{OS: "windows", Arch: "amd64"}
	for name, want := range map[string]project.Target{
		"a.v":             win,
		"a_windows.c.v":   win,
		"a_nix.c.v":       {OS: "linux", Arch: "amd64"},
		"a_macos.c.v":     {OS: "macos", Arch: "amd64"},
		"a_linux_test.v":  win, // V does not read a platform in the name of a test
		"a_arm64.v":       {OS: "windows", Arch: "arm64"},
		"log_d_trace.v":   {OS: "windows", Arch: "amd64", Define: "trace"},
		"log_notd_fast.v": win,
	} {
		if got := win.For(name); got != want {
			t.Errorf("%s: got %v, want %v", name, got, want)
		}
	}
}

func TestFlags(t *testing.T) {
	linux := project.Target{OS: "linux", Arch: "amd64", Define: "trace"}
	for name, want := range map[string]project.Truth{
		"linux": project.Yes, "windows": project.No, "macos": project.No, "x64": project.Yes, "amd64": project.Yes, "arm64": project.No,
		"js": project.No, "tinyc": project.Maybe, "debug": project.Maybe, "bsd": project.No,
	} {
		if got := linux.Flag(name); got != want {
			t.Errorf("%s: got %v, want %v", name, got, want)
		}
	}
	if linux.Defined("trace") != project.Yes || linux.Defined("other") != project.Maybe {
		t.Error("a flag given by a file name is known, any other is not")
	}
}

type disk struct{}

func (disk) ReadFile(path string) (string, bool) {
	b, err := os.ReadFile(path)
	return string(b), err == nil
}

func (disk) List(dir string) (names []string) {
	entries, _ := os.ReadDir(dir)
	for _, e := range entries {
		if !e.IsDir() {
			names = append(names, e.Name())
		}
	}
	return names
}

func TestResolve(t *testing.T) {
	dir := vtest.Write(t, `
-- app/v.mod --
Module { name: 'app' }
-- app/main.v --
module main
-- app/os/os.v --
module os
-- app/util/util.v --
module util
-- app/util/text/text.v --
module text
-- app/src/deep/deep.v --
module deep
-- app/examples/strings/main.v --
module main
-- app/examples/show.v --
module main
-- app/only_linux/a_linux.c.v --
module only_linux
-- app/only_windows/a_windows.c.v --
module only_windows
-- modules/pkg/v.mod --
Module {
	name: 'pkg'
	base_url: 'lib'
}
-- modules/pkg/lib/pkg.v --
module pkg
-- modules/pkg/lib/inner/inner.v --
module inner
-- modules/nick/alias.v --
@[alias: '../pkg/lib']
module nick
-- sibling/sibling.v --
module sibling
`)
	cfg := vtest.Config()
	cfg.Target = project.Target{OS: "linux", Arch: "amd64"}
	cfg.VModules = []string{filepath.Join(dir, "modules")}
	r := &project.Resolver{Config: cfg, FS: disk{}}
	vlib := filepath.Join(cfg.VRoot, "vlib")
	for _, tt := range []struct{ from, mod, want string }{
		{"app", "util", "app/util"},
		{"app", "util.text", "app/util/text"},
		{"app/util", "util.text", "app/util/text"},
		{"app/util", "text", "app/util/text"},
		{"app", "os", "app/os"}, // the project comes before vlib
		{"app", "deep", "app/src/deep"},
		{"app", "sibling", "sibling"},
		{"app", "pkg", "modules/pkg/lib"},
		{"app", "pkg.inner", "modules/pkg/lib/inner"},
		{"app", "nick", "modules/pkg/lib"},
		{"app", "only_linux", "app/only_linux"},
		{"app", "only_windows", ""},
		{"app", "nowhere", ""},
	} {
		want := ""
		if tt.want != "" {
			want = filepath.Join(dir, filepath.FromSlash(tt.want))
		}
		if got := r.Resolve(filepath.Join(dir, filepath.FromSlash(tt.from)), tt.mod); got != want {
			t.Errorf("%s from %s: got %q, want %q", tt.mod, tt.from, got, want)
		}
	}
	if got, want := r.Resolve(filepath.Join(dir, "app"), "net.http"), filepath.Join(vlib, "net", "http"); got != want {
		t.Errorf("net.http: got %q, want %q", got, want)
	}
	// A folder of programs called strings does not hide the module from its siblings.
	if got, want := r.Resolve(filepath.Join(dir, "app", "examples", "strings"), "strings"), filepath.Join(vlib, "strings"); got != want {
		t.Errorf("strings from the examples: got %q, want %q", got, want)
	}
	if !r.Exists(filepath.Join(dir, "app"), "only_windows") || r.Exists(filepath.Join(dir, "app"), "nowhere") {
		t.Error("Exists must tell a module for another platform from a missing one")
	}

	var paths []string
	for _, m := range r.Modules(filepath.Join(dir, "app")) {
		paths = append(paths, m.Path)
	}
	for _, want := range []string{"util", "util.text", "net.http", "strings", "os", "nick"} {
		if !slices.Contains(paths, want) {
			t.Errorf("Modules lacks %s: %q", want, paths)
		}
	}
	if slices.ContainsFunc(paths, func(p string) bool { return p == "examples.strings" || p == "only_windows" }) {
		t.Errorf("Modules lists what cannot be imported: %q", paths)
	}
}

func TestClean(t *testing.T) {
	if filepath.Separator == '\\' {
		if got := project.Clean(`c:/a/../b`); got != `C:\b` {
			t.Errorf("got %q", got)
		}
	}
	dir := filepath.Join("x", "ab")
	if project.Within(filepath.Join("x", "abc"), dir) || !project.Within(filepath.Join(dir, "c"), dir) || !project.Within(dir, dir) || project.Within(dir, "") {
		t.Error("Within must compare whole names")
	}
}

func TestOnDisk(t *testing.T) {
	if runtime.GOOS != "windows" && runtime.GOOS != "darwin" {
		t.Skip("names differ by their case here")
	}
	dir := vtest.Write(t, "-- Lib/foo.v --\nmodule lib\n")
	want := filepath.Join(dir, "Lib", "foo.v")
	for _, path := range []string{want, filepath.Join(dir, "lib", "Foo.v"), strings.ToUpper(want)} {
		if got := project.OnDisk(path); got != want {
			t.Errorf("%s: got %s, want %s", path, got, want)
		}
	}
	if got, want := project.OnDisk(filepath.Join(dir, "lib", "New.v")), filepath.Join(dir, "Lib", "New.v"); got != want {
		t.Errorf("a file that does not exist: got %s, want %s", got, want)
	}
}

func TestDetect(t *testing.T) {
	dir := vtest.Write(t, `
-- cmd/v/v.v --
module main
-- vlib/builtin/builtin.v --
module builtin
-- examples/hello/hello.v --
module main
`)
	installed := vtest.Config().VRoot
	t.Setenv("VROOT", installed)
	if got := project.Detect("", t.TempDir()).VRoot; got != installed {
		t.Errorf("elsewhere: %q, want %q", got, installed)
	}
	if got := project.Detect("", filepath.Join(dir, "examples", "hello")).VRoot; got != dir {
		t.Errorf("inside of a copy of V: %q, want %q", got, dir)
	}
	if got := project.Detect(installed, dir).VRoot; got != installed {
		t.Errorf("with the option: %q, want %q", got, installed)
	}
}
