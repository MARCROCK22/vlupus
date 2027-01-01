package project_test

import (
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/vtest"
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
		{project.Target{OS: "linux", Arch: "amd64", Backend: "js"}, []string{"a.v", "d.js.v", "f_notd_trace.v", "h.amd64.v"}},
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

// TestBuilds has all the folders with up to three of some files.
func TestBuilds(t *testing.T) {
	names := []string{
		"a.v", "map.v", "linux.v", "default.v", "a_test.v", "b_windows.c.v", "c_default.c.v", "c_linux.c.v", "d.js.v", "e.c.v", "f_d_trace.v",
		"f_notd_trace.v", "map_d_v3_backend.v", "notes.md", "v.mod", ".v",
	}
	for _, target := range []project.Target{{OS: "windows", Arch: "amd64"}, {OS: "linux", Arch: "arm64", Define: "trace"}, {OS: "linux", Arch: "amd64", Backend: "js"}} {
		for _, a := range names {
			for _, b := range names {
				for _, c := range names {
					in := []string{a, b, c}
					if got, want := target.Builds(in), len(target.Sources(in)) > 0; got != want {
						t.Fatalf("%v builds something of %q: %v, want %v", target, in, got, want)
					}
				}
			}
		}
	}
}

// TestSourcesOfBuiltin chooses the files that are for the backend of V, as V does for
// builtin alone.
func TestSourcesOfBuiltin(t *testing.T) {
	linux := project.Target{OS: "linux", Arch: "amd64"}
	for _, tt := range []struct{ names, want []string }{
		{[]string{"int.v", "int_d_v3_backend.v", "gc_notd_v3_backend.v", "map.v", "map_d_v3_backend.v"}, []string{"int.v", "int_d_v3_backend.v", "map_d_v3_backend.v"}},
		{[]string{"int_d_v3_backend.v", "gc_notd_v3_backend.v", "map.v"}, []string{"gc_notd_v3_backend.v", "map.v"}},
	} {
		if got := linux.Sources(tt.names); !slices.Equal(got, tt.want) {
			t.Errorf("%q:\n got %q\nwant %q", tt.names, got, tt.want)
		}
	}
	if got := linux.For("int_d_v3_backend.v"); got != linux {
		t.Errorf("the platform of a file of builtin is %v", got)
	}
}

func TestFor(t *testing.T) {
	win := project.Target{OS: "windows", Arch: "amd64"}
	for name, want := range map[string]project.Target{
		"a.v":             win,
		"a_windows.c.v":   win,
		"a_nix.c.v":       {OS: "linux", Arch: "amd64"},
		"a_macos.c.v":     {OS: "macos", Arch: "amd64"},
		"a_linux_test.v":  {OS: "linux", Arch: "amd64"},
		"a_test.v":        win,
		"a_arm64.v":       {OS: "windows", Arch: "arm64"},
		"log_d_trace.v":   {OS: "windows", Arch: "amd64", Define: "trace"},
		"log_notd_fast.v": win,
		"js.v":            win,
		"a_test.wasm.v":   {OS: "windows", Arch: "amd64", Backend: "wasm"},
		"a.js.v":          {OS: "windows", Arch: "amd64", Backend: "js"},
	} {
		if got := win.For(name); got != want {
			t.Errorf("%s: got %v, want %v", name, got, want)
		}
	}
	beside := []string{"a_default.c.v", "a_windows.c.v", "a_linux.c.v", "b_linux.c.v"}
	for name, want := range map[string]string{"a_default.c.v": "macos", "b_default.c.v": "windows"} {
		if got := win.For(name, beside...).OS; got != want {
			t.Errorf("%s next to %q is for %s, want %s", name, beside, got, want)
		}
	}
}

// TestBackend checks the flag that V sets for its builtin, and only for it.
func TestBackend(t *testing.T) {
	linux := project.Target{OS: "linux", Arch: "amd64"}
	builtin := linux
	builtin.Builtin = true
	if a, b := linux.Defined("v3_backend"), builtin.Defined("v3_backend"); a != project.Maybe || b != project.Yes {
		t.Errorf("the flag of the backend is %v, and %v for builtin", a, b)
	}
}

// TestWith checks which flag a test asks for.
func TestWith(t *testing.T) {
	for text, want := range map[string]string{
		"module main\n":                                                       "",
		"// vtest vflags: -d big\nmodule main\n":                              "big",
		"// vtest vflags: -w -d big -prod":                                    "big",
		"// vtest build: linux\r\n// vtest vflags: -d big\r\n":                "big",
		"// vtest vflags: -d big\n// vtest vflags: -w\n":                      "",
		"// vtest vflags: -d\nmodule main\n":                                  "",
		"module main\n// vtest vflags: -define big=1\n":                       "big",
		"// vtest vflags: -d big\nfn f() {} // vtest vflags: -d not_a_line\n": "big",
		"// vtest vflags: -no-parallel -autofree\n":                           "autofree",
		"// vtest ownership\n// vtest vflags: -ownership\n":                   "ownership",
		"// vtest vflags: -d big -prealloc -gc none\n":                        "big",
		"// vtest vflags: -gc vgc\n":                                          "vgc",
		"// vtest vflags: -gc boehm\n":                                        "",
		"// vtest vflags: -gc\n":                                              "",
	} {
		if got := (project.Target{OS: "linux"}).With(text); got != (project.Target{OS: "linux", Define: want}) {
			t.Errorf("%q: got %v, want %q", text, got, want)
		}
	}
}

func TestFlags(t *testing.T) {
	linux := project.Target{OS: "linux", Arch: "amd64", Define: "trace"}
	for name, want := range map[string]project.Truth{
		"linux": project.Yes, "windows": project.No, "macos": project.No, "x64": project.Yes, "amd64": project.Yes, "arm64": project.No,
		"js": project.No, "tinyc": project.Maybe, "debug": project.Maybe, "bsd": project.No, "msvc": project.No, "mingw": project.No,
		"little_endian": project.Yes, "big_endian": project.No,
	} {
		if got := linux.Flag(name); got != want {
			t.Errorf("%s: got %v, want %v", name, got, want)
		}
	}
	if windows := (project.Target{OS: "windows", Arch: "amd64"}); windows.Flag("msvc") != project.Maybe {
		t.Error("on Windows there are several compilers of C")
	}
	if (project.Target{Arch: "s390x"}).Flag("big_endian") != project.Yes {
		t.Error("the bytes of s390x go from the big end")
	}
	if linux.Defined("trace") != project.Yes || linux.Defined("other") != project.Maybe {
		t.Error("a flag given by a file name is known, any other is not")
	}
	if u := linux.Usual(); u.Defined("trace") != project.Yes || u.Defined("other") != project.No || u.Defined("gcboehm_opt") != project.Yes {
		t.Error("usually there are only the flags that are given and those of the collector")
	}
	if u := (project.Target{Define: "vgc"}).Usual(); u.Defined("vgc") != project.Yes || u.Defined("gcboehm") != project.No {
		t.Error("there is only one collector")
	}
}

func TestSourcesOfTheCollector(t *testing.T) {
	names := []string{"a_d_gcboehm.c.v", "a_d_gcboehm_opt.v", "b_notd_gcboehm.c.v", "b_notd_gcboehm_opt.v"}
	if got := project.Host().Sources(names); !slices.Equal(got, names[:2]) && !slices.Equal(got, []string{names[1], names[0]}) {
		t.Errorf("V builds %q", got)
	}
	names = append(names, "a_d_vgc.c.v")
	if got := (project.Target{Define: "vgc"}).Sources(names); !slices.Equal(got, names[2:]) {
		t.Errorf("with the other collector, V builds %q", got)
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

func (disk) Dirs(dir string) (names []string) {
	entries, _ := os.ReadDir(dir)
	for _, e := range entries {
		if e.IsDir() {
			names = append(names, e.Name())
		}
	}
	return names
}

func (d disk) Head(path string) project.Head {
	src, _ := d.ReadFile(path)
	return project.ReadHead(src)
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
-- app/only_js/a.js.v --
module only_js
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
-- app/mixed/kinds.v --
module kinds
-- app/mixed/main.v --
module main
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
		{"app", "only_js", ""},
		{"app", "nowhere", ""},
		{"app/mixed", "kinds", "app/mixed"},
		{"app", "kinds", ""},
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
	// The tests of V are the project of the modules below them, and its library is not one.
	tests := vtest.Write(t, `
-- vlib/v/tests/one/one_test.v --
import config
-- vlib/v/tests/one/config/config.v --
module config
-- vlib/v/tests/one/helper/helper.v --
module helper
-- vlib/config/config.v --
module config
-- vlib/crypto/crypto.v --
module crypto
-- vlib/crypto/config/config.v --
module config
-- vlib/crypto/keys/keys.v --
module keys
-- vlib/crypto/linux_bare/linux.v --
module crypto
-- vlib/crypto/old/old.v --
/*
module old
*/
-- vlib/play/one.v --
module main
-- vlib/play/keys/one.v --
module main
-- vlib/play/crypto/keys/one.v --
module main
`)
	of := &project.Resolver{VRoot: tests, Target: cfg.Target, FS: disk{}}
	for from, want := range map[string]string{"v/tests/one/helper": "v/tests/one/config", "crypto/keys": "config"} {
		if got, want := of.Resolve(filepath.Join(tests, "vlib", from), "config"), filepath.Join(tests, "vlib", want); got != want {
			t.Errorf("config from %s: got %q, want %q", from, got, want)
		}
	}
	play, hidden := filepath.Join(tests, "vlib", "play"), []string{}
	var all []string
	for _, m := range of.Modules(play) {
		if all = append(all, m.Path); of.Hidden(play, m) {
			hidden = append(hidden, m.Path)
		}
	}
	if want := []string{"config", "crypto", "crypto.config", "crypto.keys"}; !slices.Equal(all, want) {
		t.Errorf("modules %q, want %q", all, want)
	}
	if want := []string{"crypto.keys"}; !slices.Equal(hidden, want) {
		t.Errorf("hidden by programs: %q, want %q", hidden, want)
	}
	if !r.Exists(filepath.Join(dir, "app"), "only_windows") || r.Exists(filepath.Join(dir, "app"), "nowhere") {
		t.Error("Exists must tell a module for another platform from a missing one")
	}
	if r.Exists(filepath.Join(dir, "app"), "only_js") || slices.ContainsFunc(r.Folders(filepath.Join(dir, "app"), ""), func(m project.Module) bool { return m.Path == "only_js" }) {
		t.Error("a module for JavaScript is none for a program in C")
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

// TestSubdirs has a module whose files are in several folders.
func TestSubdirs(t *testing.T) {
	dir := vtest.Write(t, `
-- app/v.mod --
Module {
	name: 'app'
	subdirs: ['repo',
		"user/admin"]
}
-- app/main.v --
module main
-- app/repo/repo.v --
module main
-- app/repo/deep/deep.v --
module main
-- app/repo/other/v.mod --
Module { name: 'other' }
-- app/repo/other/other.v --
module other
-- app/user/user.v --
module user
-- app/user/admin/admin_test.v --
module main
-- modules/gui/v.mod --
Module {
	name: 'gui'
	base_url: 'src'
	subdirs: ['parts']
}
-- modules/gui/src/parts/button.v --
module gui
-- modules/gui/src/colors/colors.v --
module colors
-- modules/plain/v.mod --
Module { name: 'plain' }
-- modules/plain/plain.v --
module plain
-- src/linked/linked.v --
module linked
-- src/linked/inner/inner.v --
module inner
`)
	at := func(name string) string { return filepath.Join(dir, filepath.FromSlash(name)) }
	all := []string{at("app"), at("app/repo"), at("app/repo/deep"), at("app/user/admin")}
	for name, want := range map[string]string{
		"app": "app", "app/repo": "app", "app/repo/deep": "app", "app/user/admin": "app",
		"app/repo/other": "", "app/user": "", "modules/gui/src/parts": "modules/gui/src", "modules/gui": "", "modules/plain": "",
	} {
		home, dirs := project.Spread(disk{}, at(name))
		switch {
		case want == "" && (home != at(name) || !slices.Equal(dirs, []string{at(name)})):
			t.Errorf("%s: got %q of %q, want it alone", name, home, dirs)
		case want != "" && home != at(want), want == "app" && !slices.Equal(dirs, all):
			t.Errorf("%s: got %q of %q", name, home, dirs)
		}
	}

	linked := os.Symlink(at("src/linked"), at("modules/linked")) == nil
	cfg := vtest.Config()
	cfg.VModules = []string{at("modules")}
	r := &project.Resolver{Config: cfg, FS: disk{}}
	if got := r.Resolve(at("app"), "gui"); got != at("modules/gui/src") {
		t.Errorf("a module without files in its root: got %q", got)
	}
	found := map[string]string{}
	for _, m := range r.Modules(at("app")) {
		found[m.Path] = m.Dir
	}
	want := map[string]string{"user": "app/user", "gui": "modules/gui/src", "gui.colors": "modules/gui/src/colors", "plain": "modules/plain", "repo": "", "gui.parts": "", "gui.src": ""}
	if linked {
		want["linked"], want["linked.inner"] = "src/linked", "src/linked/inner"
	}
	for path, name := range want {
		if name != "" {
			name = at(name)
		}
		if found[path] != name {
			t.Errorf("module %s: got %q, want %q", path, found[path], name)
		}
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

func TestReal(t *testing.T) {
	dir := vtest.Write(t, "-- a/b/c.v --\nmodule b\n")
	link := filepath.Join(dir, "link")
	if err := os.Symlink(filepath.Join("a", "b"), link); err != nil {
		t.Skip(err)
	}
	if got, want := project.Real(filepath.Join(link, "c.v")), filepath.Join(dir, "a", "b", "c.v"); got != want {
		t.Errorf("got %s, want %s", got, want)
	}
	loop := filepath.Join(dir, "loop")
	if err := os.Symlink("loop", loop); err != nil {
		t.Fatal(err)
	}
	project.Real(loop) // it ends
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

// The package of Nix leaves V in lib, and a script that runs it in bin.
func TestDetectPackaged(t *testing.T) {
	dir, err := filepath.EvalSymlinks(vtest.Write(t, `
-- bin/v.bat --
#!/bin/sh
-- lib/vlib/builtin/builtin.v --
module builtin
`))
	if err != nil {
		t.Fatal(err)
	}
	command := filepath.Join(dir, "bin", "v.bat") // Windows only runs those with an extension
	if err := os.Chmod(command, 0o755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("VROOT", "")
	t.Setenv("VEXE", "")
	t.Setenv("VLS_V_COMMAND", command)
	if got, want := project.Detect("", t.TempDir()).VRoot, filepath.Join(dir, "lib"); got != want {
		t.Errorf("got %q, want %q", got, want)
	}
}
