package project

import (
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"
)

// Listing what can be imported is a race with the first answer, so it avoids work in
// several ways. These are the plain ones, which say what it must find.

type plainDisk struct{}

func (plainDisk) ReadFile(path string) (string, bool) {
	b, err := os.ReadFile(path)
	return string(b), err == nil
}

func (plainDisk) list(dir string, folders bool) (names []string) {
	entries, _ := os.ReadDir(dir)
	for _, e := range entries {
		if e.IsDir() == folders {
			names = append(names, e.Name())
		}
	}
	return names
}

func (d plainDisk) List(dir string) []string { return d.list(dir, false) }
func (d plainDisk) Dirs(dir string) []string { return d.list(dir, true) }

var moduleClause = regexp.MustCompile(`(?m)^\s*module\s+([A-Za-z_]\w*)`)

func (d plainDisk) Head(path string) (h Head) {
	src, _ := d.ReadFile(path)
	if m := moduleClause.FindStringSubmatch(src); m != nil {
		h.Module = m[1]
	}
	return h
}

func plainFits(t Target, name string) bool {
	if strings.Contains(name, "_d_") || strings.Contains(name, "_notd_") {
		return true
	}
	for suffix, ok := range osSuffixes {
		if strings.Contains(name, "_"+suffix+".") && !ok(t.OS) {
			if suffix == "termux" && strings.Contains(name, "_android_outside_termux.") {
				continue
			}
			return false
		}
	}
	for alias, arch := range archAliases {
		if arch != t.Arch && (strings.Contains(name, "_"+alias+".") || strings.Contains(name, "."+alias+".")) {
			return false
		}
	}
	return true
}

func plainModules(r *Resolver, importerDir string) (out []Module) {
	seen := map[string]bool{}
	var walk func(dir, path string)
	walk = func(dir, path string) {
		if path != "" {
			if home, _ := Spread(r.FS, dir); home != dir {
				return
			}
			if slices.Contains(r.FS.List(dir), "v.mod") {
				m, _ := readManifest(r.FS, dir)
				dir = m.sourceRoot(r.FS, dir)
			}
			says, name := r.moduleIn(dir).Module, Module{Path: path}.Name() // "" for the files of subdirs
			if !seen[path] && r.hasSources(dir) && !r.onlyPrograms(dir) && (says == name || says == "") {
				seen[path] = true
				out = append(out, Module{path, dir})
			}
			path += "."
		}
		for _, name := range r.FS.Dirs(dir) {
			if !SkipDir(name) && name != "tests" && name != "testdata" && name != "examples" && moduleName(name) {
				walk(filepath.Join(dir, name), path+name)
			}
		}
	}
	walk(Root(r.FS, importerDir), "")
	walk(filepath.Join(r.VRoot, "vlib"), "")
	return out
}

func TestClause(t *testing.T) {
	for src, want := range map[string]string{
		"module a": "a", "module a\n": "a", "// module b\nmodule a_1 // c": "a_1", " \t module\n\n b": "b", "\r\nmodule main\r\n": "main",
		"": "", "module": "", "module ": "", "modules a\n": "", "x module a\n": "", "module 1a\nmodule b": "b", "submodule a": "", "module module": "module",
		"modulemodule x\nmodule y": "y", "module ñ\nmodule n": "n", "fn main() {}\n": "",
	} {
		if got, plain := ReadHead(src).Module, moduleClause.FindStringSubmatch(src); got != want || (plain == nil) != (want == "") || plain != nil && plain[1] != want {
			t.Errorf("%q: got %q, want %q; the pattern gives %q", src, got, want, plain)
		}
	}
}

func TestClauseInComment(t *testing.T) {
	for src, want := range map[string]string{
		"/*\n\n  module of ours\n*/\nmodule real\n": "real", "/*\nmodule a\n*/\n": "", "/* a */\nmodule b\n": "b", "// lib/*\nmodule c\n": "c",
	} {
		if got := ReadHead(src).Module; got != want {
			t.Errorf("%q: got %q, want %q", src, got, want)
		}
	}
}

func TestGone(t *testing.T) {
	ago := func(days int) string { return time.Now().AddDate(0, 0, -days).Format(time.DateOnly) }
	for attrs, want := range map[string]bool{
		"@[deprecated; deprecated_after: '" + ago(Patience-1) + "']\n": false,
		"@[deprecated; deprecated_after: '" + ago(Patience+1) + "']\n": true,
		"@[deprecated: 'x']\n@[deprecated_after: '2020-01-31']\n":      true,
		"@[deprecated; deprecated_after: '2020-01-31']\r\n":            true,
		"@[deprecated: 'x']\n@[deprecated_after: '2999-01-31']\n":      false,
		"@[deprecated: 'x']\n":                                     false,
		"@[deprecated_after: '2020-01-31']\n":                      false,
		"// @[deprecated]\n// @[deprecated_after: '2020-01-31']\n": false,
	} {
		if got := ReadHead(attrs + "module a\n"); got != (Head{"a", want}) {
			t.Errorf("%q: got %v", attrs, got)
		}
	}
}

func TestFits(t *testing.T) {
	parts := []string{"x", "_", ".", "d", "notd", "default", "c", "v", "test", "outside", "emscripten", "termux", "android", "wasm32"}
	for suffix := range osSuffixes {
		parts = append(parts, suffix)
	}
	for alias := range archAliases {
		parts = append(parts, alias)
	}
	slices.Sort(parts)
	targets := []Target{{OS: "linux", Arch: "amd64"}, {OS: "windows", Arch: "i386"}, {OS: "android", Arch: "arm64"}, {OS: "termux", Arch: "arm32"}, {OS: "macos", Arch: "arm64"}}
	for _, a := range parts {
		for _, b := range parts {
			for _, name := range []string{a + "_" + b + ".c.v", a + "." + b + ".v", a + "_" + b + "_x.v", "x_" + a + "." + b + "_x.v", "y_" + a + "_" + b + ".v"} {
				for _, target := range targets {
					if got, want := target.Fits(name), plainFits(target, name); got != want {
						t.Fatalf("%s for %v: got %v, want %v", name, target, got, want)
					}
				}
			}
		}
	}
}

// A name can end with that of a platform inside of the one of another.
func TestLongestPlatform(t *testing.T) {
	names := []string{"x_android_outside_termux.c.v", "x_default.c.v"}
	for range 20 {
		if got := (Target{OS: "android", Arch: "arm64"}).Sources(names); !slices.Equal(got, names[:1]) {
			t.Fatalf("got %q, want %q", got, names[:1])
		}
	}
}

// TestModulesOfV compares both ways on the code of V, in $VROOT.
func TestModulesOfV(t *testing.T) {
	root := os.Getenv("VROOT")
	if root == "" {
		t.Skip("VROOT is not set")
	}
	r := &Resolver{VRoot: Clean(root), Target: Host(), FS: plainDisk{}}
	for _, dir := range []string{"", "vlib", "examples", "cmd/tools"} {
		from := filepath.Join(r.VRoot, filepath.FromSlash(dir))
		got, want := r.Modules(from), plainModules(r, from)
		if !slices.Equal(got, want) {
			t.Errorf("from %q: %d modules, want %d", dir, len(got), len(want))
		}
		t.Logf("from %q: %d modules", dir, len(got))
	}
}
