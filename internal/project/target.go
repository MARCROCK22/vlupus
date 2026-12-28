// Package project answers which files make up a V module and which directory an
// import names, following the rules of the V compiler (vlib/v/pref and
// vlib/v/driver).
package project

import (
	"cmp"
	"runtime"
	"slices"
	"strings"
)

// Target is the platform code is analyzed for. File names and `$if` conditions
// select code by it.
type Target struct {
	OS, Arch string
	// Define is the flag given with -d, for files such as `log_d_trace.v`.
	Define string
}

// Host is the platform the server runs on, in V's spelling.
func Host() Target {
	os, arch := runtime.GOOS, runtime.GOARCH
	if os == "darwin" {
		os = "macos"
	}
	switch arch {
	case "386":
		arch = "i386"
	case "arm":
		arch = "arm32"
	}
	return Target{OS: os, Arch: arch}
}

// define returns the flag a file name asks for, and whether it asks for its
// absence.
func define(name string) (flag string, absent bool) {
	name, _, _ = strings.Cut(name, ".")
	name = strings.TrimSuffix(name, "_test")
	if _, flag, ok := strings.Cut(name, "_notd_"); ok {
		return flag, true
	}
	if _, flag, ok := strings.Cut(name, "_d_"); ok {
		return flag, false
	}
	return "", false
}

var archAliases = map[string]string{
	"amd64": "amd64", "x64": "amd64", "x86_64": "amd64", "arm64": "arm64", "aarch64": "arm64",
	"x86": "i386", "i386": "i386", "i486": "i386", "i586": "i386", "i686": "i386", "x32": "i386", "x86_32": "i386",
	"ia-32": "i386", "ia32": "i386", "arm32": "arm32", "rv32": "rv32", "riscv32": "rv32", "rv64": "rv64",
	"riscv64": "rv64", "ppc": "ppc", "ppc64": "ppc64", "ppc64le": "ppc64le", "s390x": "s390x",
	"loongarch64": "loongarch64", "mips64le": "mips64le", "mips64el": "mips64le", "mips64": "mips64",
	"sparc64": "sparc64", "wasm32": "wasm32",
}

var bsds = []string{"freebsd", "openbsd", "netbsd", "dragonfly"}

// osSuffixes maps the platform part of a file name to the systems it fits.
var osSuffixes = map[string]func(os string) bool{
	"nix":                    func(os string) bool { return os != "windows" },
	"windows":                is("windows"),
	"linux":                  is("linux"),
	"macos":                  is("macos"),
	"darwin":                 is("macos"),
	"bsd":                    func(os string) bool { return os == "macos" || slices.Contains(bsds, os) },
	"android":                func(os string) bool { return os == "android" || os == "termux" },
	"android_outside_termux": is("android"),
	"termux":                 is("termux"),
	"ios":                    is("ios"),
	"freebsd":                is("freebsd"),
	"openbsd":                is("openbsd"),
	"netbsd":                 is("netbsd"),
	"dragonfly":              is("dragonfly"),
	"solaris":                is("solaris"),
	"qnx":                    is("qnx"),
	"haiku":                  is("haiku"),
	"serenity":               is("serenity"),
	"vinix":                  is("vinix"),
	"wasm32_emscripten":      is("wasm32_emscripten"),
}

func is(want string) func(string) bool { return func(os string) bool { return os == want } }

// ending is a part of a file name that asks for a platform.
type ending struct {
	name, text string // text has the underscore before the name
	fits       func(os string) bool
	arch       string
}

// systems and arches are the endings that name a system and an architecture, the
// longest first: one may end like another.
var systems, arches = func() (systems, arches []ending) {
	for name, fits := range osSuffixes {
		systems = append(systems, ending{name: name, text: "_" + name, fits: fits})
	}
	for name, arch := range archAliases {
		arches = append(arches, ending{name: name, text: "_" + name, arch: arch})
	}
	longest := func(a, b ending) int { return cmp.Or(len(b.name)-len(a.name), strings.Compare(a.name, b.name)) }
	slices.SortFunc(systems, longest)
	slices.SortFunc(arches, longest)
	return systems, arches
}()

// fits reports whether the platform parts of a file name accept t.
func (t Target) fits(name string) bool {
	if strings.Contains(name, "_d_") || strings.Contains(name, "_notd_") {
		return true // what follows names a compile-time define
	}
	for i := range len(name) {
		if name[i] != '.' {
			continue
		}
		part := name[:i] // up to one of the dots
		for _, e := range systems {
			if strings.HasSuffix(part, e.text) && !e.fits(t.OS) {
				if e.name == "termux" && strings.Contains(name, "_android_outside_termux.") {
					continue
				}
				return false
			}
		}
		for _, e := range arches {
			if e.arch != t.Arch && strings.HasSuffix(part, e.name) {
				if at := i - len(e.name) - 1; at >= 0 && (part[at] == '_' || part[at] == '.') {
					return false
				}
			}
		}
	}
	return true
}

// IsTest reports whether the file name is that of a test.
func IsTest(name string) bool { return strings.Contains(name, "_test.") }

// Sources returns the names that V compiles for t when it builds the module that
// holds them, tests excluded.
func (t Target) Sources(names []string) []string {
	var out []string
	specific := map[string]bool{} // bases that have a file for this very platform
	for _, n := range names {
		if !strings.HasSuffix(n, ".v") || strings.HasSuffix(n, ".js.v") || strings.HasSuffix(n, ".wasm.v") || IsTest(n) || !t.fits(n) {
			continue
		}
		if d, absent := define(n); d != "" && (d == t.Define || d == "gcboehm") == absent { // the usual garbage collector
			continue
		}
		if base, suffix := platformBase(n); suffix != "" && suffix != "default" {
			specific[base] = true
		}
		out = append(out, n)
	}
	return slices.DeleteFunc(out, func(n string) bool {
		base, suffix := platformBase(n)
		return suffix == "default" && specific[base]
	})
}

// platformBase splits `term_nix.c.v` into `term` and `nix`.
func platformBase(name string) (base, suffix string) {
	s := strings.TrimSuffix(strings.TrimSuffix(name, ".v"), ".c")
	if b, ok := strings.CutSuffix(s, "_default"); ok {
		return b, "default"
	}
	for _, e := range systems {
		if b, ok := strings.CutSuffix(s, e.text); ok {
			return b, e.name
		}
	}
	return s, ""
}

// For returns a platform that compiles the named file, t itself when it does.
// It is what lets `net_linux.c.v` be analyzed while working on Windows.
func (t Target) For(name string) Target {
	name = strings.Replace(name, "_test.", ".", 1) // the test of net_linux.c.v is for Linux too
	if d, absent := define(name); d != "" && !absent {
		t.Define = d
	}
	if t.fits(name) {
		return t
	}
	for _, os := range append([]string{t.OS, "linux", "macos", "windows", "android", "termux", "ios", "solaris",
		"qnx", "haiku", "serenity", "vinix", "wasm32_emscripten"}, bsds...) {
		if c := (Target{os, t.Arch, t.Define}); c.fits(name) {
			return c
		}
		for _, arch := range []string{"amd64", "arm64", "i386", "arm32", "rv64", "rv32", "ppc64le", "ppc64", "ppc",
			"s390x", "loongarch64", "mips64le", "mips64", "sparc64", "wasm32"} {
			if c := (Target{os, arch, t.Define}); c.fits(name) {
				return c
			}
		}
	}
	return t
}

// Truth is the value of a compile-time condition.
type Truth int8

const (
	Maybe Truth = iota // depends on flags the server does not know
	Yes
	No
)

func truth(b bool) Truth {
	if b {
		return Yes
	}
	return No
}

// Flag evaluates a bare name of a `$if` condition.
func (t Target) Flag(name string) Truth {
	switch name {
	case "windows", "linux", "macos", "darwin", "mac", "android", "termux", "ios", "freebsd", "openbsd", "netbsd",
		"dragonfly", "solaris", "qnx", "haiku", "serenity", "vinix", "wasm32_emscripten":
		if name == "mac" {
			name = "macos"
		}
		return truth(osSuffixes[name](t.OS))
	case "bsd":
		return truth(osSuffixes["bsd"](t.OS))
	case "x64":
		return truth(!slices.Contains([]string{"i386", "arm32", "rv32", "ppc", "wasm32"}, t.Arch))
	case "x32":
		return truth(slices.Contains([]string{"i386", "arm32", "rv32", "ppc", "wasm32"}, t.Arch))
	case "js", "js_node", "js_browser", "js_freestanding", "wasm", "native", "freestanding":
		return No
	}
	if arch, ok := archAliases[name]; ok {
		return truth(arch == t.Arch)
	}
	return Maybe
}

// Defined evaluates `$if name ?`.
func (t Target) Defined(name string) Truth {
	if name == t.Define {
		return Yes
	}
	return Maybe
}
