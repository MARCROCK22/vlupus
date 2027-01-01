// Package project answers which files make up a V module and which directory an
// import names, following the rules of the V compiler (vlib/v/pref and
// vlib/v/driver).
package project

import (
	"cmp"
	"iter"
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
	// Builtin tells that it is for the files of builtin, for which V sets a flag by itself.
	Builtin bool
	// Backend is js or wasm, whose files are read in the place of those for C, or "" for C.
	Backend string
	// usual tells that there is no other flag.
	usual bool
}

// Usual returns the platform without the flags that nobody asked for, of which t says that
// they may be there.
func (t Target) Usual() Target {
	t.usual = true
	return t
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

// Define returns the flag a file name asks for, and whether it asks for its
// absence.
func Define(name string) (flag string, absent bool) {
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

// Fits reports whether the platform parts of a file name accept t.
func (t Target) Fits(name string) bool {
	if strings.Contains(name, "_d_") || strings.Contains(name, "_notd_") {
		return true // what follows names a compile-time define
	}
	// Each part ends at a dot, and names such as x86_64 have an underscore inside.
	for dot := range len(name) {
		if name[dot] != '.' {
			continue
		}
		for i := range dot {
			if name[i] != '_' && name[i] != '.' {
				continue
			}
			part := name[i+1 : dot]
			if ok := osSuffixes[part]; ok != nil && name[i] == '_' && !ok(t.OS) &&
				!(part == "termux" && strings.Contains(name, "_android_outside_termux.")) {
				return false
			}
			if arch := archAliases[part]; arch != "" && arch != t.Arch {
				return false
			}
		}
	}
	return true
}

// ofBuiltin is the flag that V sets by itself for builtin, and only there.
const ofBuiltin = "v3_backend"

// HasBackend reports whether the files of a folder are those of builtin, with some for that
// flag.
func HasBackend(names []string) bool { return slices.Contains(names, "map_d_"+ofBuiltin+".v") }

// IsTest reports whether the file name is that of a test.
func IsTest(name string) bool { return strings.Contains(name, "_test.") }

// Sources returns the names that V compiles for t when it builds the module that
// holds them, tests excluded.
func (t Target) Sources(names []string) []string {
	var out []string
	// The files of builtin that say so are for the backend that V has, and one of them is
	// there instead of map.v.
	own := HasBackend(names)
	var specific map[string]bool // bases that have a file for this very platform
	general := false             // there are files for the other platforms
	for _, n := range names {
		if !strings.HasSuffix(n, ".v") || IsTest(n) || !t.speaks(n) || !t.Fits(n) {
			continue
		}
		if own && n == "map.v" {
			continue
		}
		if d, absent := Define(n); d != "" && (d == t.Define || t.collects(d) || own && d == ofBuiltin) == absent {
			continue
		}
		switch base, suffix := platformBase(n); suffix {
		case "":
		case "default":
			general = true
		default:
			if specific == nil {
				specific = map[string]bool{}
			}
			specific[base] = true
		}
		out = append(out, n)
	}
	if !general || specific == nil {
		return out
	}
	return slices.DeleteFunc(out, func(n string) bool {
		base, suffix := platformBase(n)
		return suffix == "default" && specific[base]
	})
}

// Builds reports whether Sources returns something.
func (t Target) Builds(names []string) bool {
	for _, n := range names { // most have a file whose name does not say anything, and is for all
		if base, ok := strings.CutSuffix(n, ".v"); ok && base != "map" && strings.IndexByte(base, '_') < 0 && strings.IndexByte(base, '.') < 0 {
			return true
		}
	}
	return len(t.Sources(names)) > 0
}

// backend returns what a file name says that its code is for: c, js, wasm or "" for any.
func backend(name string) string {
	name = strings.TrimSuffix(name, ".v")
	if dot := strings.LastIndexByte(name, '.'); dot >= 0 {
		switch b := name[dot+1:]; b {
		case "c", "js", "wasm":
			return b
		}
	}
	return ""
}

func (t Target) speaks(name string) bool {
	b := backend(name)
	return b == "" || b == cmp.Or(t.Backend, "c")
}

// collector has the flags of the garbage collector that programs have if they do not say
// another thing.
var collector = map[string]bool{"gcboehm": true, "gcboehm_full": true, "gcboehm_opt": true}

// OtherCollector is the flag of the one that V has instead of that one with -gc vgc.
const OtherCollector = "vgc"

// collects reports whether flag is one of the collector that programs for t have. V takes it away
// to look for races.
func (t Target) collects(flag string) bool {
	return collector[flag] && t.Define != OtherCollector && t.Define != "race"
}

// platformBase splits `term_nix.c.v` into `term` and `nix`.
func platformBase(name string) (base, suffix string) {
	s := strings.TrimSuffix(strings.TrimSuffix(name, ".v"), ".c")
	if b, ok := strings.CutSuffix(s, "_default"); ok {
		return b, "default"
	}
	for i := range len(s) { // android_outside_termux comes before termux
		if s[i] == '_' && osSuffixes[s[i+1:]] != nil {
			return s[:i], s[i+1:]
		}
	}
	return s, ""
}

// For returns a platform that compiles the named file, t itself when it does.
// It is what lets `net_linux.c.v` be analyzed while working on Windows. beside are the files
// of its folder: net_default.c.v is for the platforms that have none of their own.
func (t Target) For(name string, beside ...string) Target {
	name = strings.Replace(name, "_test.", ".", 1) // the test of net_linux.c.v is for Linux too
	if d, absent := Define(name); d != "" && !absent && d != ofBuiltin {
		t.Define = d
	}
	if !t.speaks(name) {
		t.Backend = backend(name)
	}
	base, suffix := platformBase(name)
	compiles := func(t Target) bool {
		return t.Fits(name) && !(suffix == "default" && slices.ContainsFunc(beside, func(n string) bool {
			b, s := platformBase(n)
			return b == base && s != "" && s != "default" && t.Fits(n)
		}))
	}
	if compiles(t) {
		return t
	}
	for c := range t.Others() {
		if compiles(c) {
			return c
		}
	}
	return t
}

// implied has the options of V that set a flag with their name.
var implied = map[string]bool{"-autofree": true, "-ownership": true, "-prealloc": true}

const vflags = "// vtest vflags:"

// AsksFlags reports whether With may return another target for a text.
func AsksFlags(text string) bool { return strings.Contains(text, vflags) }

// With returns the target of a test that asks for a flag: `// vtest vflags: -d name`, or an
// option that sets one. As in V, that can be anywhere as long as it begins a line, and the
// last one counts.
func (t Target) With(text string) Target {
	last := -1 // looked for forwards, which takes much less time than strings.LastIndex
	for at := 0; ; at += len(vflags) {
		i := strings.Index(text[at:], vflags)
		if i < 0 {
			break
		}
		if at += i; at == 0 || text[at-1] == '\n' {
			last = at + len(vflags)
		}
	}
	if last < 0 {
		return t
	}
	line, _, _ := strings.Cut(text[last:], "\n")
	t.Define = ""
	other := ""
	for f := strings.Fields(line); len(f) > 0; f = f[1:] {
		switch {
		case (f[0] == "-d" || f[0] == "-define") && len(f) > 1:
			t.Define, _, _ = strings.Cut(f[1], "=")
		case implied[f[0]]:
			other = f[0][1:]
		case f[0] == "-gc" && len(f) > 1 && f[1] == "vgc": // the others are for the usual collector, or none
			other = f[1]
		}
	}
	t.Define = cmp.Or(t.Define, other)
	return t
}

// Others goes over the platforms there are, the nearest to t first, and then that of the
// programs without a system.
func (t Target) Others() iter.Seq[Target] {
	return func(yield func(Target) bool) {
		for _, os := range append([]string{t.OS, "linux", "macos", "windows", "android", "termux", "ios", "solaris",
			"qnx", "haiku", "serenity", "vinix", "wasm32_emscripten"}, bsds...) {
			for _, arch := range []string{t.Arch, "amd64", "arm64", "i386", "arm32", "rv64", "rv32", "ppc64le", "ppc64", "ppc",
				"s390x", "loongarch64", "mips64le", "mips64", "sparc64", "wasm32"} {
				if !yield(Target{OS: os, Arch: arch, Define: t.Define, Backend: t.Backend}) {
					return
				}
			}
		}
		yield(Target{OS: t.OS, Arch: t.Arch, Define: "freestanding", Backend: t.Backend})
	}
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

// flags are the names that a `$if` asks the compiler about even where a constant has one.
var flags = strings.Fields(`macos darwin mac ios linux windows freebsd openbsd netbsd dragonfly android termux
	solaris wasm32_emscripten posix unix bsd x64 x32 amd64 i386 x86 arm64 aarch64 arm32 rv32 riscv32 rv64 riscv64
	s390x ppc ppc64 ppc64le loongarch64 sparc64 wasm32 little_endian big_endian debug test native tinyc gcc clang
	mingw msvc cplusplus no_backtrace gcboehm gcboehm_opt prealloc autofree no_bounds_checking freestanding nofloat
	threads builtin_write_buf_to_fd_should_use_c_write`)

// IsFlag reports whether a bare name is a flag in every `$if`.
func IsFlag(name string) bool { return slices.Contains(flags, name) }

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
	case "little_endian", "big_endian":
		return truth(slices.Contains([]string{"ppc", "ppc64", "s390x", "sparc64"}, t.Arch) == (name == "big_endian"))
	case "freestanding":
		return truth(t.Define == name) // for a file that is only for that
	case "native":
		if t.Define != "freestanding" {
			return No
		}
		return Maybe
	case "js", "wasm":
		return truth(t.Backend == name)
	case "js_node", "js_browser", "js_freestanding":
		if t.Backend == "js" {
			return Maybe
		}
		return No
	case "msvc", "mingw":
		if t.OS != "windows" {
			return No
		}
		return Maybe
	}
	if arch, ok := archAliases[name]; ok {
		return truth(arch == t.Arch)
	}
	return Maybe
}

// Defined evaluates `$if name ?`.
func (t Target) Defined(name string) Truth {
	switch {
	case name == t.Define || t.Builtin && name == ofBuiltin:
		return Yes
	case t.usual:
		return truth(t.collects(name))
	}
	return Maybe
}

// known are the names that V knows without a flag, apart from those of systems and architectures.
var known = strings.Fields(`hpux gnu mach plan9 js js_node js_browser js_freestanding interpreter es5 prod glibc apk syscalls
	profile fast_math wasm32_wasi`)

// Knows reports whether V knows a bare name of a `$if`, for any platform.
func Knows(name string) bool {
	return IsFlag(name) || archAliases[name] != "" || osSuffixes[name] != nil || slices.Contains(known, name)
}
