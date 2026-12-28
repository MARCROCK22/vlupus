package project

import (
	"maps"
	"slices"
	"strings"
	"testing"
)

// TestFits compares fits with its definition: a platform between an underscore, or a
// dot, and a dot.
func TestFits(t *testing.T) {
	want := func(t Target, name string) bool {
		if strings.Contains(name, "_d_") || strings.Contains(name, "_notd_") {
			return true
		}
		for suffix, ok := range osSuffixes {
			if strings.Contains(name, "_"+suffix+".") && !ok(t.OS) &&
				!(suffix == "termux" && strings.Contains(name, "_android_outside_termux.")) {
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
	parts := append(slices.Collect(maps.Keys(osSuffixes)), slices.Collect(maps.Keys(archAliases))...)
	parts = append(parts, "", "c", "js", "test", "d_trace", "notd_trace", "default")
	for _, target := range []Target{{OS: "linux", Arch: "amd64"}, {OS: "windows", Arch: "arm64"}, {OS: "android", Arch: "i386"}, {OS: "termux", Arch: "rv64"}, {OS: "macos", Arch: "wasm32"}, {}} {
		for _, a := range parts {
			for _, b := range parts {
				for _, name := range []string{"x_" + a + ".v", "x_" + a + "_" + b + ".c.v", "x_" + a + "." + b + ".v", a + "." + b + ".v", a + b + ".v"} {
					if got := target.fits(name); got != want(target, name) {
						t.Errorf("%v fits %s: got %v", target, name, got)
					}
				}
			}
		}
	}
}
