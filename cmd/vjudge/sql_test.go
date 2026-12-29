package main

import "testing"

func TestRefusal(t *testing.T) {
	for said, want := range map[string]string{
		"a.v:3:1: warning: unused\na.v:4:1: error: no `x`\n    2 | y\n":                  "no `x`",
		"type checker found 1 error(s):\nunsupported dynamic SQL field `namezz`\nmore\n": "unsupported dynamic SQL field `namezz`",
		"type checker found 1 error(s):\n\n  unsupported dynamic SQL field `namezz`\n":   "unsupported dynamic SQL field `namezz`",
		"a.v:3:1: warning: unused\n": "",
		"":                           "",
	} {
		if got := refusal(said); got != want {
			t.Errorf("refusal(%q) = %q, want %q", said, got, want)
		}
	}
}
