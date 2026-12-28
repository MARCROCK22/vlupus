package cache

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

func TestModulesNamed(t *testing.T) {
	dir := vtest.Write(t, `
-- v.mod --
Module {}
-- main.v --
module main
-- json/json.v --
module json
-- a/json/json.v --
module json
-- b/json2/json.v --
module json2
-- b/js/js.v --
module js
-- zebra/zebra.v --
module zebra
`)
	s := New(vtest.Config())
	all := s.Modules(dir)
	if !slices.ContainsFunc(all, func(m project.Module) bool { return m.Dir == filepath.Join(dir, "a", "json") }) {
		t.Fatalf("modules: %v", all)
	}
	for _, prefix := range []string{"", "j", "js", "json", "json2", "json3", "o", "zebra", "zz", "J"} {
		var want []project.Module
		for _, m := range all {
			if strings.HasPrefix(m.Path[strings.LastIndexByte(m.Path, '.')+1:], prefix) {
				want = append(want, m)
			}
		}
		slices.SortStableFunc(want, func(a, b project.Module) int { return strings.Compare(a.Name(), b.Name()) })
		if got := s.ModulesNamed(dir, prefix); !slices.Equal(got, want) {
			t.Errorf("%q: got %v, want %v", prefix, got, want)
		}
	}
}
