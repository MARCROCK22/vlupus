package main

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

const (
	// looked is what the server says of the names that the compiler of V has in its code.
	looked = "the compiler of V looks for"
	// goes is what it says of those that have to be like another one.
	goes = " goes with the one of "
)

// probes are the programs that show whether V needs a name. They use what the compiler
// knows of its library: strings, arrays, maps, channels, errors, times, databases, JSON.
var probes = []string{
	"vlib/builtin/array_test.v", "vlib/builtin/map_test.v", "vlib/builtin/string_test.v", "vlib/time/time_test.v",
	"vlib/sync/channel_select_test.v", "vlib/v/tests/shared_str_inp_test.v", "vlib/v/tests/options/concat_option_test.v",
	"vlib/json2/tests/json2_tests/encoder_test.v", "vlib/orm/orm_func_test.v", "vlib/veb/tests/bind_json_renamed_test.v",
}

// needed changes the names that the server does not, because of the compiler, one at a
// time. The compiler has to have them, and V should fail without them. Of those that go
// with the same name, one is enough.
func (j *renames) needed() error {
	var list []*symbol
	for _, x := range j.with {
		list = append(list, x)
	}
	lib := filepath.Join(j.c.root, "vlib")
	var files []string
	for _, f := range j.c.all {
		if project.Within(f, lib) {
			files = append(files, f)
		}
	}
	j.c.over(files, func(path string) {
		in := j.s.Check(path)
		if in == nil {
			return
		}
		for u := range in.All() {
			if !u.Def || u.Obj == nil || u.Obj.Kind == sema.VarObj || u.Obj.Kind == sema.ParamObj || !j.c.mine(j.c.rel(path)+fmt.Sprint(u.Span.P)) {
				continue
			}
			if _, _, err := ide.Renameable(context.Background(), j.s, j.roots, path, u.Span.Pos()); err == nil || !strings.HasPrefix(err.Error(), looked) {
				continue
			}
			if x := j.declared(u.Obj); x != nil {
				j.mu.Lock()
				list = append(list, x)
				j.mu.Unlock()
			}
		}
	})
	t := &newNames{renames: j, changes: map[string][]swap{}, named: map[string]*symbol{}}
	work := make(chan *symbol, len(list))
	for _, x := range list {
		what := "names that the compiler has"
		if !strings.HasPrefix(x.why.Error(), looked) {
			what = "names that go with one that has to stay"
		} else if !t.has(x) {
			j.r.bad("name that the compiler does not have", j.place(x.at), "`%s`: %v", x.obj.Name, x.why)
			continue
		}
		if !j.here(x) {
			j.r.skip(what+", in code for other platforms", 1, j.place(x.at)+" "+x.why.Error())
			continue
		}
		for _, p := range x.refs {
			rel := j.c.rel(j.path(p))
			t.changes[rel] = append(t.changes[rel], swap{int32(p.at()), int32(p.at() + len(j.written(p))), x, false})
		}
		work <- x
	}
	close(work)
	w := &tree{newNames: t, dir: j.c.root + "-need"}
	ended, out := w.tested(j.c.root, probes, 6*time.Minute)
	for _, rel := range probes {
		if ended[rel] != "OK" {
			return errors.New("V does not pass its own test " + rel + ": " + whyFailed(out))
		}
	}
	fail := make([]error, runtime.NumCPU())
	var wg sync.WaitGroup
	for i := range fail {
		wg.Go(func() { fail[i] = t.need(fmt.Sprint(j.c.root, "-need-", i), work) })
	}
	wg.Wait()
	return errors.Join(fail...)
}

// here reports whether V builds the declaration of x for this machine.
func (j *renames) here(x *symbol) bool {
	dir, file := filepath.Split(j.path(x.at))
	mod := x.obj.Unit.Module
	if mod != "main" && filepath.Base(dir) != mod[strings.LastIndex(mod, ".")+1:] || j.use(x.at) == nil {
		return false
	}
	var names []string
	list, _ := os.ReadDir(dir)
	for _, e := range list {
		names = append(names, e.Name())
	}
	return project.IsTest(file) || slices.Contains(j.s.Config.Target.Sources(names), file)
}

// need tells which of some names V needs, each one in turn.
func (t *newNames) need(dir string, work <-chan *symbol) error {
	w := &tree{newNames: t, dir: dir, have: map[string]uint64{}, left: map[*symbol]omitted{}}
	if err := w.copy(); err != nil {
		return err
	}
	for x := range work {
		var files []string
		for _, p := range x.refs {
			files = append(files, t.c.rel(t.path(p)))
		}
		if err := w.set(files, func(ch swap) bool { return ch.x == x }); err != nil {
			return err
		}
		what := "names that the compiler has, without which "
		if !strings.HasPrefix(x.why.Error(), looked) {
			what = "names that go with one that has to stay, without which "
		}
		if kind := kindNames[x.obj.Kind]; w.fails(x) {
			t.r.ok(what+"a test fails: "+kind, 1)
		} else {
			t.r.skip(what+"some tests pass: "+kind, 1, t.place(x.at)+" "+x.why.Error())
		}
		if err := w.set(files, func(swap) bool { return false }); err != nil {
			return err
		}
	}
	return nil
}

// fails reports whether some test does not pass without the name of x: the first ones that
// have it, those of its folder, and the probes.
func (t *tree) fails(x *symbol) bool {
	var tests []string
	for _, p := range x.refs {
		tests = append(tests, t.path(p))
	}
	near, _ := filepath.Glob(filepath.Join(filepath.Dir(t.path(x.at)), "*_test.v"))
	tests = slices.DeleteFunc(append(tests, near...), func(path string) bool {
		return !strings.HasSuffix(path, "_test.v") || starts.MatchString(t.s.File(path).Text())
	})
	for i, path := range tests {
		tests[i] = t.c.rel(path)
	}
	slices.Sort(tests)
	tests = slices.Compact(tests)
	for _, rel := range append(tests[:min(4, len(tests))], probes...) {
		if ended, _ := t.tested(t.dir, []string{rel}, 2*time.Minute); ended[rel] == "FAIL" {
			if was, _ := t.tested(t.c.root, []string{rel}, 2*time.Minute); was[rel] == "OK" {
				return true
			}
		}
	}
	return false
}

// has looks for a name in the file of the compiler that the server says.
func (t *newNames) has(x *symbol) bool {
	_, where, _ := strings.Cut(x.why.Error(), ", in ")
	name, _, _ := strings.Cut(where, ":")
	word := regexp.MustCompile(`['"._]` + regexp.QuoteMeta(x.obj.Name) + `(\b|_T_)`)
	return slices.ContainsFunc(t.c.all, func(f string) bool {
		return filepath.Base(f) == name && strings.HasPrefix(t.c.rel(f), "vlib/v/") && word.MatchString(t.s.File(f).Text())
	})
}
