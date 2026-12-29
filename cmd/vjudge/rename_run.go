package main

import (
	"context"
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

var (
	// starts finds the tests that start other programs, mostly V itself. These do not have
	// the new names, and take long.
	starts = regexp.MustCompile(`@VEXE|\bos\.(execute|exec|system|new_process|execvp|execute_opt|execute_or_\w+)\(|\bcmdexec\.`)
	// reads finds the tests that look for some lines in the code of V, which has the new names.
	reads   = regexp.MustCompile(`(?s)@(DIR|FILE|VMODROOT|VEXEROOT)\b.*\bread_(file|lines)\(.*\.v['"]|\bread_(file|lines)\(.*@(DIR|FILE|VMODROOT|VEXEROOT)\b.*\.v['"]`)
	opened  = regexp.MustCompile(`\bread_(?:file|lines)\([^{}]{0,200}?(\w+\.v)['"]`)
	results = regexp.MustCompile(`(?m)^\s*(OK|SKIP|FAIL)\b.*?(\S+\.v)\s*$`)
	// spoken finds the words of a text, apart from the letters of an escape as in \n. JSON may
	// have any letter as \u0061.
	spoken  = regexp.MustCompile(`(?:\\+u[0-9a-fA-F]{4}|\w)+|\\.`)
	escaped = regexp.MustCompile(`\\+u([0-9a-fA-F]{4})`)
	inJSON  = regexp.MustCompile(`"(\w+)"`)
)

// run has V run the tests that it accepts with the new names. They have to pass if they do
// as they were.
func (t *newNames) run(trees []*tree) error {
	tests := slices.DeleteFunc(slices.Sorted(slices.Values(t.tests)), func(rel string) bool {
		other := starts.MatchString(t.s.File(filepath.Join(t.c.root, rel)).Text())
		if other {
			t.r.skip("tests that start other programs, which are not run", 1)
		}
		return other
	})
	if len(tests) == 0 {
		return nil
	}
	fail := make([]error, len(trees))
	each := func(do func(w *tree) error) error {
		var wg sync.WaitGroup
		for i, w := range trees {
			wg.Go(func() { fail[i] = do(w) })
		}
		wg.Wait()
		for _, err := range fail {
			if err != nil {
				return err
			}
		}
		return nil
	}
	if err := each(func(w *tree) error {
		if err := w.learn(); err != nil {
			return err
		}
		return w.set(w.changed(), w.sound)
	}); err != nil {
		return err
	}
	failed := make(chan string, len(tests))
	by := map[string][]string{}
	for _, rel := range tests {
		v := vFor(built{t.flags(rel), []string{rel}})
		by[v] = append(by[v], rel)
	}
	for _, v := range slices.Sorted(maps.Keys(by)) {
		for some := range slices.Chunk(by[v], 48) {
			now, _ := trees[0].tested(trees[0].dir, some, 6*time.Minute)
			for _, rel := range some {
				switch now[rel] {
				case "OK":
					t.r.ok("tests that pass with the new names", 1)
				case "SKIP":
					t.r.skip("tests that V does not run on this machine", 1, rel)
				default:
					failed <- rel
				}
			}
		}
	}
	close(failed)
	t.until = time.Now().Add(searching)
	return each(func(w *tree) error {
		for rel := range failed {
			if err := w.examine(rel); err != nil {
				return err
			}
		}
		return nil
	})
}

// tested runs tests of a copy of the code, for which V needs the same compiler, and tells how
// each one ended, by its name there.
func (t *tree) tested(root string, tests []string, limit time.Duration) (ended map[string]string, out string) {
	ctx, cancel := context.WithTimeout(context.Background(), limit)
	defer cancel()
	args := []string{"test"}
	for _, rel := range tests {
		args = append(args, filepath.Join(root, rel))
	}
	cmd := exec.CommandContext(ctx, filepath.Join(t.c.root, "v_test"), args...)
	cmd.Dir = root
	cmd.WaitDelay = 10 * time.Second // what a test leaves running has the output open
	v := filepath.Join(t.c.root, vFor(built{t.flags(tests[0]), tests}))
	cmd.Env = append(os.Environ(), "VEXE="+v, "VCHILD=true", "VMODULES="+t.dir+".modules", "VTMP="+t.dir+".tmp",
		"VTEST_HIDE_OK=0", "VTEST_HIDE_SKIP=0", "VTEST_FAIL_FLAKY=1",
		"GITHUB_ACTIONS=false") // where it leaves out the tests of the ownership
	b, _ := cmd.CombinedOutput()
	out = colors.ReplaceAllString(string(b), "")
	ended = map[string]string{}
	for _, m := range results.FindAllStringSubmatch(out, -1) {
		rel := strings.TrimPrefix(strings.TrimPrefix(m[2], root+"/"), "./")
		if ended[rel] != "FAIL" {
			ended[rel] = m[1]
		}
	}
	return ended, out
}

// examine finds out why a test fails with the new names. It may have an old name in a text,
// as the JSON that it reads or how it expects a struct to be printed. It passes when all
// that has that name gets the same new one, and the texts too.
func (t *tree) examine(rel string) (err error) {
	p := built{t.flags(rel), []string{rel}}
	if err := t.learn(); err != nil { // another test may have the same to blame
		return err
	}
	if now, _ := t.tested(t.dir, p.of, 2*time.Minute); now[rel] == "OK" {
		t.r.ok("tests that pass with the new names, at the second time", 1)
		return nil
	}
	began := time.Now()
	if was, _ := t.tested(t.c.root, p.of, 3*time.Minute); was[rel] != "OK" {
		t.r.skip("tests that fail as they are", 1, rel)
		return nil
	}
	limit := 30*time.Second + 4*time.Since(began) // with a new name it may never end
	_, _, files := t.check(t.dir, p)
	files = slices.Concat(files, t.pages, t.data(rel))
	defer func() {
		t.same, t.texts = nil, nil
		if e := t.set(files, t.sound); err == nil {
			err = e
		}
	}()
	out := ""
	try := func(on func(swap) bool) bool {
		if err == nil {
			err = t.set(files, on)
		}
		var ended map[string]string
		ended, out = t.tested(t.dir, p.of, limit)
		return ended[rel] == "OK"
	}
	if try(t.sound) { // it may only have needed more time
		t.r.ok("tests that pass with the new names, at the second time", 1)
		return err
	}
	for _, in := range [][]string{p.of, files} {
		for _, sure := range []bool{true, false} {
			if t.rewrite(rel, files, in, sure); try(t.sound) {
				t.r.ok("tests that pass with the new names in the texts too", 1)
				return err
			}
		}
	}
	// It may also be the name of a file or a word of SQL there, and not that of the code.
	inTexts := t.same
	t.same, t.texts = nil, nil
	left, first := map[*symbol]omitted{}, map[*symbol]string{}
	on := func(ch swap) bool {
		l := left[ch.x]
		return t.sound(ch) && inTexts[ch.x.obj.Name] == nil && (l == untouched || l == doubts && !ch.doubt)
	}
	if len(inTexts) > 0 && try(on) {
		t.r.skip("tests that only pass if the names in their texts stay", 1, rel)
		return err
	}
	if t.readsCode(rel, files) {
		t.r.skip("tests that look for some lines in the code of V", 1, rel)
		return err
	}
	var next []*symbol
	alone := map[*symbol]bool{} // those that it has tried by themselves
	for err == nil && time.Now().Before(t.until) {
		said := whyFailed(out)
		var x *symbol
		if len(next) > 0 {
			x, next = next[0], next[1:]
		} else if x = t.shown(out, files, alone, func(x *symbol) bool { return try(func(ch swap) bool { return ch.x == x && on(ch) }) }); x != nil {
			said = whyFailed(out)
		} else {
			x = t.search(files, on, func(on func(swap) bool) bool {
				ok := try(on)
				if !ok { // the last time is with x and without what comes after
					said = whyFailed(out)
				}
				return ok
			})
		}
		inCode := x != nil && t.same[x.obj.Name] == nil && t.inTexts(x, files)
		switch {
		case inCode && try(func(ch swap) bool { return t.first(ch.x) == x && t.sound(ch) }):
			t.r.ok("tests that pass when all that has that name in the program changes, also in texts: "+kindNames[x.obj.Kind], 1)
		case x == nil && time.Now().After(t.until):
			continue
		case x == nil && try(on): // it may be one that does not always pass
			t.r.ok("tests that pass with the new names, at the second time", 1)
			return err
		case x == nil:
			t.r.bad("test that fails with no name to blame", rel+":1:1", "%s", said)
			return err
		case left[x] == untouched && len(x.doubts) > 0:
			left[x], first[x] = doubts, said
		case left[x] == doubts && t.some(x, try):
			left[x] = all
			t.r.ok("names that only have to change in some of the places where the server tells to look", 1)
		default:
			if left[x] = all; inCode {
				said = "with the name in the texts too, " + whyFailed(out)
			}
			if first[x] != "" { // now it may only be that what the server tells to look at has the old name
				said = first[x]
			}
			if !t.breaks(x, all) {
				break
			}
			t.r.bad("test that a new name for a "+kindNames[x.obj.Kind]+" breaks", rel+":1:1", "`%s` of %s, now %s: %s", x.obj.Name, t.place(x.at), t.new(x), said)
			for _, y := range t.siblings(x, left, files) {
				if !alone[y] && !try(func(ch swap) bool { return ch.x == y && on(ch) }) {
					next, first[y] = append(next, y), whyFailed(out)
				}
				alone[y] = true
			}
		}
		if len(next) > 0 || !try(on) {
			continue
		}
		if len(left) > 0 {
			t.r.ok("tests that pass without some of the new names", 1)
		}
		for x, l := range left {
			t.breaks(x, l)
		}
		return err
	}
	if err == nil {
		t.r.bad("test that nobody looked into", rel+":1:1", "%s", whyFailed(out))
	}
	return err
}

// readsCode reports whether a test looks for some lines in the code of V, or in one of the files
// of its own program.
func (t *tree) readsCode(rel string, files []string) bool {
	text := t.s.File(filepath.Join(t.c.root, rel)).Text()
	return reads.MatchString(text) || slices.ContainsFunc(opened.FindAllStringSubmatch(text, -1), func(m []string) bool {
		return slices.ContainsFunc(files, func(f string) bool { return filepath.Base(f) == m[1] })
	})
}

// shown returns a symbol that breaks a test by itself and whose name is in what the test says,
// the new one or the old one as a text, for that is quicker than to search. The ones in passed
// do not.
func (t *tree) shown(out string, files []string, passed map[*symbol]bool, passes func(*symbol) bool) *symbol {
	var list []*symbol
	for _, name := range newOnes.FindAllString(out, -1) {
		if x := t.named[name]; x != nil {
			list = append(list, x)
		}
	}
	for _, m := range inJSON.FindAllStringSubmatch(whyFailed(out), -1) {
		for _, f := range files {
			for _, ch := range t.changes[f] {
				if ch.x.obj.Name == m[1] && ch.x.obj.Kind == sema.FieldObj && t.sound(ch) {
					list = append(list, ch.x)
				}
			}
		}
	}
	tried := 0
	for _, x := range list {
		if passed[x] || tried == 8 {
			continue
		}
		if tried++; !passes(x) {
			return x
		}
		passed[x] = true
	}
	return nil
}

// siblings returns the other fields or values of the type of x, if x is not the first one that
// breaks a test: then most of them do, and it is quicker to try each one than to search.
func (t *tree) siblings(x *symbol, left map[*symbol]omitted, files []string) (list []*symbol) {
	with := func(y *symbol) bool { return y != x && x.obj.Owner != nil && x.obj.Owner.Same(y.obj.Owner) }
	if !slices.ContainsFunc(slices.Collect(maps.Keys(left)), func(y *symbol) bool { return with(y) && left[y] == all }) {
		return nil
	}
	for _, f := range files {
		for _, ch := range t.changes[f] {
			if with(ch.x) && left[ch.x] == untouched && t.sound(ch) && !slices.Contains(list, ch.x) {
				list = append(list, ch.x)
			}
		}
	}
	return list
}

// some reports whether a test passes with the new name of a symbol when one of the places where
// the server tells to look stays as it was, or when only that one changes.
func (t *tree) some(x *symbol, try func(func(swap) bool) bool) bool {
	if len(x.doubts) > 12 {
		return false
	}
	return slices.ContainsFunc(x.doubts, func(p point) bool {
		one := func(change bool) bool {
			return try(func(ch swap) bool { return ch.x == x && (!ch.doubt || (int(ch.at) == p.at()) == change) })
		}
		return one(false) || one(true)
	})
}

// breaks has the other workers do without some changes of a symbol. It is false if they know.
func (t *newNames) breaks(x *symbol, left omitted) bool {
	t.mu.Lock()
	defer t.mu.Unlock()
	if slices.ContainsFunc(t.broken, func(o broken) bool { return o.x == x && o.left >= left }) {
		return false
	}
	t.broken = append(t.broken, broken{x, left})
	return true
}

// first returns the symbol that others change with, for they share a name with a text.
func (t *tree) first(x *symbol) *symbol {
	if y := t.same[x.obj.Name]; y != nil && len(x.name) > 1 {
		return y
	}
	return x
}

// new returns the name that a symbol gets.
func (t *tree) new(x *symbol) string { return t.first(x).name }

// rewrite looks for the names that a test has in its texts, for all that has one of them to
// get the same new one, also in the texts of some files. A name is surely one where the
// text looks like JSON, like an address or like a value that V prints.
func (t *tree) rewrite(rel string, files, in []string, sure bool) {
	old := map[string]*symbol{}
	for _, f := range files {
		for _, ch := range t.changes[f] {
			switch ch.x.obj.Kind {
			case sema.VarObj, sema.ParamObj, sema.LabelObj, sema.ModuleObj, sema.TypeParamObj:
			default:
				if old[ch.x.obj.Name] == nil && t.sound(ch) {
					old[ch.x.obj.Name] = ch.x
				}
			}
		}
	}
	for _, x := range slices.Collect(maps.Values(old)) {
		if low := table(x); low != "" && old[low] == nil {
			old[low] = x
		}
	}
	t.same, t.texts = map[string]*symbol{}, map[string][]swap{}
	t.said(rel, sure, func(_, _ int, word string) {
		if old[word] != nil {
			t.same[word] = old[word]
		}
	})
	for _, f := range in {
		t.said(f, sure, func(at, end int, word string) {
			if x := t.same[word]; x != nil {
				t.texts[f] = append(t.texts[f], swap{int32(at), int32(end), x, false})
			}
		})
	}
}

// inTexts has the texts of some files changed with a symbol, where they are its name, as in
// a comparison with what V prints of an enum. All that has that name changes with it, for a
// text may be the key of several structs in JSON. So does what else the server tells to look for
// in the same places: x.name() in generic code is the method of several types, and this part
// may only use one of them. It reports whether there is any.
func (t *tree) inTexts(x *symbol, files []string) (found bool) {
	if t.same == nil {
		t.same, t.texts = map[string]*symbol{}, map[string][]swap{}
	}
	for _, f := range files {
		t.said(f, true, func(at, end int, word string) {
			if word == x.obj.Name || word == table(x) {
				t.same[word], found = x, true
				t.texts[f] = append(t.texts[f], swap{int32(at), int32(end), x, false})
			}
		})
		if len(x.doubts) == 0 {
			continue
		}
		t.s.Uses(filepath.Join(t.c.root, f), x.obj.Name, func(n *cache.Names) {
			for _, u := range n.Uses {
				if !u.Def || u.Obj == nil || u.Obj.Name != x.obj.Name {
					continue
				}
				if y := t.declared(u.Obj); y != nil && y != x && y.why == nil && slices.ContainsFunc(y.doubts, x.doubts.has) {
					t.same[x.obj.Name], found = x, true
					for _, p := range y.edits {
						rel := t.c.rel(t.path(p))
						t.texts[rel] = append(t.texts[rel], swap{int32(p.at()), int32(p.at() + len(t.written(p))), x, false})
					}
				}
			}
		})
	}
	return found
}

// table returns the name that the ORM gives to the table of a struct, "" if x is something else.
func table(x *symbol) string {
	if x.obj.Kind != sema.StructObj {
		return ""
	}
	return strings.ToLower(x.obj.Name)
}

// data lists the JSON files that a test may read: those of its project, or else those of the
// testdata beside it.
func (t *newNames) data(rel string) (list []string) {
	root := filepath.Join(filepath.Dir(rel), "testdata")
	for dir := filepath.Dir(rel); dir != "."; dir = filepath.Dir(dir) {
		if _, err := os.Stat(filepath.Join(t.c.root, dir, "v.mod")); err == nil {
			root = dir
			break
		}
	}
	filepath.WalkDir(filepath.Join(t.c.root, root), func(path string, d fs.DirEntry, err error) error {
		if err == nil && filepath.Ext(path) == ".json" {
			list = append(list, t.c.rel(path))
		}
		return nil
	})
	return list
}

// said calls f with the words in the texts of a file, apart from the code in them.
func (t *newNames) said(rel string, sure bool, f func(at, end int, word string)) {
	path := filepath.Join(t.c.root, rel)
	if filepath.Ext(rel) == ".json" {
		src := t.s.File(path).Text()
		for _, m := range inJSON.FindAllStringSubmatchIndex(src, -1) {
			f(m[2], m[3], src[m[2]:m[3]])
		}
	}
	if !cache.IsSource(rel) {
		return
	}
	in, src := t.s.Check(path), t.s.File(path).Text()
	if in == nil {
		return
	}
	for _, d := range in.Unit.File.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			text, ok := n.(*syntax.StringLit)
			if !ok {
				return true
			}
			for _, m := range spoken.FindAllStringIndex(src[text.Pos():text.End()], -1) {
				at, end := text.Pos()+m[0], text.Pos()+m[1]
				before, after := strings.TrimRight(src[:at], ` \`), strings.TrimLeft(src[end:], ` \`)
				code := slices.ContainsFunc(text.Parts, func(x syntax.Expr) bool { return x.Pos() <= at && at < x.End() })
				path := strings.HasSuffix(before, "/") && !isLetter(before[len(before)-2]) // http://localhost:8080/hello
				if !(src[at] == '\\' && end == at+2) && !code && (!sure || path || strings.ContainsRune(":.'\"`?&", rune(before[len(before)-1])) || strings.ContainsRune(":'\"`{", rune(after[0]))) {
					f(at, end, escaped.ReplaceAllStringFunc(src[at:end], func(c string) string {
						n, _ := strconv.ParseUint(c[len(c)-4:], 16, 32)
						return string(rune(n))
					}))
				}
			}
			return false
		})
	}
}

// whyFailed returns what a test says when it fails.
func whyFailed(out string) string {
	for _, mark := range []string{"error: ", "error(s):", "assert ", "panic", "compilation failed:", "FAIL"} {
		if i := strings.Index(out, mark); i >= 0 {
			return strings.TrimSpace(out[i:min(len(out), i+400)])
		}
	}
	return strings.TrimSpace(out[max(0, len(out)-300):])
}
