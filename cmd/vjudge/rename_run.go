package main

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

var (
	// starts finds the tests that start other programs, mostly V itself. These do not have
	// the new names, and take long.
	starts = regexp.MustCompile(`@VEXE|\bos\.(execute|exec|system|new_process|execvp|execute_opt|execute_or_\w+)\(|\bcmdexec\.`)
	result = regexp.MustCompile(`(?m)^\s*(OK|SKIP|FAIL)\b.*?(\S+\.v)\s*$`)
	// compared finds what the sides of an assert were.
	compared = regexp.MustCompile("(?s)(?:Left|Right) value \\(len: \\d+\\):\\s*`(.*?)`\\s*(?:\n|$)")
)

// run has V run the tests that it accepts with the new names. They have to pass if they do
// as they were.
func (t *trial) run(trees []*tree) error {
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
	now, _ := trees[0].tested(trees[0].dir, tests)
	var failed []string
	for _, rel := range tests {
		switch now[rel] {
		case "OK":
			t.r.ok("tests that pass with the new names", 1)
		case "SKIP":
			t.r.skip("tests that V does not run on this machine", 1)
		default:
			failed = append(failed, rel)
		}
	}
	if len(failed) == 0 {
		return nil
	}
	was, _ := trees[0].tested(t.c.root, failed)
	work := make(chan string, len(failed))
	for _, rel := range failed {
		if was[rel] == "OK" {
			work <- rel
		} else {
			t.r.skip("tests that fail as they are", 1)
		}
	}
	close(work)
	t.until = time.Now().Add(4 * time.Minute)
	return each(func(w *tree) error {
		for rel := range work {
			if err := w.examine(rel); err != nil {
				return err
			}
		}
		return nil
	})
}

// tested runs tests of a copy of the code and tells how each one ended, by its name there.
func (t *tree) tested(root string, tests []string) (ended map[string]string, out string) {
	ctx, cancel := context.WithTimeout(context.Background(), 6*time.Minute)
	defer cancel()
	args := []string{"test"}
	for _, rel := range tests {
		args = append(args, filepath.Join(root, rel))
	}
	cmd := exec.CommandContext(ctx, filepath.Join(t.c.root, "v"), args...)
	cmd.Dir = root
	cmd.WaitDelay = 10 * time.Second // what a test leaves running has the output open
	cmd.Env = append(os.Environ(), "VMODULES="+t.dir+".modules", "VTMP="+t.dir+".tmp", "VTEST_HIDE_OK=0", "VTEST_HIDE_SKIP=0", "VTEST_FAIL_FLAKY=1")
	b, _ := cmd.CombinedOutput()
	out = colors.ReplaceAllString(string(b), "")
	ended = map[string]string{}
	for _, m := range result.FindAllStringSubmatch(out, -1) {
		rel := strings.TrimPrefix(strings.TrimPrefix(m[2], root+"/"), "./")
		if ended[rel] != "FAIL" {
			ended[rel] = m[1]
		}
	}
	return ended, out
}

// examine finds out why a test fails with the new names. It may compare a text that has one
// of them, as when a struct is printed, and passes once that name is the old one. Or it may
// have the old name in a text, as when it reads JSON, and passes with the new one there too.
func (t *tree) examine(rel string) (err error) {
	p := program{t.flags(rel), []string{rel}}
	_, _, files := t.check(t.dir, p)
	defer func() {
		t.texts = nil
		if e := t.set(files, t.sound); err == nil {
			err = e
		}
	}()
	t.texts = map[string][]change{}
	told, written := map[*symbol]bool{}, map[*symbol]bool{}
	on := func(ch change) bool { return t.sound(ch) && !told[ch.x] }
	out := ""
	try := func(on func(change) bool) bool {
		if err == nil {
			err = t.set(files, on)
		}
		var ended map[string]string
		ended, out = t.tested(t.dir, p.of)
		return ended[rel] == "OK"
	}
	for err == nil && time.Now().Before(t.until) {
		if try(on) {
			t.r.ok("tests that pass but for the texts with names that they have", 1)
			return err
		}
		more := false
		for _, m := range compared.FindAllStringSubmatch(out, -1) {
			for _, name := range newOnes.FindAllString(m[1], -1) {
				if x := t.named[name]; x != nil && !told[x] {
					told[x], more = true, true
				}
			}
		}
		if more {
			continue
		}
		said := failure(out)
		if x := t.search(files, on, try); x != nil {
			if texts := t.inTexts(rel, x); len(texts) > 0 && !written[x] {
				written[x] = true
				t.texts[rel] = append(t.texts[rel], texts...)
				if try(func(ch change) bool { return ch.x == x && t.sound(ch) }) {
					continue
				}
				t.texts[rel] = t.texts[rel][:len(t.texts[rel])-len(texts)]
			}
			t.r.bad("test that a new name for a "+kinds[x.obj.Kind]+" breaks", rel+":1:1", "`%s` of %s, now %s: %s", x.obj.Name, t.place(x.at), x.name, said)
			told[x] = true
			continue
		}
		t.r.bad("test that fails with no name to blame", rel+":1:1", "%s", said)
		return err
	}
	if err == nil {
		t.r.bad("test that nobody looked into", rel+":1:1", "%s", failure(out))
	}
	return err
}

// inTexts returns the places where the texts of a file have the old name of a symbol.
func (t *trial) inTexts(rel string, x *symbol) (out []change) {
	path := filepath.Join(t.c.root, rel)
	in, src := t.s.Check(path), t.s.File(path).Text()
	word := regexp.MustCompile(`\b` + regexp.QuoteMeta(x.obj.Name) + `\b`)
	for _, d := range in.Unit.File.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			text, ok := n.(*syntax.StringLit)
			if !ok {
				return true
			}
			for _, at := range word.FindAllStringIndex(src[text.Pos():text.End()], -1) {
				if p := text.Pos() + at[0]; in.UseAt(p) == nil {
					out = append(out, change{int32(p), int32(p + len(x.obj.Name)), x, false})
				}
			}
			return false
		})
	}
	return out
}

// failure returns what a test says when it fails.
func failure(out string) string {
	for _, mark := range []string{"error: ", "assert ", "panic", "FAIL"} {
		if i := strings.Index(out, mark); i >= 0 {
			return strings.TrimSpace(out[i:min(len(out), i+300)])
		}
	}
	return strings.TrimSpace(out[max(0, len(out)-300):])
}
