package main

import (
	"cmp"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// trial is a change to the code that V has to accept.
type trial struct {
	what, where, note string
	edits             map[string][]ide.Edit // to the code as it is, by file
	fn                *syntax.FnDecl        // the only function that changes, if a copy of it says the same
	path              string                // where fn is
	says              string                // what V has against it
	skip              string                // why V cannot tell
}

// compose returns the edits that do what a does and then what b does.
func compose(src string, a, b []ide.Edit) (out []ide.Edit) {
	type piece struct {
		from, to int // of src, if there is no text
		text     string
	}
	var now []piece
	at := 0
	for _, e := range a {
		now = append(now, piece{from: at, to: e.Span.Pos()}, piece{text: e.New})
		at = e.Span.End()
	}
	now = append(now, piece{from: at, to: len(src)})
	// take moves n bytes from the front of now to the end of done, or away.
	var done []piece
	take := func(n int, keep bool) {
		for n > 0 && len(now) > 0 {
			p := &now[0]
			size := len(p.text) + p.to - p.from
			first := *p
			if size > n {
				if p.text != "" {
					first.text, p.text = p.text[:n], p.text[n:]
				} else {
					first.to, p.from = p.from+n, p.from+n
				}
				size = n
			} else {
				now = now[1:]
			}
			if n -= size; keep {
				done = append(done, first)
			}
		}
	}
	at = 0
	for _, e := range b {
		take(e.Span.Pos()-at, true)
		take(e.Span.End()-e.Span.Pos(), false)
		done = append(done, piece{text: e.New})
		at = e.Span.End()
	}
	done = append(done, now...)
	at = 0
	var added strings.Builder
	flush := func(to int) {
		old, text := src[at:to], added.String()
		added.Reset()
		same := 0 // at the beginning, and then at the end
		for same < min(len(old), len(text)) && old[same] == text[same] {
			same++
		}
		from := at + same
		old, text = old[same:], text[same:]
		for old != "" && text != "" && old[len(old)-1] == text[len(text)-1] {
			old, text = old[:len(old)-1], text[:len(text)-1]
		}
		if old != "" || text != "" {
			out = append(out, put(from, from+len(old), text))
		}
	}
	for _, p := range done {
		if p.text != "" {
			added.WriteString(p.text)
		} else if p.to > p.from {
			flush(p.from)
			at = p.to
		}
	}
	flush(len(src))
	return out
}

// tester lets V check trials, many at a time.
type tester struct {
	c *corpus
	s *cache.Snapshot
	v compiler // in a copy that nobody else uses
}

// try asks V about all the trials and reports what it says.
func try(c *corpus, r *report, s *cache.Snapshot, list []*trial) error {
	type program struct {
		key    string // a folder or a file
		target project.Target
	}
	programs := map[program][]*trial{}
	for _, x := range list {
		seen := map[program]bool{}
		for path := range x.edits {
			if _, pkg, _ := s.PackageOf(path); pkg != nil {
				if p := (program{pkg.Key, s.Config.Target.For(filepath.Base(path))}); !seen[p] {
					seen[p] = true
					programs[p] = append(programs[p], x)
				}
			}
		}
	}
	keys := slices.SortedFunc(maps.Keys(programs), func(a, b program) int {
		return cmp.Or(len(programs[b])-len(programs[a]), strings.Compare(a.key, b.key))
	})
	fmt.Printf("%d changes for V to check in %d programs\n", len(list), len(keys))
	work := make(chan program)
	errs := make([]error, runtime.GOMAXPROCS(0))
	var wg sync.WaitGroup
	for i := range errs {
		wg.Go(func() {
			t := &tester{c: c, s: s, v: compiler{filepath.Join(os.TempDir(), fmt.Sprintf("vjudge%d", i))}}
			if errs[i] = os.RemoveAll(t.v.root); errs[i] == nil {
				errs[i] = exec.Command("cp", "-al", c.root, t.v.root).Run()
			}
			for p := range work {
				if errs[i] == nil {
					t.program(p.key, p.target, programs[p])
				}
			}
		})
	}
	for _, k := range keys {
		work <- k
	}
	close(work)
	wg.Wait()
	for _, x := range list {
		switch {
		case x.says != "":
			r.bad(x.what+": V says "+generalize(x.says), x.where, "%s: %s", x.note, x.says)
		case x.skip != "":
			r.skip("V: "+x.skip, 1)
		default:
			r.ok(x.what+": V accepts it", 1)
		}
	}
	return cmp.Or(errs...)
}

// program checks the trials of one program. Most of them only change the body of a
// function, so that V can check a copy of it next to the others.
func (t *tester) program(key string, target project.Target, list []*trial) {
	before := sync.OnceValues(func() (map[string]int, string) {
		says, n := t.v.check(target, t.v.in(t.c, key)), map[string]int{}
		for _, x := range says.list {
			if x.Severity == "error" {
				n[x.File+x.Message]++
			}
		}
		return n, says.loose
	})
	ask := func(files map[string]string) (found []said, loose string) {
		for path, text := range files {
			file := t.v.in(t.c, path)
			os.Remove(file) // it is shared with the other copies
			if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
				panic(err)
			}
			defer func() {
				os.Remove(file)
				if err := os.Link(path, file); err != nil {
					panic(err)
				}
			}()
		}
		says := t.v.check(target, t.v.in(t.c, key))
		for _, x := range says.list {
			if x.Severity == "error" {
				found = append(found, x)
			}
		}
		if len(found) > 0 {
			known, _ := before()
			left := maps.Clone(known)
			found = slices.DeleteFunc(found, func(x said) bool {
				left[x.File+x.Message]--
				return left[x.File+x.Message] >= 0
			})
		}
		return found, says.loose
	}
	var apart, copied []*trial
	for _, x := range list {
		if x.fn != nil {
			copied = append(copied, x)
		} else {
			apart = append(apart, x)
		}
	}
	for len(copied) > 0 {
		n, size := 0, 0
		for n < len(copied) && size < 1<<20 {
			size += copied[n].fn.End() - copied[n].fn.Pos()
			n++
		}
		apart = append(apart, t.copies(copied[:n], ask)...)
		copied = copied[n:]
	}
	t.inPlace(apart, ask)
}

// asker checks the program with other texts in some files. It returns the errors that it did
// not have, or what V says instead of checking it.
type asker func(files map[string]string) (found []said, loose string)

// copies adds a copy of the function that each trial changes. It returns the trials that V
// says something about, which have to be seen where they are.
func (t *tester) copies(list []*trial, ask asker) (rest []*trial) {
	for len(list) > 0 {
		files := map[string]*strings.Builder{}
		lines := map[string]int{}
		type stretch struct{ from, to int }
		where := make([]stretch, len(list))
		add := func(path, text string) stretch {
			b := files[path]
			if b == nil {
				b = &strings.Builder{}
				files[path] = b
				b.WriteString(t.s.File(path).Text() + "\n")
				lines[path] = strings.Count(b.String(), "\n") + 1
			}
			b.WriteString(text + "\n")
			from := lines[path]
			lines[path] += strings.Count(text, "\n") + 1
			return stretch{from, lines[path] - 1}
		}
		for i, x := range list {
			from, to, name := x.fn.Pos(), x.fn.End(), x.fn.Name.Pos()
			edits := append([]ide.Edit{put(name, name, fmt.Sprintf("vj%d_", i))}, x.edits[x.path]...)
			src := t.s.File(x.path).Text()
			changed, _ := changed(src[:to], edits)
			where[i] = add(x.path, changed[from:])
		}
		control := add(list[0].path, "fn vj_control() int { return 'text' }").from
		texts := map[string]string{}
		for path, b := range files {
			texts[path] = b.String()
		}
		found, _ := ask(texts)
		bad := make([]bool, len(list))
		checked, elsewhere := false, false
		for _, e := range found {
			if e.File == t.v.in(t.c, list[0].path) && e.Line == control {
				checked = true
				continue
			}
			mine := false
			for i, x := range list {
				if e.File == t.v.in(t.c, x.path) && where[i].from <= e.Line && e.Line <= where[i].to {
					mine, bad[i] = true, true
				}
			}
			elsewhere = elsewhere || !mine
		}
		var left []*trial
		for i, x := range list {
			if bad[i] {
				rest = append(rest, x)
			} else {
				left = append(left, x)
			}
		}
		if checked && !elsewhere {
			return rest
		}
		if len(left) == len(list) || elsewhere {
			return append(rest, left...)
		}
		list = left // V stops at the first errors of syntax
	}
	return rest
}

// changed applies some edits. It also returns where an offset goes to.
func changed(src string, edits []ide.Edit) (string, func(off int) int) {
	var b strings.Builder
	at := 0
	for _, e := range edits {
		b.WriteString(src[at:e.Span.P] + e.New)
		at = e.Span.End()
	}
	b.WriteString(src[at:])
	return b.String(), func(off int) int {
		moved := off
		for _, e := range edits {
			if e.Span.End() <= off {
				moved += len(e.New) - (e.Span.End() - e.Span.Pos())
			}
		}
		return moved
	}
}

// touched returns the declarations that some edits change, or the whole file if they
// change something else.
func (t *tester) touched(path string, edits []ide.Edit) (out []syntax.Span) {
	f := t.s.File(path)
	for _, e := range edits {
		i := slices.IndexFunc(f.Unit().File.Decls, func(d syntax.Stmt) bool { return d.Pos() <= e.Span.Pos() && e.Span.End() <= d.End() })
		if i < 0 {
			return []syntax.Span{{P: 0, E: int32(f.Len())}}
		}
		d := f.Unit().File.Decls[i]
		if s := (syntax.Span{P: int32(d.Pos()), E: int32(d.End())}); !slices.Contains(out, s) {
			out = append(out, s)
		}
	}
	return out
}

// inPlace checks the trials that change different declarations at the same time. What V
// says something about is checked alone.
func (t *tester) inPlace(list []*trial, ask asker) {
	for len(list) > 0 {
		taken := map[string][]syntax.Span{}
		var part, rest []*trial
		for _, x := range list {
			free := true
			for path, edits := range x.edits {
				for _, a := range t.touched(path, edits) {
					free = free && !slices.ContainsFunc(taken[path], func(b syntax.Span) bool { return a.P <= b.E && b.P <= a.E })
				}
			}
			if !free {
				rest = append(rest, x)
				continue
			}
			for path, edits := range x.edits {
				taken[path] = append(taken[path], t.touched(path, edits)...)
			}
			part = append(part, x)
		}
		t.together(part, ask)
		list = rest
	}
}

func (t *tester) together(list []*trial, ask asker) {
	edits := map[string][]ide.Edit{}
	for _, x := range list {
		for path, all := range x.edits {
			edits[path] = append(edits[path], all...)
		}
	}
	texts := map[string]string{}
	moved := map[string]func(int) int{}
	for path, all := range edits {
		slices.SortStableFunc(all, func(a, b ide.Edit) int { return cmp.Or(a.Span.Pos()-b.Span.Pos(), a.Span.End()-b.Span.End()) })
		texts[path], moved[path] = changed(t.s.File(path).Text(), all)
	}
	found, loose := ask(texts)
	switch {
	case len(found) == 0 && loose == "":
		return
	case len(found) == 0:
		for _, x := range list {
			x.skip = "it does not check the program: " + generalize(loose)
		}
		return
	case len(list) == 1:
		list[0].says = found[0].Message
		return
	}
	var bad, good []*trial
	for _, x := range list {
		mine := false
		for path, all := range x.edits {
			lines := text.NewLines(texts[path])
			for _, d := range t.touched(path, all) {
				from, _ := lines.Position(moved[path](d.Pos()))
				to, _ := lines.Position(moved[path](d.End()))
				mine = mine || slices.ContainsFunc(found, func(e said) bool {
					return e.File == t.v.in(t.c, path) && int(from) < e.Line && e.Line <= int(to)+1
				})
			}
		}
		if mine {
			bad = append(bad, x)
		} else {
			good = append(good, x)
		}
	}
	if len(bad) == 0 || len(good) == 0 && len(bad) > 8 {
		bad, good = list[:len(list)/2], list[len(list)/2:]
		t.together(bad, ask)
	} else {
		for _, x := range bad {
			t.together([]*trial{x}, ask)
		}
	}
	if len(good) > 0 {
		t.together(good, ask)
	}
}
