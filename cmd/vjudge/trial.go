package main

import (
	"cmp"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"sort"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// trial is a change to the code that V has to accept.
type trial struct {
	what, where, note string
	first             bool                  // of the actions for a problem
	edits             map[string][]ide.Edit // to the code as it is, by file
	fn                *syntax.FnDecl        // the only function that changes, if a copy of it says the same
	path              string                // where fn is
	partial           bool                  // V has something against it, but less than against damage
	damage            []ide.Edit
	says              string // what V has against it
	skip              string // why V cannot tell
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

type stretch struct{ from, to int }

func (a stretch) touches(b stretch) bool { return a.from < b.to && b.from < a.to }

// stretchOf returns the lines that some edits change.
func stretchOf(src string, edits []ide.Edit) stretch {
	return linesOf(src, syntax.Span{P: edits[0].Span.P, E: edits[len(edits)-1].Span.E})
}

func linesOf(src string, s syntax.Span) stretch {
	from, to := lineOf(src, s.Pos(), s.End())
	return stretch{from, to}
}

// layers has lists of stretches that do not touch each other.
type layers struct{ lists [][]stretch }

// add puts a stretch in the first list where it fits, and tells which.
func (l *layers) add(s stretch) int {
	i := slices.IndexFunc(l.lists, func(list []stretch) bool { return !slices.ContainsFunc(list, s.touches) })
	if i < 0 {
		i = len(l.lists)
		l.lists = append(l.lists, nil)
	}
	l.lists[i] = append(l.lists[i], s)
	return i
}

// tester lets V check trials, many at a time.
type tester struct {
	c *corpus
	s *cache.Snapshot
	v compiler // in a copy that nobody else uses

	asked int // times that V was asked about a program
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
	began := time.Now()
	costs := make([]string, len(keys))
	work := make(chan int)
	errs := make([]error, runtime.GOMAXPROCS(0))
	var wg sync.WaitGroup
	for i := range errs {
		wg.Go(func() {
			t := &tester{c: c, s: s, v: compiler{filepath.Join(os.TempDir(), fmt.Sprintf("vjudge%d", i))}}
			if errs[i] = os.RemoveAll(t.v.root); errs[i] == nil {
				errs[i] = exec.Command("cp", "-al", c.root, t.v.root).Run()
			}
			for n := range work {
				if p, start := keys[n], time.Now(); errs[i] == nil {
					t.asked = 0
					t.program(p.key, p.target, programs[p])
					costs[n] = fmt.Sprintf("%7.1fs: V asked %d times about %d changes in %s %v", time.Since(start).Seconds(), t.asked, len(programs[p]), c.rel(p.key), p.target)
				}
			}
		})
	}
	for n := range keys {
		work <- n
	}
	close(work)
	wg.Wait()
	slices.Sort(costs)
	fmt.Printf("V took %v. The slowest programs:\n%s\n", time.Since(began).Round(time.Second), strings.Join(costs[max(0, len(costs)-10):], "\n"))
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
		t.asked++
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
	var apart, inside []*trial
	for _, x := range list {
		if x.fn != nil {
			inside = append(inside, x)
		} else {
			apart = append(apart, x)
		}
	}
	apart = append(apart, t.copies(inside, ask, func(e said) bool {
		known, _ := before()
		return known[e.File+e.Message] > 0
	})...)
	apart = slices.DeleteFunc(apart, func(x *trial) bool {
		if x.partial {
			x.skip = "other problems stay, and it changes more than a function"
		}
		return x.partial
	})
	t.inPlace(apart, ask)
}

// asker checks the program with other texts in some files. It returns the errors that it did
// not have, or what V says instead of checking it.
type asker func(files map[string]string) (found []said, loose string)

// copied is a copy of a function with the changes of some trials, which are in different lines:
// what V says of a line is about the trial that changes it.
type copied struct {
	list   []*trial
	damage bool // it has the damage of a partial trial instead of its changes
	done   bool
	says   []string
	from   int       // the first of its lines in the file
	places []stretch // the lines of each trial
	blamed []bool
}

const batch = 1 << 20 // bytes of functions that V checks at the same time

// copies adds to the files copies of the functions that the trials change. It returns the
// trials that have to be seen where they are.
func (t *tester) copies(list []*trial, ask asker, known func(said) bool) (rest []*trial) {
	var all []*copied
	pairs := map[*trial][2]*copied{} // with the damage alone and with the changes
	fits, shared := map[*syntax.FnDecl]*layers{}, map[*syntax.FnDecl][]*copied{}
	for _, x := range list {
		if x.partial {
			pairs[x] = [2]*copied{{list: []*trial{x}, damage: true}, {list: []*trial{x}}}
			all = append(all, pairs[x][0], pairs[x][1])
			continue
		}
		if fits[x.fn] == nil {
			fits[x.fn] = &layers{}
		}
		n := fits[x.fn].add(stretchOf(t.s.File(x.path).Text(), x.edits[x.path]))
		if n == len(shared[x.fn]) {
			shared[x.fn] = append(shared[x.fn], &copied{})
			all = append(all, shared[x.fn][n])
		}
		shared[x.fn][n].list = append(shared[x.fn][n].list, x)
	}
	var todo [][]*copied
	for size := batch; len(all) > 0; all = all[1:] {
		if size >= batch {
			todo, size = append(todo, nil), 0
		}
		size += all[0].list[0].fn.End() - all[0].list[0].fn.Pos()
		todo[len(todo)-1] = append(todo[len(todo)-1], all[0])
	}
	for ; len(todo) > 0; todo = todo[1:] {
		now := todo[0]
		checked, elsewhere := t.look(now, ask, known)
		if elsewhere || !checked && !slices.ContainsFunc(now, func(c *copied) bool { return len(c.says) > 0 }) {
			if len(now) > 1 {
				todo = append(todo, now[:len(now)/2], now[len(now)/2:])
			} else if !now[0].list[0].partial {
				rest = append(rest, now[0].list...)
			}
			continue
		}
		var again []*copied
		for _, c := range now {
			switch {
			case len(c.says) == 0 && !checked: // V stops at the first errors of syntax
				again = append(again, c)
			case len(c.says) == 0 || len(c.list) == 1:
				c.done = true
				if x := c.list[0]; len(c.says) > 0 && !x.partial {
					x.says = c.says[0]
				}
			default:
				again = append(again, c.divide()...)
			}
		}
		if len(again) > 0 {
			todo = append(todo, again)
		}
	}
	for x, c := range pairs {
		if !c[0].done || !c[1].done {
			x.skip = "it does not check a copy of the function"
			continue
		}
		x.says = worse(c[0].says, c[1].says)
	}
	return rest
}

// divide leaves alone each trial that V says something about.
func (c *copied) divide() (out []*copied) {
	good := &copied{}
	for i, x := range c.list {
		if c.blamed[i] {
			out = append(out, &copied{list: []*trial{x}})
		} else {
			good.list = append(good.list, x)
		}
	}
	if len(good.list) > 0 {
		out = append(out, good)
	}
	return out
}

// worse returns what V says of some code and not of how it was before, or that it says the
// same. It is empty if there are less problems.
func worse(before, after []string) string {
	left := slices.Clone(before)
	for _, x := range after {
		i := slices.Index(left, x)
		if i < 0 {
			return x
		}
		left = slices.Delete(left, i, i+1)
	}
	if len(before) > 0 && len(left) == 0 {
		return "the same as before: " + before[0]
	}
	return ""
}

var nameOfCopy = regexp.MustCompile(`[Vv]j\d+_`)

// look lets V check some copies at the same time. It tells whether V gets to the end, and
// whether it says something about another place.
func (t *tester) look(list []*copied, ask asker, known func(said) bool) (checked, elsewhere bool) {
	files, lines := map[string]*strings.Builder{}, map[string]int{}
	add := func(path, text string) int {
		if files[path] == nil {
			files[path] = &strings.Builder{}
			files[path].WriteString(t.s.File(path).Text() + "\n")
			lines[path] = strings.Count(files[path].String(), "\n") + 1
		}
		files[path].WriteString(text + "\n")
		from := lines[path]
		lines[path] += strings.Count(text, "\n") + 1
		return from
	}
	for i, c := range list {
		fn, path := c.list[0].fn, c.list[0].path
		src := t.s.File(path).Text()
		var edits []ide.Edit
		for _, x := range c.list {
			if c.damage {
				edits = append(edits, x.damage...)
			} else {
				edits = append(edits, x.edits[path]...)
			}
		}
		slices.SortStableFunc(edits, func(a, b ide.Edit) int { return a.Span.Pos() - b.Span.Pos() })
		name, prefix, after := fn.Name.Pos(), fmt.Sprintf("vj%d_", i), ""
		switch { // these can propagate errors that they do not return
		case strings.HasPrefix(fn.Name.Name, "test_"):
			name += len("test_")
		case fn.Name.Name == "main" && fn.Receiver == nil:
			prefix, after = fmt.Sprintf("(vj%d_ Vj%[1]d_) ", i), fmt.Sprintf("\nstruct Vj%d_ {}", i)
		}
		text, moved := changed(src[:fn.End()], append([]ide.Edit{put(name, name, prefix)}, edits...))
		c.from = add(path, text[fn.Pos():]+after)
		c.says, c.places, c.blamed = nil, nil, make([]bool, len(c.list))
		line := func(off int) int {
			return c.from + strings.Count(text[fn.Pos():max(min(moved(off), len(text)), fn.Pos())], "\n")
		}
		for _, x := range c.list {
			at := stretchOf(src, x.edits[path])
			c.places = append(c.places, stretch{line(at.from), line(at.to)})
		}
	}
	control := add(list[0].list[0].path, "fn vj_control() int { return 'text' }")
	texts := map[string]string{}
	for path, b := range files {
		texts[path] = b.String()
	}
	found, _ := ask(texts)
	for _, e := range found {
		if e.File == t.v.in(t.c, list[0].list[0].path) && e.Line == control {
			checked = true
			continue
		}
		// The last one that begins before.
		var c *copied
		for _, x := range list {
			if e.File == t.v.in(t.c, x.list[0].path) && x.from <= e.Line && (c == nil || x.from > c.from) {
				c = x
			}
		}
		if c == nil {
			elsewhere = elsewhere || !known(e)
			continue
		}
		if known(e) {
			continue
		}
		c.says = append(c.says, nameOfCopy.ReplaceAllString(e.Message, ""))
		if i := slices.IndexFunc(c.places, func(at stretch) bool { return at.from <= e.Line && e.Line < max(at.to, at.from+1) }); i >= 0 {
			c.blamed[i] = true
		} else {
			for i := range c.blamed {
				c.blamed[i] = true
			}
		}
	}
	return checked, elsewhere
}

// changed applies some edits. It also returns where an offset goes to.
func changed(src string, edits []ide.Edit) (string, func(off int) int) {
	var b strings.Builder
	at := 0
	after := make([]int, len(edits)+1) // where what follows so many edits begins
	for i, e := range edits {
		b.WriteString(src[at:e.Span.P] + e.New)
		at = e.Span.End()
		after[i+1] = b.Len()
	}
	b.WriteString(src[at:])
	return b.String(), func(off int) int {
		n := sort.Search(len(edits), func(i int) bool { return edits[i].Span.End() > off })
		if n == 0 {
			return off
		}
		return after[n] + off - edits[n-1].Span.End()
	}
}

// touched returns the declarations that some edits change, and what they change between them.
func (t *tester) touched(path string, edits []ide.Edit) (out []syntax.Span) {
	f := t.s.File(path)
	for _, e := range edits {
		i := slices.IndexFunc(f.Unit().File.Decls, func(d syntax.Stmt) bool { return d.Pos() <= e.Span.Pos() && e.Span.End() <= d.End() })
		if i < 0 {
			out = append(out, e.Span)
			continue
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
