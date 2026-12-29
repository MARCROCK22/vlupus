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
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// proposal is a change to the code that V has to accept.
type proposal struct {
	what, where, note string
	first             bool                  // of the actions for a problem
	edits             map[string][]ide.Edit // to the code as it is, by file
	fn                *syntax.FnDecl        // the only function that changes, if a copy of it says the same
	path              string                // where fn is
	partial           bool                  // V has something against it, but less than against damage
	damage            []ide.Edit
	at                int         // the place of the problem, in the code as it is
	unused            int         // the line of an import that nothing uses with the damage, for the server
	agreed            bool        // V says that nothing uses it either
	says              string      // what V has against it
	skip              string      // why V cannot tell
	misplaced         func() bool // whether the problem is from something else, nil if it cannot be
	parts             []*proposal // the same in each program that it changes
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

type rows struct{ from, to int }

func (a rows) touches(b rows) bool { return a.from < b.to && b.from < a.to }

// rowsOf returns the lines that some edits change.
func stretchOf(src string, edits []ide.Edit) rows {
	return linesOf(src, syntax.Span{P: edits[0].Span.P, E: edits[len(edits)-1].Span.E})
}

func linesOf(src string, s syntax.Span) rows {
	from, to := lineOf(src, s.Pos(), s.End())
	return rows{from, to}
}

// layers has lists of stretches that do not touch each other.
type layers struct{ lists [][]rows }

// add puts a stretch in the first list where it fits, and tells which.
func (l *layers) add(s rows) int {
	i := slices.IndexFunc(l.lists, func(list []rows) bool { return !slices.ContainsFunc(list, s.touches) })
	if i < 0 {
		i = len(l.lists)
		l.lists = append(l.lists, nil)
	}
	l.lists[i] = append(l.lists[i], s)
	return i
}

// unity is what V checks at once.
type unity struct {
	key    string // a folder or a file
	target project.Target
	flags  string // that a test asks for
}

var flagOfTest = regexp.MustCompile(`(?m)^// vtest (?:vflags:.*-d (\w+)|build:(?:.*[^!\w])?(\w+)\?)`)

// unityOf returns the program that has a file, for the flags that a test asks for.
func unityOf(s *cache.Snapshot, path string) (p unity, ok bool) {
	_, pkg, _ := s.PackageOf(path)
	if pkg == nil {
		return p, false
	}
	t := s.Config.Target.For(filepath.Base(path))
	flags := ""
	if text := s.File(path).Text(); t.Define == "" && project.IsTest(filepath.Base(path)) {
		flags = strings.Join(vflags(text), " ")
		if m := flagOfTest.FindStringSubmatch(text); m != nil {
			t.Define = cmp.Or(m[1], m[2])
		}
	}
	return unity{pkg.Key, t, flags}, true
}

// home is where the function that an attempt changes is, 0 if it changes something else.
func (x *proposal) home() int {
	if x.fn == nil {
		return 0
	}
	return x.fn.Pos()
}

// answered is what V says of some changes to a program.
type answered struct {
	found   []said
	checked bool // V gets to the end
	loose   string
	unused  map[string]bool
}

// subject is a program that is being checked.
type subject struct {
	unity
	before func() map[string]int // the errors that it has as it is
	never  string                // why V does not check it as it is
}

// tester lets V check trials, many at a time.
type tester struct {
	c *corpus
	s *cache.Snapshot
	v compiler // in a copy that nobody else uses

	subject
	asked   int                  // times that V was asked about it
	damaged map[string]*answered // what V says of some damage
	unused  map[string]bool      // the imports that V said to be unused the last time, as file:line
}

func (t *tester) known(e said) bool { return t.before()[t.words(e)] > 0 }

// words is an error as any other tester has it.
func (t *tester) words(e said) string { return strings.ReplaceAll(e.File+e.Message, t.v.root, "") }

// try asks V about all the trials and reports what it says.
func try(c *corpus, r *report, s *cache.Snapshot, list []*proposal) error {
	programs := map[unity][]*proposal{}
	for _, x := range list {
		seen := map[unity]bool{}
		for path := range x.edits {
			if p, ok := unityOf(s, path); ok && !seen[p] {
				seen[p] = true
				part := *x
				x.parts = append(x.parts, &part)
				programs[p] = append(programs[p], &part)
			}
		}
	}
	// Those about a large program are shared out, each function to one of the parts.
	type part struct {
		unity
		list []*proposal
	}
	var parts []part
	for p, all := range programs {
		slices.SortStableFunc(all, func(a, b *proposal) int { return cmp.Or(strings.Compare(a.path, b.path), a.home()-b.home()) })
		for from := 0; from < len(all); {
			to := min(from+100, len(all))
			for to < len(all) && all[to].path == all[to-1].path && all[to].home() == all[to-1].home() {
				to++
			}
			parts = append(parts, part{p, all[from:to]})
			from = to
		}
	}
	slices.SortFunc(parts, func(a, b part) int {
		return cmp.Or(len(b.list)-len(a.list), strings.Compare(a.key, b.key), strings.Compare(a.list[0].path, b.list[0].path), a.list[0].home()-b.list[0].home())
	})
	fmt.Printf("%d changes for V to check in %d programs\n", len(list), len(programs))
	began := time.Now()
	testers := make([]*tester, runtime.GOMAXPROCS(0))
	errs := make([]error, len(testers))
	cache.Parallel(len(testers), func(i int) {
		testers[i] = &tester{c: c, s: s, v: compiler{root: filepath.Join(os.TempDir(), fmt.Sprintf("vjudge%d", i)), from: c.root, longest: usual, few: true}}
		if errs[i] = os.RemoveAll(testers[i].v.root); errs[i] == nil {
			errs[i] = exec.Command("cp", "-al", c.root, testers[i].v.root).Run()
		}
	})
	if err := cmp.Or(errs...); err != nil {
		return err
	}
	each := func(n int, do func(t *tester, i int)) {
		work := make(chan int)
		var wg sync.WaitGroup
		for _, t := range testers {
			wg.Go(func() {
				for i := range work {
					do(t, i)
				}
			})
		}
		for i := range n {
			work <- i
		}
		close(work)
		wg.Wait()
	}
	costs := make([]string, len(parts))
	left := make([][]alone, len(parts))
	each(len(parts), func(t *tester, i int) {
		p, start := parts[i], time.Now()
		t.subject = subject{unity: p.unity}
		left[i] = t.all(p.list)
		costs[i] = fmt.Sprintf("%7.1fs: V asked %d times about %d changes in %s %v", time.Since(start).Seconds(), t.asked, len(p.list), c.rel(p.key), p.target)
	})
	fmt.Printf("V took %v for those that it can check together\n", time.Since(began).Round(time.Second))
	apart := slices.Concat(left...)
	each(len(apart), func(t *tester, i int) {
		t.subject, t.damaged = apart[i].subject, map[string]*answered{}
		for _, x := range apart[i].list {
			t.compare(x)
		}
	})
	slices.Sort(costs)
	fmt.Printf("V took %v. The slowest programs, together:\n%s\n", time.Since(began).Round(time.Second), strings.Join(costs[max(0, len(costs)-10):], "\n"))
	for _, x := range list {
		for _, part := range x.parts {
			x.says, x.skip = cmp.Or(x.says, part.says), cmp.Or(x.skip, part.skip)
			x.partial, x.agreed = x.partial || part.partial, x.agreed || part.agreed
		}
		switch {
		case x.says != "" && x.misplaced != nil && x.misplaced():
			r.skip(x.what+": the problem comes from some other damage", 1)
		case x.says != "":
			r.bad(x.what+": V says "+generalize(x.says), x.where, "%s: %s", x.note, x.says)
		case x.skip != "":
			r.skip(x.what+": "+x.skip, 1)
		case x.agreed:
			r.ok(x.what+": V says too that nothing uses it", 1)
		case x.partial:
			r.ok(x.what+": V has less against it", 1)
		default:
			r.ok(x.what+": V accepts it", 1)
		}
	}
	return nil
}

// alone has the trials for some damage that have to be compared with it.
type alone struct {
	subject
	list []*proposal
}

// all checks the trials of a program. Most of them only change the body of a function, so that
// V can check a copy of it next to the others. It returns those that are left.
func (t *tester) all(list []*proposal) (left []alone) {
	t.asked = 0
	t.before = sync.OnceValue(func() map[string]int {
		files := map[string]string{}
		for path := range list[0].edits {
			files[path] = t.s.File(path).Text()
		}
		found, checked, loose := t.check(files)
		if !checked {
			if len(found) > 0 {
				loose = found[0].Message
			}
			t.never = "V does not check the program as it is: " + generalize(loose)
		}
		n := map[string]int{}
		for _, x := range found {
			n[t.words(x)]++
		}
		return n
	})
	var apart, inside []*proposal
	for _, x := range list {
		if x.fn != nil {
			inside = append(inside, x)
		} else {
			apart = append(apart, x)
		}
	}
	apart = append(apart, t.copies(inside)...)
	var pairs []*proposal
	apart = slices.DeleteFunc(apart, func(x *proposal) bool {
		if x.partial {
			pairs = append(pairs, x)
		}
		return x.partial
	})
	t.inPlace(apart)
	for _, x := range list { // the server may not know of all the problems
		if x.says != "" {
			x.partial = true
			pairs = append(pairs, x)
		}
	}
	if len(pairs) > 0 {
		t.before() // here, and not for each one
	}
	for i, x := range pairs {
		if i == 0 || x.path != pairs[i-1].path || !slices.Equal(x.damage, pairs[i-1].damage) {
			left = append(left, alone{subject: t.subject})
		}
		left[len(left)-1].list = append(left[len(left)-1].list, x)
	}
	return left
}

// compare tells whether V has less against an attempt than against its damage. What the server
// still says too is not the fault of the change.
func (t *tester) compare(x *proposal) {
	var says [2][]string
	var unsure []string // what V says where a name is still not defined
	seen := false       // V says something in the line of the problem
	for i, edits := range []map[string][]ide.Edit{{x.path: x.damage}, x.edits} {
		files := map[string]string{}
		for path := range x.edits { // even if there is no damage, so that the control is in the same file
			files[path], _ = revised(t.s.File(path).Text(), edits[path])
		}
		files[x.path], _ = revised(t.s.File(x.path).Text(), edits[x.path])
		key := fmt.Sprint(slices.Sorted(maps.Keys(files)), x.damage)
		now := t.damaged[key]
		if i > 0 || now == nil {
			found, checked, loose := t.ask(files)
			now = &answered{found, checked, loose, t.unused}
		}
		if i == 0 {
			t.damaged[key] = now // several actions are for the same
		}
		found := now.found
		if i == 0 && now.unused[fmt.Sprint(t.v.in(t.c, x.path), ":", x.unused)] {
			x.says, x.agreed = "", true
			return
		}
		if len(found) == 0 && !now.checked {
			x.skip = cmp.Or(t.never, "V does not check the program: "+generalize(now.loose))
			return
		}
		left, missing := map[string]bool{}, []string{}
		doubtful := map[string][]rows{} // the lines of the declarations with such a name, by file
		if i == 0 {
			broken, moved := revised(t.s.File(x.path).Text(), x.damage)
			line := strings.Count(broken[:min(moved(x.at), len(broken))], "\n") + 1
			seen = slices.ContainsFunc(found, func(e said) bool { return e.File == t.v.in(t.c, x.path) && e.Line == line })
		} else {
			s := t.s.WithEdits(files)
			for path := range files {
				f := s.File(path)
				line := func(off int) int {
					n, _ := f.Lines().Position(off)
					return int(n) + 1
				}
				for _, d := range ide.Diagnostics(s, path) {
					if d.Severity == sema.Error {
						left[fmt.Sprint(t.v.in(t.c, path), ":", line(d.Span.Pos()))] = true
					}
					if d.Code != "undefined" {
						continue
					}
					missing = append(missing, "`()`", d.Span.Text(files[path])) // V gives the type `()` to what comes from it
					for _, decl := range f.Unit().File.Decls {
						if decl.Pos() <= d.Span.Pos() && d.Span.End() <= decl.End() {
							in := t.v.in(t.c, path)
							doubtful[in] = append(doubtful[in], rows{line(decl.Pos()), line(decl.End()) + 1})
						}
					}
				}
			}
		}
		for _, e := range found {
			switch {
			case left[fmt.Sprint(e.File, ":", e.Line)] || slices.ContainsFunc(missing, func(name string) bool { return cache.Mentions(e.Message, name) }):
			case slices.ContainsFunc(doubtful[e.File], rows{e.Line, e.Line + 1}.touches):
				unsure = append(unsure, e.Message)
			default:
				says[i] = append(says[i], e.Message)
			}
		}
	}
	if x.says = worse(says[0], says[1]); strings.HasPrefix(x.says, asBefore) && !seen {
		x.says, x.skip = "", "V says nothing of this problem, but of others that the damage causes"
	} else if more := worse(says[0], unsure); x.says == "" && more != "" && !strings.HasPrefix(more, asBefore) {
		x.skip = "V says something else in a function where a name is still not defined"
	}
}

// control is wrong, so that V says so if it gets to check a file that has it.
const control = "\nfn vj_control() int { return 'text' }\n"

// check lets V check the program with other texts in some files. It returns the errors,
// whether V gets to the end and what it says besides.
func (t *tester) check(files map[string]string) (found []said, checked bool, loose string) {
	last := ""
	for path := range files {
		if p, _ := unityOf(t.s, path); p == t.unity {
			last = max(last, path)
		}
	}
	for path, text := range files {
		if path == last {
			text += control
		}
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
	// From the folder of V, or V has builtin and what it is given for two modules.
	what := strings.TrimPrefix(t.v.in(t.c, t.key), t.v.root+string(filepath.Separator))
	says := t.v.check(t.target, what, strings.Fields(t.flags)...)
	t.asked++
	t.unused = map[string]bool{}
	line := strings.Count(files[last], "\n") + 2
	for _, x := range says.list {
		if x.File == t.v.in(t.c, last) && x.Line == line {
			checked = true
		} else if x.Severity == "error" {
			found = append(found, x)
		} else if strings.Contains(x.Message, "is imported but never used") {
			t.unused[fmt.Sprint(x.File, ":", x.Line)] = true
		}
	}
	if says.late {
		says.loose += "it takes too long"
	}
	return found, checked, says.loose
}

// ask is check without the errors that the program has as it is.
func (t *tester) ask(files map[string]string) (found []said, checked bool, loose string) {
	if t.unused = nil; t.never != "" {
		return nil, false, t.never
	}
	found, checked, loose = t.check(files)
	if unused := t.unused; len(found) > 0 || !checked {
		left := maps.Clone(t.before()) // which may ask V too
		t.unused = unused
		if t.never != "" {
			return nil, false, t.never
		}
		found = slices.DeleteFunc(found, func(x said) bool {
			left[t.words(x)]--
			return left[t.words(x)] >= 0
		})
	}
	return found, checked, loose
}

// copied is a copy of a function with the changes of some trials, which are in different lines:
// what V says of a line is about the attempt that changes it.
type copied struct {
	list   []*proposal
	damage bool // it has the damage of a partial attempt instead of its changes
	done   bool
	says   []string
	from   int    // the first of its lines in the file
	places []rows // the lines of each attempt
	blamed []bool
}

const perProgram = 1 << 20 // bytes of functions that V checks at the same time

// copies adds to the files copies of the functions that the trials change. It returns the
// trials that have to be seen where they are.
func (t *tester) copies(list []*proposal) (rest []*proposal) {
	var all []*copied
	pairs := map[*proposal][2]*copied{} // with the damage alone and with the changes
	fits, shared := map[*syntax.FnDecl]*layers{}, map[*syntax.FnDecl][]*copied{}
	for _, x := range list {
		if x.partial {
			pairs[x] = [2]*copied{{list: []*proposal{x}, damage: true}, {list: []*proposal{x}}}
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
	for size := perProgram; len(all) > 0; all = all[1:] {
		if size >= perProgram {
			todo, size = append(todo, nil), 0
		}
		size += all[0].list[0].fn.End() - all[0].list[0].fn.Pos()
		todo[len(todo)-1] = append(todo[len(todo)-1], all[0])
	}
	for ; len(todo) > 0; todo = todo[1:] {
		now := todo[0]
		checked, elsewhere := t.look(now)
		if elsewhere || !checked && !slices.ContainsFunc(now, func(c *copied) bool { return len(c.says) > 0 }) {
			if len(now) > 1 {
				todo = append(todo, now[:len(now)/2], now[len(now)/2:])
			} else if !now[0].list[0].partial { // the others are in pairs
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
			rest = append(rest, x)
			continue
		}
		x.says = worse(c[0].says, c[1].says)
	}
	return rest
}

// divide leaves alone each attempt that V says something about.
func (c *copied) divide() (out []*copied) {
	good := &copied{}
	for i, x := range c.list {
		if c.blamed[i] {
			out = append(out, &copied{list: []*proposal{x}})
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
		i := slices.IndexFunc(left, func(o string) bool { return sentence(o) == sentence(x) })
		if i < 0 {
			return x
		}
		left = slices.Delete(left, i, i+1)
	}
	if len(before) > 0 && len(left) == 0 {
		return asBefore + before[0]
	}
	return ""
}

const asBefore = "the same as before: "

var undeclared = regexp.MustCompile("^undefined (?:ident|variable): ")

// sentence leaves out what depends on the imports: the names that V proposes, and how it
// calls a name that nothing declares.
func sentence(says string) string {
	says, _, _ = strings.Cut(says, "\nDid you mean")
	return undeclared.ReplaceAllString(says, "undefined: ")
}

var nameOfCopy = regexp.MustCompile(`[Vv]j\d+_`)

// look lets V check some copies at the same time. It tells whether V gets to the end, and
// whether it says something about another place.
func (t *tester) look(list []*copied) (checked, elsewhere bool) {
	files, lines := map[string]*strings.Builder{}, map[string]int{}
	add := func(path, text string) int {
		if files[path] == nil {
			files[path] = &strings.Builder{}
			fmt.Fprintln(files[path], t.s.File(path).Text())
			lines[path] = strings.Count(files[path].String(), "\n") + 1
		}
		fmt.Fprintln(files[path], text)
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
		text, moved := revised(src[:fn.End()], append([]ide.Edit{put(name, name, prefix)}, edits...))
		c.from = add(path, text[fn.Pos():]+after)
		c.says, c.places, c.blamed = nil, nil, make([]bool, len(c.list))
		line := func(off int) int {
			return c.from + strings.Count(text[fn.Pos():max(min(moved(off), len(text)), fn.Pos())], "\n")
		}
		for _, x := range c.list {
			at := stretchOf(src, x.edits[path])
			c.places = append(c.places, rows{line(at.from), line(at.to)})
		}
	}
	texts := map[string]string{}
	for path, b := range files {
		texts[path] = b.String()
	}
	found, checked, _ := t.ask(texts)
	for _, e := range found {
		// The last one that begins before.
		var c *copied
		for _, x := range list {
			if e.File == t.v.in(t.c, x.list[0].path) && x.from <= e.Line && (c == nil || x.from > c.from) {
				c = x
			}
		}
		if c == nil {
			elsewhere = elsewhere || !t.known(e)
			continue
		}
		if t.known(e) {
			continue
		}
		c.says = append(c.says, nameOfCopy.ReplaceAllString(e.Message, ""))
		if i := slices.IndexFunc(c.places, func(at rows) bool { return at.from <= e.Line && e.Line < max(at.to, at.from+1) }); i >= 0 {
			c.blamed[i] = true
		} else {
			for i := range c.blamed {
				c.blamed[i] = true
			}
		}
	}
	return checked, elsewhere
}

// revised does some edits. It also returns where an offset goes to.
func revised(src string, edits []ide.Edit) (string, func(off int) int) {
	var b strings.Builder
	at := 0
	after := make([]int, len(edits)+1) // where what follows so many edits begins
	for i, e := range edits {
		b.WriteString(src[at:e.Span.P])
		b.WriteString(e.New)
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

// lines returns those that an attempt changes in a file, and those of the declarations they are in.
func (t *tester) lines(path string, edits []ide.Edit) (own, around []rows) {
	src, decls := t.s.File(path).Text(), t.s.File(path).Unit().File.Decls
	for _, e := range edits {
		at := linesOf(src, e.Span)
		own = append(own, at)
		i := slices.IndexFunc(decls, func(d syntax.Stmt) bool { return d.Pos() <= e.Span.Pos() && e.Span.End() <= d.End() })
		if i >= 0 {
			at = linesOf(src, syntax.Span{P: int32(decls[i].Pos()), E: int32(decls[i].End())})
		}
		around = append(around, at)
	}
	return own, around
}

// inPlace checks the trials that change different lines at the same time. What V says
// something about is checked alone.
func (t *tester) inPlace(list []*proposal) {
	for len(list) > 0 {
		taken := map[string][]rows{}
		var part, rest []*proposal
		for _, x := range list {
			free, own := true, map[string][]rows{}
			for path, edits := range x.edits {
				own[path], _ = t.lines(path, edits)
				free = free && !slices.ContainsFunc(own[path], func(a rows) bool { return slices.ContainsFunc(taken[path], a.touches) })
			}
			if !free {
				rest = append(rest, x)
				continue
			}
			for path, at := range own {
				taken[path] = append(taken[path], at...)
			}
			part = append(part, x)
		}
		t.together(part)
		list = rest
	}
}

func (t *tester) halve(list []*proposal) {
	t.together(list[:len(list)/2])
	t.together(list[len(list)/2:])
}

func (t *tester) together(list []*proposal) {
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
		texts[path], moved[path] = revised(t.s.File(path).Text(), all)
	}
	found, checked, loose := t.ask(texts)
	switch {
	case len(found) == 0 && checked:
		return
	case len(found) == 0:
		if len(list) > 1 && t.never == "" { // because of one of them
			t.halve(list)
			return
		}
		for _, x := range list {
			x.skip = cmp.Or(t.never, "V does not check the program: "+generalize(loose))
		}
		return
	case len(list) == 1:
		list[0].says = found[0].Message
		return
	}
	// Those that change the lines with problems, or their declarations, are the first to doubt.
	places := map[string][]int{} // offsets, by file
	for path, now := range texts {
		lines := text.NewLines(now)
		for _, e := range found {
			if e.File == t.v.in(t.c, path) {
				places[path] = append(places[path], lines.Offset(uint32(max(e.Line, 1)-1), 0))
			}
		}
	}
	var bad, good []*proposal
	for _, wide := range []bool{false, true} {
		bad, good = nil, nil
		for _, x := range list {
			mine := false
			for path, all := range x.edits {
				at, around := t.lines(path, all)
				if wide {
					at = around
				}
				for _, s := range at {
					from, to := 0, moved[path](s.to)
					if s.from > 0 { // with what comes before the line
						from = moved[path](s.from-1) + 1
					}
					mine = mine || slices.ContainsFunc(places[path], func(off int) bool { return from <= off && off < max(to, from+1) })
				}
			}
			if mine {
				bad = append(bad, x)
			} else {
				good = append(good, x)
			}
		}
		if len(bad) > 0 {
			break
		}
	}
	if len(good) == 0 || len(bad) == 0 {
		t.halve(list)
		return
	}
	t.together(bad)
	t.together(good)
}
