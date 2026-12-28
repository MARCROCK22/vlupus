package main

import (
	"bytes"
	"cmp"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// values takes each `name: value` of the code of V, writes it again as an editor does when the
// completion of the name is accepted, and lets V tell whether the program is still right. Before
// that, a value that does not exist there says whether V looks at the place.
func init() {
	tracks["values"] = func(c *corpus, r *report) error {
		of, err := programs()
		if err != nil {
			return err
		}
		v := &rewriter{c: c, r: r, base: cache.New(project.Detect(c.root)), took: map[string]time.Duration{}}
		var list []bundle
		for _, p := range bundles(c, v.base, of) {
			if strings.Contains(p.flags, "-b ") {
				r.skip("files for JavaScript and WebAssembly, which V does not check", len(p.files))
			} else {
				list = append(list, p)
			}
		}
		// Those that take longer go first.
		slices.SortStableFunc(list, func(a, b bundle) int { return len(b.files) - len(a.files) })
		next := make(chan bundle)
		var wg sync.WaitGroup
		for i := range runtime.GOMAXPROCS(0) {
			root := fmt.Sprintf("%s-%d", c.root, i) // a copy of V where it can write
			if text, err := exec.Command("cp", "-al", c.root, root).CombinedOutput(); err != nil {
				return fmt.Errorf("%v: %s", err, text)
			}
			wg.Go(func() {
				for p := range next {
					v.program(p, root)
				}
			})
		}
		for _, p := range list {
			next <- p
		}
		close(next)
		wg.Wait()
		fmt.Printf("  %d programs, asked %d times; time by what: %v\n", len(list), v.times, v.took)
		return nil
	}
}

type rewriter struct {
	c    *corpus
	r    *report
	base *cache.Snapshot

	mu    sync.Mutex
	times int
	took  map[string]time.Duration
}

func (v *rewriter) spent(what string, since time.Time) {
	v.mu.Lock()
	defer v.mu.Unlock()
	v.took[what] += time.Since(since).Round(time.Millisecond)
}

// change is a piece of a file that is written again.
type change struct {
	what, path string
	syntax.Span
	text  string
	none  string // what V cannot accept there
	edits []ide.Edit
	depth int // how many others it is in
	decl  int // where the declaration that has it begins

	reached bool // V looks at the place
	alone   bool // it has to be judged without the others of its declaration
	says    string
}

func (v *rewriter) program(p bundle, root string) {
	start := time.Now()
	var levels [][]*change
	texts := map[string]string{}
	for _, path := range p.files {
		src, err := os.ReadFile(path)
		if err != nil {
			v.r.bad("unreadable", v.c.rel(path), "%v", err)
			continue
		}
		texts[path] = string(src)
		for _, x := range v.changes(path, string(src)) {
			for len(levels) <= x.depth {
				levels = append(levels, nil)
			}
			levels[x.depth] = append(levels[x.depth], x)
		}
	}
	v.spent("server", start)
	w := &attempt{rewriter: v, p: p, root: root, texts: texts}
	for _, list := range levels {
		w.judge(list)
	}
}

// attempt is a program that is checked with some changes, again and again.
type attempt struct {
	*rewriter
	p      bundle
	root   string
	texts  map[string]string
	before map[string]bool // what V says without any change, nil if nobody asked
}

func (w *attempt) judge(list []*change) {
	for left := list; len(left) > 0; { // V may leave a block at the first fault
		n := 0
		for _, e := range w.ask("places", left, true) {
			for _, x := range e.by {
				if !x.reached {
					x.reached = true
					n++
				}
			}
		}
		if n == 0 {
			break
		}
		left = slices.DeleteFunc(slices.Clone(left), func(x *change) bool { return x.reached })
	}
	var left []*change
	for _, x := range list {
		if x.reached {
			left = append(left, x)
		} else {
			w.r.skip("V does not look at the place: "+x.what, 1)
		}
	}
	for round := 0; len(left) > 0; round++ {
		if round == 30 {
			w.r.skip("too many errors in a program", len(left))
			return
		}
		// All of them at once, and then one of each declaration.
		var now []*change
		taken := map[string]bool{}
		for _, x := range left {
			if key := fmt.Sprint(x.path, x.decl); !x.alone {
				now = append(now, x)
			} else if !taken[key] {
				taken[key] = true
				now = append(now, x)
			}
		}
		errs := w.ask("values", now, false)
		if len(errs) > 0 && w.before == nil {
			w.before = map[string]bool{}
			for _, e := range w.ask("before", nil, false) {
				w.before[e.key()] = true
			}
		}
		doubt := map[*change]bool{}
		for _, e := range errs {
			switch {
			case w.before[e.key()]:
			case len(e.by) == 1 || len(e.by) > 1 && !slices.ContainsFunc(e.by, func(x *change) bool { return !x.alone }):
				for _, x := range e.by {
					x.says = cmp.Or(x.says, e.message)
				}
			case len(e.by) == 0:
				for _, x := range now {
					if x.says == "" && !x.alone {
						doubt[x] = true
					} else if x.says == "" {
						x.says = "elsewhere: " + e.key()
					}
				}
			default:
				for _, x := range e.by {
					doubt[x] = true
				}
			}
		}
		var again []*change
		for _, x := range left {
			switch {
			case x.says != "":
				w.r.bad("V refuses "+x.what+": "+quoted.ReplaceAllString(x.says, "`…`"), w.place(x), "%s: %s", x.text, x.says)
			case doubt[x]:
				x.alone = true
				again = append(again, x)
			case !slices.Contains(now, x) || len(doubt) > 0 && !x.alone:
				again = append(again, x)
			default:
				w.r.ok(x.what, 1)
			}
		}
		left = again
	}
}

func (w *attempt) place(x *change) string {
	return place(w.c, x.path, w.base.File(x.path).Lines(), x.Pos())
}

// fault is an error that V reports, and the changes that may have caused it.
type fault struct {
	path, message string
	line          int // in the file as it was
	by            []*change
}

func (f *fault) key() string { return fmt.Sprintf("%s:%d: %s", f.path, f.line, f.message) }

// ask checks the program with some changes in it, or with what V cannot accept in their places.
func (w *attempt) ask(why string, list []*change, none bool) (out []*fault) {
	defer w.spent(why, time.Now())
	type piece struct {
		syntax.Span
		text string
		of   *change
	}
	pieces := map[string][]piece{}
	for _, x := range list {
		if none {
			pieces[x.path] = append(pieces[x.path], piece{x.Span, x.none, x})
			continue
		}
		pieces[x.path] = append(pieces[x.path], piece{x.Span, x.text, x})
		for _, e := range x.edits {
			if p := (piece{Span: e.Span, text: e.New}); !slices.Contains(pieces[x.path], p) {
				pieces[x.path] = append(pieces[x.path], p)
			}
		}
	}
	copied := func(path string) string { return filepath.Join(w.root, filepath.FromSlash(w.c.rel(path))) }
	type line struct {
		was int
		by  []*change
	}
	lines := map[string][]line{} // of the files as they are written
	for path, all := range pieces {
		src := w.texts[path]
		slices.SortStableFunc(all, func(a, b piece) int { return a.Pos() - b.Pos() })
		var b strings.Builder
		at := []line{{}, {was: 1}}
		was, from := 1, 0
		write := func(text string, of *change, old bool) {
			b.WriteString(text)
			for i, part := range strings.SplitAfter(text, "\n") {
				if i > 0 {
					if old {
						was++
					}
					at = append(at, line{was: was})
				}
				if last := &at[len(at)-1]; of != nil && part != "" {
					last.by = append(last.by, of)
				}
			}
		}
		for _, x := range all {
			write(src[from:x.P], nil, true)
			write(x.text, x.of, false)
			was += strings.Count(src[x.P:x.E], "\n")
			from = x.End()
		}
		write(src[from:], nil, true)
		lines[copied(path)] = at
		os.Remove(copied(path)) // it is the same file as that of the other copies
		if err := os.WriteFile(copied(path), []byte(b.String()), 0o644); err != nil {
			w.r.bad("unwritable", w.c.rel(path), "%v", err)
		}
		defer func() {
			os.Remove(copied(path))
			if err := os.Link(path, copied(path)); err != nil {
				w.r.bad("unwritable", w.c.rel(path), "%v", err)
			}
		}()
	}
	flags := slices.DeleteFunc(strings.Fields(w.p.flags), func(s string) bool { return s == "-W" }) // an import without a use is no error
	args := append([]string{"-check", "-json-errors", "-message-limit", "1000000"}, flags...)
	for _, in := range w.p.input {
		args = append(args, copied(in))
	}
	cmd := exec.Command(filepath.Join(w.root, "v"), args...)
	cmd.Dir = w.root
	text, _ := cmd.CombinedOutput()
	w.mu.Lock()
	w.times++
	w.mu.Unlock()
	for l := range bytes.Lines(text) {
		var e struct {
			File, Severity, Message string
			Line                    int
		}
		if json.Unmarshal(l, &e) != nil || e.Severity != "error" {
			continue
		}
		if !filepath.IsAbs(e.File) {
			e.File = filepath.Join(w.root, e.File)
		}
		message, _, _ := strings.Cut(e.Message, "\n")
		f := &fault{path: strings.TrimPrefix(e.File, w.root+"/"), message: message, line: e.Line}
		if at := lines[e.File]; e.Line > 0 && e.Line < len(at) {
			f.line, f.by = at[e.Line].was, at[e.Line].by
			if len(f.by) == 0 && !none { // or something else in the same function
				path := filepath.Join(w.c.root, filepath.FromSlash(f.path))
				decl := w.declAt(path, f.line)
				for _, x := range list {
					if x.path == path && x.decl == decl {
						f.by = append(f.by, x)
					}
				}
			}
		}
		out = append(out, f)
	}
	return out
}

// declAt returns where the declaration at a line of a file begins.
func (v *rewriter) declAt(path string, line int) int {
	f := v.base.File(path)
	from, to := f.Lines().Offset(uint32(line-1), 0), f.Lines().Offset(uint32(line), 0)
	for _, d := range f.Unit().File.Decls {
		if d.Pos() < to && from <= d.End() {
			return d.Pos()
		}
	}
	return -1
}

var stops = regexp.MustCompile(`\\([\\$}])|\$(\d)|\$\{\d+:((?:\\.|[^\\}])*)\}`)

// expand is what a snippet leaves in the editor when nothing is typed at its stops.
func expand(snippet string) string {
	return stops.ReplaceAllStringFunc(snippet, func(s string) string {
		switch {
		case s[0] == '\\':
			return s[1:]
		case s[1] != '{':
			return ""
		}
		_, text, _ := strings.Cut(s[:len(s)-1], ":")
		return expand(text)
	})
}

// changes accepts the name of each value that has one in a file.
func (v *rewriter) changes(path, src string) (out []*change) {
	s := v.base.WithOpen(path, src, 1)
	in := s.Check(path)
	if in == nil {
		v.r.bad("no analysis", v.c.rel(path), "")
		return nil
	}
	var walk func(n syntax.Node, decl, depth int)
	walk = func(n syntax.Node, decl, depth int) {
		var args []*syntax.Arg
		switch n := n.(type) {
		case *syntax.Attr:
			return // V does not check them
		case *syntax.StructLit:
			args = n.Fields
		case *syntax.Call:
			args = n.Args
		}
		syntax.Walk(n, func(m syntax.Node) bool {
			if m == n {
				return true
			}
			if a, ok := m.(*syntax.Arg); ok && a.Name != nil && a.X != nil && slices.Contains(args, a) {
				d := depth
				if x := v.field(s, path, src, a); x != nil {
					x.decl, x.depth = decl, depth
					out = append(out, x)
					d++
				}
				walk(a.X, decl, d)
				return false
			}
			switch m.(type) {
			case *syntax.StructLit, *syntax.Call, *syntax.Attr:
				walk(m, decl, depth)
				return false
			}
			return true
		})
	}
	for _, d := range in.Unit.File.Decls {
		walk(d, d.Pos(), 0)
	}
	return out
}

// field accepts the name of an argument after its first letter. It returns nil if nothing else
// is written.
func (v *rewriter) field(s *cache.Snapshot, path, src string, a *syntax.Arg) *change {
	name := src[a.Name.Pos():a.Name.End()]
	list := ide.Complete(s.WithEdited(s.File(path).Edited(a.Pos(), a.End(), name[:1]), 2), path, a.Pos()+1)
	if list == nil {
		v.r.skip("the name is not offered", 1)
		return nil
	}
	i := slices.IndexFunc(list.Items, func(it ide.Choice) bool {
		return it.Kind == ide.KindField && it.Label == strings.TrimPrefix(name, "@")
	})
	if i < 0 {
		v.r.skip("the name is not offered", 1)
		return nil
	}
	it := list.Items[i]
	if it.Snippet == "" {
		lit, _ := a.X.(*syntax.StructLit)
		if lit != nil && lit.Type != nil && !strings.HasPrefix(it.Detail, "?") {
			v.r.skip("only the name is written, and the value is a literal", 1)
			v.note(place(v.c, path, s.File(path).Lines(), a.Pos()), it.Detail+" = "+src[lit.Pos():lit.LBrace+1])
		} else {
			v.r.skip("only the name is written", 1)
		}
		return nil
	}
	if got := expand(it.Snippet); got != it.Insert {
		v.r.bad("the snippet and the text differ", place(v.c, path, s.File(path).Lines(), a.Pos()), "%s and %s", got, it.Insert)
	}
	return &change{what: "a field with its value", path: path, Span: a.Span, text: it.Insert, none: name + ": vjudge_none", edits: it.Edits}
}

// note prints one of many things that are worth a look.
func (v *rewriter) note(at, text string) {
	if v.c.hash(at)%200 == 0 {
		fmt.Printf("  see %s: %s\n", at, text)
	}
}
