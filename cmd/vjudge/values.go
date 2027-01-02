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
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// These tracks write pieces of the code of V again, as an editor does when a completion is
// accepted, and let V tell whether the program is still right. Before that, a name that does not
// exist says whether V looks at the place.
func init() {
	// Each `name: value`, from the completion of the name.
	tracks["values"] = rewriting((*rewriter).fields)
	// The values where some type is expected, from what is offered first. Of those that are in
	// others, half of them.
	tracks["values-expected"] = rewriting((*rewriter).expected)
}

func rewriting(changes func(v *rewriter, path, src string) []*rewrite) func(*corpus, *report) error {
	return func(c *corpus, r *report) error {
		of, err := programs()
		if err != nil {
			return err
		}
		config := project.Detect(c.root)
		v := &rewriter{c: c, r: r, changes: changes, base: cache.New(config), spent: &spent{by: map[string]time.Duration{}}}
		with := map[project.Target]*cache.Snapshot{config.Target: v.base} // one for each way to build
		// The programs of a folder with many of them are shared out too.
		c.files = c.all
		all := bundles(c, v.base, of)
		c.files = nil
		var list []vbuild
		for _, p := range all {
			if strings.Contains(p.flags, "ownership") && c.rel(p.input[0]) == "vlib/v/types" { // a part of the V that knows of it
				p.input = []string{filepath.Join(c.root, "cmd", "v")}
			}
			key := p.input[0]
			if p.owns(c) { // together, as they need another V
				key = c.root
			}
			if c.hash(key)%c.parts != c.part {
				continue
			}
			c.files = append(c.files, p.files...)
			if strings.Contains(p.flags, "-b ") {
				r.skip("files for JavaScript and WebAssembly, which V does not check", len(p.files))
			} else {
				list = append(list, p)
			}
		}
		// Those that take longer go first.
		slices.SortStableFunc(list, func(a, b vbuild) int { return len(b.files) - len(a.files) })
		next := make(chan vbuild)
		var wg sync.WaitGroup
		for i := range runtime.GOMAXPROCS(0) {
			root := fmt.Sprintf("%s-%d", c.root, i) // a copy of V where it can write
			if text, err := exec.Command("cp", "-al", c.root, root).CombinedOutput(); err != nil {
				return fmt.Errorf("%v: %s", err, text)
			}
			wg.Go(func() {
				for p := range next {
					one := *v
					one.base = with[targetOf(p.flags, config.Target)]
					one.program(p, root)
				}
			})
		}
		for _, p := range list {
			if t := targetOf(p.flags, config.Target); with[t] == nil {
				with[t] = cache.New(project.Config{VRoot: config.VRoot, VModules: config.VModules, Target: t})
			}
		}
		for _, p := range list {
			next <- p
		}
		close(next)
		wg.Wait()
		fmt.Printf("  %d programs, asked %d times; time by what: %v\n", len(list), v.spent.times, v.spent.by)
		return nil
	}
}

// owns reports whether V checks the ownership in a program, for which it needs another compiler. It
// makes that one without looking at its own.
func (p vbuild) owns(c *corpus) bool {
	return strings.Contains(p.flags, "ownership") && c.rel(p.input[0]) != "cmd/v"
}

type rewriter struct {
	c       *corpus
	r       *report
	base    *cache.Snapshot
	changes func(v *rewriter, path, src string) []*rewrite
	spent   *spent
}

// spent is where the time goes.
type spent struct {
	mu    sync.Mutex
	times int // that V was asked
	by    map[string]time.Duration
}

func (s *spent) add(what string, since time.Time) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.by[what] += time.Since(since).Round(time.Millisecond); what != "server" {
		s.times++
	}
}

// rewrite is a piece of a file that is written again.
type rewrite struct {
	what, path string
	syntax.Span
	text  string
	none  string // what V cannot accept there
	edits []ide.Edit
	depth int // how many others it is in
	decl  int // where the declaration that has it begins
	in    int // the end of what it is part of, and V looks at all of or at none; 0 for none

	reached bool // V looks at the place
	alone   bool // it has to be judged without the others of its declaration
	says    string
}

func (v *rewriter) program(p vbuild, root string) {
	start := time.Now()
	var levels [][]*rewrite
	texts := map[string]string{}
	for _, path := range p.files {
		src, err := os.ReadFile(path)
		if err != nil {
			v.r.bad("unreadable", v.c.rel(path), "%v", err)
			continue
		}
		texts[path] = string(src)
		f := v.base.File(path).Unit().File
		f.Fill()
		for _, x := range v.changes(v, path, string(src)) {
			x.in = wholeAround(f, x.Span)
			for len(levels) <= x.depth {
				levels = append(levels, nil)
			}
			levels[x.depth] = append(levels[x.depth], x)
		}
	}
	v.spent.add("server", start)
	w := &tryout{rewriter: v, p: p, root: root, texts: texts}
	for _, list := range levels {
		w.judge(list)
	}
}

// wholeAround returns the end of what V looks at all of or at none, and has a piece of a file: the
// innermost block or, out of them, the outermost of the literals that have it as a value.
func wholeAround(f *syntax.File, at syntax.Span) (end int) {
	block := false
	for _, n := range f.PathTo(at.Pos()) {
		if n.Pos() == at.Pos() && n.End() == at.End() {
			break
		}
		switch n := n.(type) {
		case *syntax.Block:
			end, block = n.End(), true
		case *syntax.ArrayLit, *syntax.MapLit, *syntax.StructLit:
			if end == 0 {
				end = n.End()
			}
		case *syntax.Arg:
		default:
			if !block {
				end = 0
			}
		}
	}
	return end
}

// tryout is a program that is checked with some changes, again and again.
type tryout struct {
	*rewriter
	p      vbuild
	root   string
	texts  map[string]string
	before map[string]bool // what V says without any change, nil if nobody asked
}

func (w *tryout) judge(list []*rewrite) {
	for left := list; len(left) > 0; { // V may leave a block at the first fault
		n, whole := 0, map[string]bool{}
		for _, e := range w.ask("places", left, true) {
			for _, x := range e.by {
				if !x.reached {
					x.reached = true
					n++
				}
				if x.in > 0 {
					whole[fmt.Sprint(x.path, x.in)] = true
				}
			}
		}
		if n == 0 {
			break
		}
		for _, x := range left {
			x.reached = x.reached || whole[fmt.Sprint(x.path, x.in)]
		}
		left = slices.DeleteFunc(slices.Clone(left), func(x *rewrite) bool { return x.reached })
	}
	var left []*rewrite
	missed := map[string]int{}
	for _, x := range list {
		if x.reached {
			left = append(left, x)
		} else {
			w.r.skip("V does not look at the place: "+x.what, 1)
			missed[x.path]++
		}
	}
	for path, n := range missed {
		if n >= 20 {
			fmt.Printf("  see V does not look at %d places of %s\n", n, w.c.rel(path))
		}
	}
	tried := 0
	for round := 0; len(left) > 0; round++ {
		if round == 100 {
			w.r.skip("too many errors in a program", len(left))
			fmt.Printf("  see too many errors for %d places of %s\n", len(left), w.c.rel(w.p.input[0]))
			return
		}
		// All of them at once, and then one of each declaration.
		var now []*rewrite
		beside := map[string]int{} // how many there are in each declaration, which may define the same names
		for _, x := range left {
			if !x.alone {
				beside[fmt.Sprint(x.path, x.decl)]++
				now = append(now, x)
			}
		}
		for _, x := range left {
			if key := fmt.Sprint(x.path, x.decl); x.alone && beside[key] == 0 {
				beside[key]++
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
		doubt := map[*rewrite]bool{}
		found := false // the change that breaks something elsewhere: the others are asked again without it
		for _, e := range errs {
			switch {
			case w.before[e.key()] || found && e.guess:
			case slices.ContainsFunc(e.by, func(x *rewrite) bool { return !x.alone && beside[fmt.Sprint(x.path, x.decl)] > 1 }):
				for _, x := range e.by {
					doubt[x] = true
				}
			case !e.guess || len(e.by) > 0 && w.says(e.key(), e.by):
				for _, x := range e.by {
					x.says = cmp.Or(x.says, e.message)
				}
			default:
				causes := w.causes(e.key(), now)
				found = len(causes) == 1
				for _, x := range causes {
					if x.says == "" && !x.alone && !found {
						doubt[x] = true
					} else if x.says == "" {
						x.says = "elsewhere: " + e.key()
					}
				}
			}
		}
		var again []*rewrite
		for _, x := range left {
			switch {
			case x.says != "" && w.refused(x.path):
				if tried++; tried > 10 { // each one takes a while
					w.r.skip("V refuses the file as it is, and there are many: "+x.what, 1)
				} else if !w.wrong(x) {
					w.r.ok(x.what, 1)
				} else {
					w.r.skip("V refuses the file as it is: "+x.what, 1)
					fmt.Printf("  see %s: %s: %s\n", w.place(x), x.text, x.says)
				}
			case x.says != "" && !w.wrong(x):
				w.r.ok(x.what, 1)
			case x.says != "":
				w.r.bad("V refuses "+x.what+": "+quoted.ReplaceAllString(x.says, "`…`"), w.place(x), "%s: %s", x.text, x.says)
			case doubt[x]:
				x.alone = true
				again = append(again, x)
			case !slices.Contains(now, x) || found || len(doubt) > 0 && !x.alone:
				again = append(again, x)
			default:
				w.r.ok(x.what, 1)
			}
		}
		left = again
	}
}

// wrong reports whether V also refuses a change that is alone: after what it cannot read it gives
// errors for what follows, and another program can have a constant with the name of a variable.
func (w *tryout) wrong(x *rewrite) bool {
	one := *w
	if len(w.p.input) > 1 {
		one.p.input = []string{x.path}
	}
	return slices.ContainsFunc(one.ask("alone", []*rewrite{x}, false), func(f *fault) bool { return !w.before[f.key()] })
}

// says reports whether some changes are enough for V to say something.
func (w *tryout) says(key string, list []*rewrite) bool {
	return slices.ContainsFunc(w.ask("causes", list, false), func(f *fault) bool { return f.key() == key })
}

// causes returns the changes, of some, that are enough for V to say something: one, or all of a few
// that it only says of together. It is nil if V does not say it again.
func (w *tryout) causes(key string, list []*rewrite) []*rewrite {
	if !w.says(key, list) {
		w.r.skip("an error that V does not give again", 1)
		return nil
	}
	for len(list) > 1 {
		if half := len(list) / 2; w.says(key, list[:half]) {
			list = list[:half]
		} else if w.says(key, list[half:]) {
			list = list[half:]
		} else {
			break
		}
	}
	return list
}

// refused reports whether V finds something wrong in a file without any change, as when it is for
// another platform.
func (w *tryout) refused(path string) bool {
	for key := range w.before {
		if strings.HasPrefix(key, w.c.rel(path)+":") {
			return true
		}
	}
	return false
}

func (w *tryout) place(x *rewrite) string {
	return place(w.c, x.path, w.base.File(x.path).Lines(), x.Pos())
}

// fault is an error that V reports, and the changes that may have caused it.
type fault struct {
	path, message string
	line          int // in the file as it was
	by            []*rewrite
	guess         bool // they are only near, or there are none
}

func (f *fault) key() string { return fmt.Sprintf("%s:%d: %s", f.path, f.line, f.message) }

// ask checks the program with some changes in it, or with what V cannot accept in their places.
func (w *tryout) ask(why string, list []*rewrite, none bool) (out []*fault) {
	defer w.spent.add(why, time.Now())
	type piece struct {
		syntax.Span
		text string
		of   *rewrite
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
		by  []*rewrite
	}
	lines := map[string][]line{} // of the files as they are written
	for path, all := range pieces {
		src := w.texts[path]
		slices.SortStableFunc(all, func(a, b piece) int { return a.Pos() - b.Pos() })
		var b strings.Builder
		at := []line{{}, {was: 1}}
		was, from := 1, 0
		write := func(text string, of *rewrite, old bool) {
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
	given := strings.NewReplacer("-ownership", "-d ownership", "-autofree", "-d autofree").Replace(w.p.flags)
	flags := slices.DeleteFunc(strings.Fields(given), func(s string) bool { return s == "-W" }) // an import without a use is no error
	v := filepath.Join(w.root, "v")
	if w.p.owns(w.c) {
		var err error
		if v, err = builtFor(w.c, w.root, given); err != nil {
			w.r.bad("no compiler", w.c.rel(w.p.input[0]), "%v", err)
			return nil
		}
	}
	args := append([]string{"-check", "-json-errors", "-message-limit", "1000000"}, flags...)
	for _, in := range w.p.input {
		args = append(args, copied(in))
	}
	cmd := exec.Command(v, args...)
	cmd.Dir = w.root
	text, err := cmd.CombinedOutput()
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
		f := &fault{path: strings.TrimPrefix(e.File, w.root+"/"), message: message, line: e.Line, guess: true}
		if at := lines[e.File]; e.Line > 0 && e.Line < len(at) {
			f.line, f.by = at[e.Line].was, at[e.Line].by
			if f.guess = len(f.by) == 0; f.guess && !none { // or something else in the same function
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
	if err != nil && len(out) == 0 { // it does not say that all is right
		w.r.bad("V fails without an error", w.c.rel(w.p.input[0]), "%s: %v: %.300s (%s)", why, err, text, strings.Join(flags, " "))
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

var stops = regexp.MustCompile(`\\([\\$}])|\$(\d+)|\$\{\d+:((?:\\.|[^\\}])*)\}`)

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

// fields accepts the name of each value that has one in a file.
func (v *rewriter) fields(path, src string) (out []*rewrite) {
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
func (v *rewriter) field(s *cache.Snapshot, path, src string, a *syntax.Arg) *rewrite {
	name := src[a.Name.Pos():a.Name.End()]
	list := ide.Complete(s.WithEdited(s.File(path).Edited(a.Pos(), a.End(), name[:1]), 2), path, a.Pos()+1)
	i := -1
	if list != nil {
		i = slices.IndexFunc(list.Items, func(it ide.Choice) bool {
			return it.Kind == ide.KindField && it.Label == strings.TrimPrefix(name, "@")
		})
	}
	if i < 0 {
		if u := s.Check(path).UseAt(a.Name.Pos()); u == nil || u.Obj == nil {
			v.r.skip("vlupus does not know the field, which another program or another flag has", 1)
			v.note(place(v.c, path, s.File(path).Lines(), a.Pos()), name+" is not known")
		} else if u.Obj.Unit != nil && u.Obj.Unit.Path == path && u.Obj.Span.Pos() == a.Name.Pos() {
			v.r.skip("a struct without a name has the fields that are written there", 1)
		} else if afterLower.MatchString(src[:a.Pos()]) {
			v.r.skip("after `struct`, a type whose name does not begin in upper case, one of C that is all in upper case or a brace in the next line, what has no colon yet is read as another thing", 1)
		} else {
			v.r.bad("a field that is known is not offered", place(v.c, path, s.File(path).Lines(), a.Pos()), "%s", name)
		}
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
	typed := name[:list.Replace.Pos()-a.Pos()] // the @ of @type stays
	return &rewrite{what: "a field with its value", path: path, Span: a.Span, text: typed + it.Insert, none: name + ": vjudge_none", edits: it.Edits}
}

var afterLower = regexp.MustCompile(`(\b[a-z_]\w*(\[.*\])?\s*|\bC\.[A-Z0-9_]+\s*|\n\s*)\{\s*$`)

// expected accepts one of the values that are offered first, wherever a value is in a place for
// which something may tell its type.
func (v *rewriter) expected(path, src string) (out []*rewrite) {
	s := v.base.WithOpen(path, src, 1)
	in := s.Check(path)
	if in == nil {
		v.r.bad("no analysis", v.c.rel(path), "")
		return nil
	}
	// Values that are in others cannot be written again together with them.
	var walk func(n syntax.Node) []syntax.Expr
	walk = func(n syntax.Node) (places []syntax.Expr) {
		for _, x := range valuesOf(n) {
			inside := walk(x)
			if narrows(n) {
				v.r.skip("what follows needs it to tell a type, or that there is something", 1)
				places = append(places, inside...)
				continue
			}
			if len(inside) == 0 || v.c.hash(fmt.Sprint(path, x.Pos()))%2 == 0 {
				v.r.skip("inside of another value that is judged", len(inside))
				inside = []syntax.Expr{x}
			} else {
				v.r.skip("another value that is inside is judged", 1)
			}
			places = append(places, inside...)
		}
		skip := valuesOf(n)
		syntax.Children(n, func(m syntax.Node) {
			if x, ok := m.(syntax.Expr); ok && slices.Contains(skip, x) {
				return
			}
			if list, ok := n.(*syntax.ArrayType); ok && m == list.Len {
				v.r.skip("the length of an array, which is part of its type", len(walk(m)))
			} else if _, attr := m.(*syntax.Attr); !attr {
				places = append(places, walk(m)...)
			}
		})
		return places
	}
	for _, d := range in.Unit.File.Decls {
		for _, x := range walk(d) {
			if y := v.value(s, path, x); y != nil {
				y.decl = d.Pos()
				out = append(out, y)
			}
		}
	}
	return out
}

// narrows reports whether n is a condition where its last value says something of a type.
func narrows(n syntax.Node) bool {
	b, ok := n.(*syntax.Binary)
	if !ok {
		return false
	}
	switch b.Op {
	case syntax.Eq, syntax.Ne:
		x, ok := b.Y.(*syntax.Lit)
		return ok && x.Kind == syntax.KwNone
	case syntax.AndAnd, syntax.OrOr:
		found := false
		syntax.Walk(b.Y, func(n syntax.Node) bool {
			x, ok := n.(*syntax.Binary)
			found = found || ok && (x.Op == syntax.KwIs || x.Op == syntax.NotIs || narrows(x))
			return !found
		})
		return found
	}
	return false
}

// valuesOf lists the values right inside of n for which the rest of n may tell a type.
func valuesOf(n syntax.Node) (out []syntax.Expr) {
	switch n := n.(type) {
	case *syntax.Arg:
		if n.X != nil && !n.Spread {
			out = append(out, n.X)
		}
	case *syntax.AssignStmt:
		out = append(out, n.Rhs...)
	case *syntax.Return:
		out = append(out, n.Results...)
	case *syntax.ArrayLit:
		out = append(out, n.Elems...)
	case *syntax.MapLit:
		out = append(out, n.Vals...)
	case *syntax.Field:
		if n.Default != nil {
			out = append(out, n.Default)
		}
	case *syntax.Binary:
		if n.Op != syntax.KwIs && n.Op != syntax.NotIs && n.Op != syntax.KwAs {
			out = append(out, n.Y)
		}
	}
	return out
}

// value accepts one of the first things that are offered in the place of x. Which one depends on
// the place: half of the times, one of the first three.
func (v *rewriter) value(s *cache.Snapshot, path string, x syntax.Expr) *rewrite {
	list := ide.Complete(s.WithEdited(s.File(path).Edited(x.Pos(), x.End(), ""), 2), path, x.Pos())
	var fit []ide.Choice
	if list != nil {
		for i, it := range list.Items {
			if list.Fits(i) && !strings.HasSuffix(it.Snippet, "($1)$0") { // the arguments of a call are to be written
				fit = append(fit, it)
			}
		}
	}
	if len(fit) == 0 {
		v.r.skip("nothing is known to fit, but for calls with arguments", 1)
		return nil
	}
	h := v.c.hash(fmt.Sprint(path, ":", x.Pos()))
	if h%2 == 0 {
		fit = fit[:min(3, len(fit))]
	}
	it := fit[int(h/2)%len(fit)]
	text := cmp.Or(it.Insert, it.Label)
	if it.Snippet != "" && expand(it.Snippet) != text {
		v.r.bad("the snippet and the text differ", place(v.c, path, s.File(path).Lines(), x.Pos()), "%s and %s", expand(it.Snippet), text)
	}
	what := "another name"
	switch {
	case strings.HasSuffix(text, "}"):
		what = "a literal"
	case it.Object() != nil:
		what = map[sema.Kind]string{sema.VarObj: "a variable", sema.ParamObj: "a variable", sema.FieldObj: "a field", sema.ConstObj: "a constant",
			sema.GlobalObj: "a variable", sema.FnObj: "a call", sema.MethodObj: "a call", sema.EnumValueObj: "a value of an enum"}[it.Object().Kind]
	}
	return &rewrite{what: what, path: path, P: int32(x.Pos()), E: int32(x.End()), text: text, none: "vjudge_none", edits: it.Edits}
}

// note prints one of many things that are worth a look.
func (v *rewriter) note(at, text string) {
	if v.c.hash(at)%200 == 0 {
		fmt.Printf("  see %s: %s\n", at, text)
	}
}
