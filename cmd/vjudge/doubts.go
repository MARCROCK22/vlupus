package main

import (
	"cmp"
	"fmt"
	"hash/fnv"
	"os"
	"os/exec"
	"path/filepath"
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

// doubt is a change that the parser of V takes for something else than what was there. Only
// its checker knows if V accepts it: it looks at a copy of the declaration, with the change
// and another name, that goes after the file.
type doubt struct {
	patch
	d     syntax.Stmt
	place string
	group string // of the syntax error of vlupus, if it says one
	shown string
	from  int // the line where the copy begins
	to    int
	ours  string // the first error of vlupus in the copy
	where string // the line of it
	of    *doubt // the one that it is asked for
	whole bool   // it goes in the file itself
}

// doubtful is a file with doubts. The copies go before the statements of a script, if it has
// them.
type doubtful struct {
	path, src string
	cut       int
	list      []*doubt
}

// with returns the file with other doubts.
func (f *doubtful) with(list []*doubt) *doubtful {
	c := *f
	c.list = list
	return &c
}

// trial is what V checks at once.
type trial struct {
	v      compiler
	s      *cache.Snapshot
	key    string
	target project.Target
	files  []*doubtful
	whole  []*doubtful
	// looks has the declarations that V looks at in a copy, and always what it says about
	// other places anyway.
	looks  map[syntax.Stmt]bool
	values map[syntax.Stmt]bool // it also looks at the values in it
	always map[said]bool
}

// ask lets V check the doubts of each package, several packages at a time.
func (j *changer) ask() error {
	cfg := project.Detect(j.c.root)
	s := cache.New(cfg)
	programs := map[string]*trial{}
	for _, f := range slices.Concat(j.doubts, j.whole) {
		_, pkg, _ := s.PackageOf(f.path)
		if pkg == nil {
			j.skip("doubts in files without a package", len(f.list))
			continue
		}
		t := cfg.Target.For(filepath.Base(f.path))
		if t.Define == "ownership" { // V builds another compiler for them, and it takes minutes
			j.skip("doubts in files for the checker of ownership", len(f.list))
			continue
		}
		key := fmt.Sprint(pkg.Key, t)
		if programs[key] == nil {
			programs[key] = &trial{s: s, key: pkg.Key, target: t, looks: map[syntax.Stmt]bool{}, values: map[syntax.Stmt]bool{}, always: map[said]bool{}}
		}
		if p := programs[key]; f.list[0].whole {
			p.whole = append(p.whole, f)
		} else {
			p.files = append(p.files, f)
		}
	}
	start := time.Now()
	work := make(chan *trial)
	var wg sync.WaitGroup
	for i := range runtime.GOMAXPROCS(0) {
		at := fmt.Sprintf("%s-copy%d", j.c.root, i)
		if out, err := exec.Command("cp", "-al", j.c.root, at).CombinedOutput(); err != nil {
			return fmt.Errorf("%w: %s", err, out)
		}
		wg.Go(func() {
			for p := range work {
				p.v = compiler{root: at, patience: 5 * time.Minute}
				start := time.Now()
				j.program(p)
				j.changed(p)
				if took := time.Since(start); took > 20*time.Second {
					fmt.Printf("%s takes %v\n", j.c.rel(p.key), took.Round(time.Second))
				}
			}
		})
	}
	for _, p := range programs {
		work <- p
	}
	close(work)
	wg.Wait()
	fmt.Printf("%d programs for the checker of V in %v\n", len(programs), time.Since(start).Round(time.Second))
	return nil
}

// planted is what V refuses in any function that it looks at, and plantedValue in any other
// value.
const planted, plantedValue = "zz_nothing", "zz_no_value"

// drop takes some doubts out of the files, and leaves the files that still have any.
func drop(files []*doubtful, gone func(x *doubt) bool) (left []*doubtful) {
	for _, f := range files {
		if f.list = slices.DeleteFunc(f.list, gone); len(f.list) > 0 {
			left = append(left, f)
		}
	}
	return left
}

// program judges the doubts in a program.
func (j *changer) program(p *trial) {
	var sound []*doubtful // an error of syntax may hide others
	for _, f := range p.files {
		sound = append(sound, f.with(slices.Clone(f.list)))
	}
	p.hear(drop(sound, func(x *doubt) bool { return x.group != "" }))
	p.files = drop(p.files, func(x *doubt) bool {
		if !x.refused() {
			j.skip("vlupus says nothing about another program, and the checker of V is not asked", 1)
		}
		return !x.refused()
	})
	if len(p.files) == 0 {
		return
	}
	// V refuses most of them at once.
	same := unchanged(p.files)
	var all []*doubtful
	for i, f := range p.files {
		all = append(all, f.with(slices.Concat(same[i].list, f.list)))
	}
	says, _ := j.look(p, all)
	for _, f := range same {
		for _, x := range f.list {
			p.looks[x.d] = says[x] == "" || strings.Contains(says[x], planted)
		}
	}
	p.files = drop(p.files, func(x *doubt) bool {
		if p.looks[x.d] && says[x] != "" {
			j.ok("V and vlupus refuse it: the checker of V", 1)
		}
		return p.looks[x.d] && says[x] != ""
	})
	if len(p.files) > 0 {
		j.control(p)
		j.decide(p, p.files)
	}
}

// changed asks V about the changes that go in the files themselves, one at a time.
func (j *changer) changed(p *trial) {
	if len(p.whole) == 0 {
		return
	}
	_, always := j.look(p, nil)
	refuses := func(f *doubtful, x *doubt, what string) bool {
		_, now := j.look(p, []*doubtful{f.with([]*doubt{x})})
		return slices.ContainsFunc(now, func(e said) bool {
			return strings.Contains(e.Message, what) && !slices.Contains(always, e)
		})
	}
	for _, f := range p.whole {
		x := f.list[0]
		switch {
		case refuses(f, x, ""):
			j.ok("V and vlupus refuse it: the checker of V", 1)
		case !refuses(f, f.plant(x), planted):
			j.skip("in a block that V does not look into, as a branch of `$if` for another system", 1)
		default:
			j.bad("V accepts "+x.group, x.place, "%s", x.shown)
		}
	}
}

// plant is the same change of a file, and something else that V refuses in the block of it, or
// in another function.
func (f *doubtful) plant(x *doubt) *doubt {
	c, text := *x, " "+planted+"()\n"
	at := blockAt(x.d, x.at, false)
	if !inFunction(x.d, x.at) {
		text = "\nfn zz_planted() {\n" + text + "}\n"
	}
	if at < 0 {
		at = f.cut
	}
	if at < x.end {
		c.at = min(at, x.at)
		c.text = text + f.src[c.at:x.at] + x.text
	} else {
		c.end = at
		c.text += f.src[x.end:at] + text
	}
	return &c
}

// inFunction reports whether an offset is in the body of a function.
func inFunction(d syntax.Node, off int) (yes bool) {
	syntax.Walk(d, func(n syntax.Node) bool {
		if f, ok := n.(*syntax.FnDecl); ok && f.Body != nil && f.Body.Pos() < off && off < f.Body.End() {
			yes = true
		}
		return !yes && n.Pos() <= off && off < n.End()
	})
	return yes
}

// unchanged has a copy of each declaration with doubts, but without the changes, and with what
// is planted in it or next to it.
func unchanged(files []*doubtful) (out []*doubtful) {
	for _, f := range files {
		c := f.with(nil)
		done := map[syntax.Stmt]bool{}
		for _, x := range f.list {
			if done[x.d] {
				continue
			}
			done[x.d] = true
			end := x.d.End()
			at, text := end, fmt.Sprintf("\nfn zz_planted%d_%d() {\n%s()\n}", f.hash(), end, planted)
			switch d := x.d.(type) {
			case *syntax.FnDecl:
				at, text = int(d.Body.P)+1, " "+planted+"()\n"
				end = at
			case *syntax.StructDecl:
				at, text = at-1, "\nzz_planted int = "+plantedValue+"()\n}"+text
			case *syntax.ConstDecl:
				text = fmt.Sprintf("\nconst zz_planted%d_%d = %s()", f.hash(), at, plantedValue) + text
			}
			c.list = append(c.list, &doubt{at: at, end: end, text: text, d: x.d})
		}
		out = append(out, c)
	}
	return out
}

// control lets V check the declarations without the changes, to know which ones it looks at,
// and does not refuse only because there are two.
func (j *changer) control(p *trial) {
	files := unchanged(p.files)
	for again := true; again; {
		again = false
		says, elsewhere := j.look(p, files)
		clear(p.looks)
		files = drop(files, func(x *doubt) bool {
			msg := says[x]
			p.values[x.d] = strings.Contains(msg, plantedValue)
			p.looks[x.d] = strings.Contains(msg, planted)
			gone := msg != "" && !p.looks[x.d]
			again = again || gone
			return gone
		})
		for _, e := range elsewhere {
			p.always[e] = true
		}
	}
	p.files = drop(p.files, func(x *doubt) bool {
		if !p.looks[x.d] {
			j.skip("in a declaration that V does not check alone", 1)
		}
		return !p.looks[x.d]
	})
}

// hear lets vlupus check the files with their copies, and leaves in each what it says.
func (p *trial) hear(files []*doubtful) {
	texts := map[string]string{}
	for _, f := range files {
		texts[f.path] = f.write()
	}
	now := p.s.WithEdits(texts)
	for _, f := range files {
		for _, x := range f.list {
			x.ours = ""
		}
		lines := strings.Split(now.File(f.path).Text(), "\n")
		for _, d := range ide.Diagnostics(now, f.path) {
			line, _ := now.File(f.path).Lines().Position(d.Span.Pos())
			if x := f.at(int(line) + 1); x != nil && x.ours == "" && d.Severity == sema.Error {
				x.ours, x.where = d.Code+": "+d.Msg, strings.TrimSpace(lines[line])
			}
		}
	}
}

// look lets V check the files with their copies. It returns what V says about each one, and
// about other places.
func (j *changer) look(p *trial, files []*doubtful) (says map[*doubt]string, elsewhere []said) {
	inCopy := func(path string) string { return p.v.root + strings.TrimPrefix(path, j.c.root) }
	says = map[*doubt]string{}
	at := map[string]*doubtful{}
	for _, f := range files {
		at[inCopy(f.path)] = f
		if err := cmp.Or(os.Remove(inCopy(f.path)), os.WriteFile(inCopy(f.path), []byte(f.write()), 0o644)); err != nil {
			j.bad("cannot ask V", j.c.rel(f.path), "%v", err)
		}
	}
	v := p.v.check(p.target, inCopy(p.key))
	for _, f := range files {
		if err := cmp.Or(os.Remove(inCopy(f.path)), os.Link(f.path, inCopy(f.path))); err != nil {
			j.bad("cannot ask V", j.c.rel(f.path), "%v", err)
		}
	}
	for _, e := range v.list {
		var x *doubt
		if f := at[e.File]; f != nil {
			x = f.at(e.Line)
		}
		switch {
		case e.Severity != "error":
		case x == nil:
			elsewhere = append(elsewhere, said{File: e.File, Message: e.Message})
		default:
			says[x] += e.Message + "\n"
		}
	}
	if v.late {
		v.loose += "it takes too long"
	}
	if v.loose != "" {
		elsewhere = append(elsewhere, said{Message: v.loose})
	}
	return says, elsewhere
}

// decide asks V about the doubts in some files, without those that it refuses, until it says
// nothing more. If it is about another place, it is because of one of those that are left.
func (j *changer) decide(p *trial, files []*doubtful) {
	for round := 0; ; round++ {
		n := 0
		for _, f := range files {
			n += len(f.list)
		}
		if n == 0 {
			return
		}
		if round == 30 {
			j.skip("V goes on saying something", n)
			return
		}
		says, elsewhere := j.look(p, files)
		elsewhere = slices.DeleteFunc(elsewhere, func(e said) bool { return p.always[e] })
		switch {
		case len(says) > 0 || n == 1 && len(elsewhere) > 0:
			files = drop(files, func(x *doubt) bool {
				refused := len(says) == 0 || says[x] != ""
				if refused {
					j.ok("V and vlupus refuse it: the checker of V", 1)
				}
				return refused
			})
		case len(elsewhere) == 0:
			p.hear(files) // without those that V refuses
			unread := j.unread(p, files)
			for _, f := range files {
				for _, x := range f.list {
					switch {
					case unread[x]:
						j.skip("in a block that V does not look into, as a branch of `$if` for another system", 1)
					case n > 1 && x.refused() && j.refusesAlone(p, f, x):
						j.ok("V and vlupus refuse it: the checker of V", 1)
					default:
						j.accepted(p, x)
					}
				}
			}
			return
		default:
			one, other := halves(files, n/2)
			j.decide(p, one)
			j.decide(p, other)
			return
		}
	}
}

// refused reports whether vlupus says an error.
func (x *doubt) refused() bool { return x.group != "" || x.ours != "" }

// refusesAlone asks V about only one: some odd changes make it end without a word of the others.
func (j *changer) refusesAlone(p *trial, f *doubtful, x *doubt) bool {
	says, elsewhere := j.look(p, []*doubtful{f.with([]*doubt{x})})
	return says[x] != "" || slices.ContainsFunc(elsewhere, func(e said) bool { return !p.always[e] })
}

// halves parts the doubts after the first n.
func halves(files []*doubtful, n int) (one, other []*doubtful) {
	for _, f := range files {
		k := min(len(f.list), n)
		n -= k
		if k > 0 {
			one = append(one, f.with(f.list[:k:k]))
		}
		if k < len(f.list) {
			other = append(other, f.with(f.list[k:]))
		}
	}
	return one, other
}

func (j *changer) accepted(p *trial, x *doubt) {
	unused := ""
	switch x.d.(type) {
	case *syntax.StructDecl:
		unused = "struct"
	case *syntax.ConstDecl:
		unused = "constant"
	}
	switch {
	case x.refused() && decided(x.d, x.at):
		j.skip(inMatch, 1)
	case x.group != "":
		j.bad("V accepts "+x.group, x.place, "%s", x.shown)
	case x.ours != "" && unused != "" && !p.values[x.d]:
		j.skip("V does not look at the values in a "+unused+" that nothing uses", 1)
	case x.ours != "":
		j.bad("V accepts "+x.what+": "+different.ReplaceAllString(x.ours, "_"), x.place, "%s (%s, in %s)", x.shown, x.ours, x.where)
	default:
		j.ok("V and vlupus accept another program", 1)
	}
}

// unread tells which of the changes that vlupus refuses are in a block that V does not look
// into: it says nothing of what is planted there.
func (j *changer) unread(p *trial, files []*doubtful) map[*doubt]bool {
	var asked []*doubtful
	for _, f := range files {
		c := f.with(nil)
		for _, x := range f.list {
			if at := blockAt(x.d, x.at, x.group == ""); at >= 0 && x.refused() {
				c.list = append(c.list, &doubt{at: at, end: at, text: " " + planted + "()\n", d: x.d, of: x})
			}
		}
		if len(c.list) > 0 {
			asked = append(asked, c)
		}
	}
	unread := map[*doubt]bool{}
	if len(asked) > 0 {
		says, _ := j.look(p, asked)
		for _, f := range asked {
			for _, x := range f.list {
				unread[x.of] = !strings.Contains(says[x], planted)
			}
		}
	}
	return unread
}

// blockAt returns where the innermost block around an offset begins, or -1. It may be the body
// of a function with something odd before it.
func blockAt(d syntax.Node, off int, body bool) int {
	at := -1
	if f, ok := d.(*syntax.FnDecl); ok && body && f.Body != nil {
		at = f.Body.Pos() + 1
	}
	syntax.Walk(d, func(n syntax.Node) bool {
		in := n.Pos() <= off && off < n.End()
		if b, ok := n.(*syntax.Block); ok && in {
			at = b.Pos() + 1
		}
		return in || n == d
	})
	return at
}

func (f *doubtful) hash() uint32 {
	h := fnv.New32a()
	h.Write([]byte(f.path))
	return h.Sum32()
}

// write returns the file with its copies. There is a function after each one, for V to
// notice that the copy is not closed, or that some of it is outside of the function.
func (f *doubtful) write() string {
	if x := f.list[0]; x.whole { // the only one
		x.from, x.to = 0, -1
		return f.src[:x.at] + x.text + f.src[x.end:]
	}
	var b strings.Builder
	b.WriteString(f.src[:f.cut])
	b.WriteString("\n\n")
	line := strings.Count(f.src[:f.cut], "\n") + 3
	for i, x := range f.list {
		text, _ := copyOf(f.src, x.d, x.patch, i)
		text += fmt.Sprintf("\n\npub fn zz_end%d_%d() {\n}", f.hash(), i)
		x.from = line
		line += strings.Count(text, "\n") + 2
		x.to = line - 1
		b.WriteString(text)
		b.WriteString("\n\n")
	}
	return b.String() + f.src[f.cut:]
}

// at returns the doubt whose copy has a line.
func (f *doubtful) at(line int) *doubt {
	i, there := slices.BinarySearchFunc(f.list, line, func(x *doubt, line int) int { return x.from - line })
	if !there {
		i--
	}
	if i < 0 || line > f.list[i].to {
		return nil
	}
	return f.list[i]
}

// copyOf writes a declaration with a change and another name. It is false if it cannot be
// twice in a program, or if the name is what changes.
func copyOf(src string, d syntax.Stmt, ch patch, n int) (string, bool) {
	from := d.Pos()
	list := []patch{ch}
	rename := func(id *syntax.Ident, by string) {
		list = append(list, patch{at: id.Pos(), end: id.End(), text: fmt.Sprintf(by, strings.TrimPrefix(id.Name, "@"), n)})
	}
	var out strings.Builder
	switch d := d.(type) {
	case *syntax.FnDecl:
		if d.Lang != "" || d.Body == nil || d.Comptime {
			return "", false
		}
		from = int(d.Sig.P)
		for _, a := range d.Attrs {
			if t := a.Text(src); strings.Contains(t, "noreturn") || strings.Contains(t, "unsafe") {
				out.WriteString(t)
				out.WriteByte('\n')
			}
		}
		switch id := d.Name; {
		case id.Name == "main" && d.Receiver == nil: // the only one that can return errors without saying it
			list = append(list, patch{at: id.Pos(), end: d.Sig.End(), text: fmt.Sprintf("main_zz%d() !", n)})
		case id.Name[0]|0x20 < 'a' && id.Name[0] != '_' && id.Name[0] != '@':
			list = append(list, patch{at: id.Pos(), end: id.End(), text: fmt.Sprintf("operator_zz%d", n)})
		default:
			rename(id, "%s_zz%d")
		}
	case *syntax.StructDecl:
		if d.Lang != "" {
			return "", false
		}
		rename(d.Name, "%szz%d")
	case *syntax.InterfaceDecl:
		if d.Lang != "" {
			return "", false
		}
		rename(d.Name, "%szz%d")
	case *syntax.EnumDecl:
		rename(d.Name, "%szz%d")
	case *syntax.TypeDecl:
		rename(d.Name, "%szz%d")
	case *syntax.ConstDecl:
		for _, c := range d.Specs {
			if c.Lang != "" {
				return "", false
			}
			rename(c.Name, "%s_zz%d")
		}
	default:
		return "", false
	}
	for _, c := range list[1:] {
		if ch.at < c.end && c.at < ch.end || ch.at < from {
			return "", false
		}
	}
	slices.SortStableFunc(list, func(a, b patch) int { return a.at - b.at })
	for _, c := range list {
		out.WriteString(src[from:c.at])
		out.WriteString(c.text)
		from = c.end
	}
	return out.String() + src[from:d.End()], true
}
