package main

import (
	"cmp"
	"fmt"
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
	change
	d     syntax.Stmt
	place string
	group string // of the syntax error of vlupus, if it says one
	shown string
	from  int // the line where the copy begins
	to    int
	ours  string // the first error of vlupus in the copy
}

// doubtful is a file with doubts.
type doubtful struct {
	path, src string
	list      []*doubt
}

// program is what V checks at once.
type program struct {
	v      compiler
	s      *cache.Snapshot
	key    string
	target project.Target
	files  []*doubtful
	// looks has the declarations that V looks at in a copy, and always what it says about
	// other places anyway.
	looks  map[syntax.Stmt]bool
	always map[said]bool
}

// ask lets V check the doubts of each package, several packages at a time.
func (j *changer) ask() error {
	cfg := project.Detect(j.c.root)
	s := cache.New(cfg)
	programs := map[string]*program{}
	for _, f := range j.doubts {
		_, pkg, _ := s.PackageOf(f.path)
		if pkg == nil {
			j.skip("doubts in files without a package", len(f.list))
			continue
		}
		t := cfg.Target.For(filepath.Base(f.path))
		key := fmt.Sprint(pkg.Key, t)
		if programs[key] == nil {
			programs[key] = &program{s: s, key: pkg.Key, target: t, looks: map[syntax.Stmt]bool{}, always: map[said]bool{}}
		}
		programs[key].files = append(programs[key].files, f)
	}
	start := time.Now()
	work := make(chan *program)
	var wg sync.WaitGroup
	for i := range runtime.GOMAXPROCS(0) {
		at := fmt.Sprintf("%s-copy%d", j.c.root, i)
		if out, err := exec.Command("cp", "-al", j.c.root, at).CombinedOutput(); err != nil {
			return fmt.Errorf("%w: %s", err, out)
		}
		wg.Go(func() {
			for p := range work {
				p.v = compiler{at}
				j.control(p)
				p.hear(p.files)
				j.decide(p, p.files)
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

// planted is what V refuses in any function that it looks at.
const planted = "zz_nothing()"

// control lets V check a copy of each declaration without the changes, to know which ones it
// looks at, and does not refuse only because there are two.
func (j *changer) control(p *program) {
	var files []*doubtful
	for _, f := range p.files {
		c := &doubtful{path: f.path, src: f.src}
		done := map[syntax.Stmt]bool{}
		for _, x := range f.list {
			if done[x.d] {
				continue
			}
			done[x.d] = true
			same := change{at: x.d.End(), end: x.d.End()}
			if d, ok := x.d.(*syntax.FnDecl); ok {
				at := int(d.Body.P) + 1
				same = change{planted, at, at, " " + planted + "\n"}
			}
			c.list = append(c.list, &doubt{change: same, d: x.d})
		}
		files = append(files, c)
	}
	for again := true; again; {
		again = false
		says, elsewhere := j.look(p, files)
		clear(p.looks)
		for _, f := range files {
			f.list = slices.DeleteFunc(f.list, func(x *doubt) bool {
				msg := says[x]
				p.looks[x.d] = (msg != "") == (x.what == planted) && (msg == "" || strings.Contains(msg, "zz_nothing"))
				gone := msg != "" && !p.looks[x.d]
				again = again || gone
				return gone
			})
		}
		for _, e := range elsewhere {
			p.always[e] = true
		}
	}
	files = nil
	for _, f := range p.files {
		f.list = slices.DeleteFunc(f.list, func(x *doubt) bool {
			if !p.looks[x.d] {
				j.skip("in a declaration that V does not check alone", 1)
			}
			return !p.looks[x.d]
		})
		if len(f.list) > 0 {
			files = append(files, f)
		}
	}
	p.files = files
}

// hear lets vlupus check the files with their copies, and leaves in each what it says.
func (p *program) hear(files []*doubtful) {
	texts := map[string]string{}
	for _, f := range files {
		texts[f.path] = f.write()
	}
	now := p.s.WithEdits(texts)
	for _, f := range files {
		for _, x := range f.list {
			x.ours = ""
		}
		for _, d := range ide.Diagnostics(now, f.path) {
			line, _ := now.File(f.path).Lines().Position(d.Span.Pos())
			if x := f.at(int(line) + 1); x != nil && x.ours == "" && d.Severity == sema.Error {
				x.ours = d.Code + ": " + d.Msg
			}
		}
	}
}

// look lets V check the files with their copies. It returns what V says first about each
// one, and about other places.
func (j *changer) look(p *program, files []*doubtful) (says map[*doubt]string, elsewhere []said) {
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
		case e.Message == "script mode started here" && x != nil: // and all that is after it is refused
			says[x] = e.Message
		case e.Severity != "error" || e.Message == "all definitions must occur before code in script mode":
		case x == nil:
			elsewhere = append(elsewhere, said{File: e.File, Message: e.Message})
		case says[x] == "":
			says[x] = e.Message
		}
	}
	if v.loose != "" {
		elsewhere = append(elsewhere, said{Message: v.loose})
	}
	return says, elsewhere
}

// decide asks V about the doubts in some files, without those that it refuses, until it says
// nothing more. If it is about another place, it is because of one of those that are left.
func (j *changer) decide(p *program, files []*doubtful) {
	for round := 0; len(files) > 0; round++ {
		says, elsewhere := j.look(p, files)
		var left []*doubtful
		n := 0
		for _, f := range files {
			f.list = slices.DeleteFunc(f.list, func(x *doubt) bool {
				if says[x] != "" {
					j.refused(x, says[x])
				}
				return says[x] != ""
			})
			if len(f.list) > 0 {
				left = append(left, f)
				n += len(f.list)
			}
		}
		elsewhere = slices.DeleteFunc(elsewhere, func(e said) bool { return p.always[e] })
		switch files = left; {
		case n == 0 || len(says) > 0 && round < 30:
		case len(says) > 0:
			j.skip("V goes on saying something", n)
			return
		case len(elsewhere) == 0:
			p.hear(files) // without those that V refuses
			for _, f := range files {
				for _, x := range f.list {
					j.accepted(x)
				}
			}
			return
		case n == 1:
			j.refused(files[0].list[0], elsewhere[0].Message)
			return
		default:
			one, other := j.halves(files)
			j.decide(p, one)
			j.decide(p, other)
			return
		}
	}
}

// halves parts the doubts, without those that vlupus says nothing about.
func (j *changer) halves(files []*doubtful) (one, other []*doubtful) {
	n := 0
	for _, f := range files {
		f.list = slices.DeleteFunc(f.list, func(x *doubt) bool {
			if x.group == "" && x.ours == "" {
				j.skip("vlupus says nothing, and V something about another place", 1)
				return true
			}
			return false
		})
		n += len(f.list)
	}
	taken := 0
	for _, f := range files {
		k := min(len(f.list), max(0, n/2-taken))
		taken += k
		if k > 0 {
			one = append(one, &doubtful{path: f.path, src: f.src, list: f.list[:k:k]})
		}
		if k < len(f.list) {
			other = append(other, &doubtful{path: f.path, src: f.src, list: f.list[k:]})
		}
	}
	return one, other
}

func (j *changer) refused(x *doubt, msg string) {
	if x.group != "" || x.ours != "" {
		j.ok("V and vlupus refuse it: the checker of V", 1)
	} else {
		j.skip("only the checker of V refuses it: "+different.ReplaceAllString(strings.TrimSpace(msg), "_"), 1)
	}
}

func (j *changer) accepted(x *doubt) {
	switch {
	case x.group != "":
		j.bad("V accepts "+x.group, x.place, "%s", x.shown)
	case x.ours != "":
		j.bad("V accepts "+x.what+": "+different.ReplaceAllString(x.ours, "_"), x.place, "%s", x.shown)
	default:
		j.ok("V and vlupus accept another program", 1)
	}
}

// write returns the file with its copies.
func (f *doubtful) write() string {
	var b strings.Builder
	b.WriteString(f.src + "\n\n")
	line := strings.Count(f.src, "\n") + 3
	for i, x := range f.list {
		text, _ := copyOf(f.src, x.d, x.change, i)
		x.from = line
		line += strings.Count(text, "\n") + 2
		x.to = line - 1
		b.WriteString(text + "\n\n")
	}
	return b.String()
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
func copyOf(src string, d syntax.Stmt, ch change, n int) (string, bool) {
	from := d.Pos()
	list := []change{ch}
	rename := func(id *syntax.Ident, by string) {
		list = append(list, change{at: id.Pos(), end: id.End(), text: fmt.Sprintf(by, strings.TrimPrefix(id.Name, "@"), n)})
	}
	kept := ""
	switch d := d.(type) {
	case *syntax.FnDecl:
		if d.Lang != "" || d.Body == nil || d.Comptime {
			return "", false
		}
		from = int(d.Sig.P)
		for _, a := range d.Attrs {
			if t := a.Text(src); strings.Contains(t, "noreturn") || strings.Contains(t, "unsafe") {
				kept += t + "\n"
			}
		}
		switch id := d.Name; {
		case id.Name == "main" && d.Receiver == nil: // the only one that can return errors without saying it
			list = append(list, change{at: id.Pos(), end: d.Sig.End(), text: fmt.Sprintf("main_zz%d() !", n)})
		case id.Name[0]|0x20 < 'a' && id.Name[0] != '_' && id.Name[0] != '@':
			list = append(list, change{at: id.Pos(), end: id.End(), text: fmt.Sprintf("operator_zz%d", n)})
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
	slices.SortStableFunc(list, func(a, b change) int { return a.at - b.at })
	var out strings.Builder
	out.WriteString(kept)
	for _, c := range list {
		out.WriteString(src[from:c.at] + c.text)
		from = c.end
	}
	return out.String() + src[from:d.End()], true
}
