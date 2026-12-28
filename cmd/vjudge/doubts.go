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
	refused   map[*doubt]string // what V said about them last
}

// ask lets V check the doubts of each package, several packages at a time.
func (j *changer) ask() error {
	cfg := project.Detect(j.c.root)
	s := cache.New(cfg)
	type program struct {
		key    string
		target project.Target
		files  []*doubtful
	}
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
			programs[key] = &program{key: pkg.Key, target: t}
		}
		programs[key].files = append(programs[key].files, f)
	}
	work := make(chan *program)
	var wg sync.WaitGroup
	for i := range runtime.GOMAXPROCS(0) {
		at := fmt.Sprintf("%s-copy%d", j.c.root, i)
		if out, err := exec.Command("cp", "-al", j.c.root, at).CombinedOutput(); err != nil {
			return fmt.Errorf("%w: %s", err, out)
		}
		wg.Go(func() {
			v := compiler{at}
			for p := range work {
				j.decide(v, s, p.key, p.target, p.files)
			}
		})
	}
	for _, p := range programs {
		work <- p
	}
	close(work)
	wg.Wait()
	return nil
}

// planted is what V refuses in any function that it looks at.
const planted = "zz_nothing()"

// decide asks V about the doubts in some files, until it says nothing more about them.
func (j *changer) decide(v compiler, s *cache.Snapshot, key string, t project.Target, files []*doubtful) {
	inCopy := func(path string) string { return v.root + strings.TrimPrefix(path, j.c.root) }
	for _, f := range files {
		plant(f)
	}
	for round := 0; ; round++ {
		texts := map[string]string{}
		for _, f := range files {
			texts[f.path] = f.write()
			if err := cmp.Or(os.Remove(inCopy(f.path)), os.WriteFile(inCopy(f.path), []byte(texts[f.path]), 0o644)); err != nil {
				j.bad("cannot ask V", j.c.rel(f.path), "%v", err)
				return
			}
		}
		says := v.check(t, inCopy(key))
		now := s.WithEdits(texts)
		again := false
		for _, f := range files {
			if err := cmp.Or(os.Remove(inCopy(f.path)), os.Link(f.path, inCopy(f.path))); err != nil {
				j.bad("cannot ask V", j.c.rel(f.path), "%v", err)
			}
			for _, d := range ide.Diagnostics(now, f.path) {
				if d.Severity != sema.Error {
					continue
				}
				line, _ := now.File(f.path).Lines().Position(d.Span.Pos())
				if x := f.at(int(line) + 1); x != nil && x.ours == "" {
					x.ours = d.Code + ": " + d.Msg
				}
			}
			f.refused = map[*doubt]string{}
			for _, e := range says.list {
				if x := f.at(e.Line); x != nil && e.Severity == "error" && e.File == inCopy(f.path) && f.refused[x] == "" {
					f.refused[x] = e.Message
				}
			}
			f.list = slices.DeleteFunc(f.list, func(x *doubt) bool {
				msg, no := f.refused[x]
				if !no || x.what == planted {
					return false
				}
				again = true
				if x.ours != "" {
					j.ok("V and vlupus refuse it: the checker of V", 1)
				} else {
					j.skip("only the checker of V refuses it: "+different.ReplaceAllString(msg, "_"), 1)
				}
				return true
			})
		}
		if !again || round == 9 {
			for _, f := range files {
				j.accepted(f, says.loose)
			}
			return
		}
	}
}

// accepted judges the doubts in a file that V says nothing about.
func (j *changer) accepted(f *doubtful, loose string) {
	looks := map[syntax.Stmt]bool{}
	for x := range f.refused {
		looks[x.d] = true
	}
	for _, x := range f.list {
		_, isFn := x.d.(*syntax.FnDecl)
		switch {
		case x.what == planted:
		case isFn && !looks[x.d]:
			j.skip("in a function that V does not check here", 1)
		case loose != "":
			j.skip("V says more: "+different.ReplaceAllString(strings.TrimSpace(loose), "_"), 1)
		case x.group != "":
			j.bad("V accepts "+x.group, x.place, "%s", x.shown)
		case x.ours != "":
			j.bad("V accepts "+x.what+": "+different.ReplaceAllString(x.ours, "_"), x.place, "%s", x.shown)
		default:
			j.ok("V and vlupus accept another program", 1)
		}
	}
}

// plant adds a copy of each function where V has to say something if it looks at it.
func plant(f *doubtful) {
	done := map[syntax.Stmt]bool{}
	for _, x := range f.list {
		if d, ok := x.d.(*syntax.FnDecl); ok && !done[d] {
			done[d] = true
			at := int(d.Body.P) + 1
			f.list = append(f.list, &doubt{change: change{planted, at, at, " " + planted + "\n"}, d: d})
		}
	}
}

// write returns the file with its copies.
func (f *doubtful) write() string {
	var b strings.Builder
	b.WriteString(f.src + "\n\n")
	line := strings.Count(f.src, "\n") + 3
	for i, x := range f.list {
		text, _ := copyOf(f.src, x.d, x.change, i)
		x.from, x.ours = line, ""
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
