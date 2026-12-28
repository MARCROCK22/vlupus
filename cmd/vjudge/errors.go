package main

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

// errors compares what vlupus says that is wrong with what V says: about the code as it
// is, about the tests that V has for its own errors, and about code broken on purpose.
func init() {
	tracks["errors-mutants"] = mutations
	tracks["errors"] = func(c *corpus, r *report) error {
		v := &asked{v: compiler{root: c.root}, known: map[question]*answer{}}
		start := time.Now()
		took := func(what string) {
			fmt.Printf("%s: %v\n", what, time.Since(start).Round(time.Second))
			start = time.Now()
		}
		asIs(c, r, v)
		took("files as they are")
		err := fixtures(c, r, v)
		took("fixtures")
		afterEdits(c, r)
		took("after edits")
		return err
	}
}

// asked remembers what V says about each program.
type asked struct {
	v     compiler
	mu    sync.Mutex
	known map[question]*answer
}

type question struct {
	target project.Target
	what   string
	flags  string
}

type answer struct {
	once sync.Once
	verdict
}

func (a *asked) check(t project.Target, what string, flags ...string) verdict {
	q := question{t, what, strings.Join(flags, " ")}
	a.mu.Lock()
	n := a.known[q]
	if n == nil {
		n = &answer{}
		a.known[q] = n
	}
	a.mu.Unlock()
	n.once.Do(func() { n.verdict = a.v.check(t, what, flags...) })
	return n.verdict
}

// skippedBefore are the folders that vcheck leaves out.
var skippedBefore = regexp.MustCompile(`testdata|/\.checks|checker/tests|parser/tests|v/slow_tests|gen/js/tests|preludes_js`)

// asIs analyzes every file for the platform that it is for, and for the most usual ones if
// they build it. V has to agree with all that is said.
func asIs(c *corpus, r *report, v *asked) {
	for _, os := range []string{"linux", "windows", "macos"} {
		cfg := project.Detect(c.root)
		cfg.Target.OS = os
		s := cache.New(cfg)
		c.each(func(path string) {
			t := cfg.Target.For(filepath.Base(path))
			if os != "linux" && t != cfg.Target {
				return
			}
			_, pkg, _ := s.PackageOf(path)
			if pkg == nil {
				r.bad("no package", c.rel(path), "for %s", os)
				return
			}
			found := ide.Diagnostics(s, path)
			if s.Check(path).Silent() {
				r.skip("files that vlupus says nothing about, for "+os, 1)
			}
			var says verdict
			if folder := skippedBefore.FindString("/" + c.rel(path)); len(found) > 0 || os == "linux" && folder != "" {
				says = v.check(t, pkg.Key, vflags(s.File(path).Text())...)
				if folder != "" && os == "linux" {
					rejected := "accepts"
					if slices.ContainsFunc(says.list, func(x said) bool { return x.File == path && x.Severity == "error" }) {
						rejected = "rejects"
					} else if slices.ContainsFunc(says.list, func(x said) bool { return x.Severity == "error" }) || says.loose != "" {
						rejected = "rejects the program of"
					}
					r.ok("files of "+strings.Trim(folder, "/")+" that V "+rejected, 1)
				}
			}
			for _, d := range found {
				agree(c, r, s, path, d, says, "for "+os)
			}
			if len(found) == 0 {
				r.ok("files without reports for "+os, 1)
			}
		})
	}
}

// vflags returns the options that a test asks for.
func vflags(src string) (out []string) {
	for line := range strings.Lines(src) {
		if flags, ok := strings.CutPrefix(line, "// vtest vflags:"); ok {
			out = strings.Fields(flags)
		}
	}
	return out
}

// agree looks for something that V says in the line of d.
func agree(c *corpus, r *report, s *cache.Snapshot, path string, d sema.Diag, v verdict, where string) bool {
	l := s.File(path).Lines()
	at, _ := l.Position(d.Span.Pos())
	line := int(at) + 1
	near := -1
	for i, x := range v.list {
		if x.File != path {
			continue
		}
		if x.Line == line && (x.Severity == "error" || d.Severity != sema.Error) {
			r.ok("reports that V agrees with", 1)
			return true
		}
		if x.Severity == "error" && (near < 0 || abs(x.Line-line) < abs(v.list[near].Line-line)) {
			near = i
		}
	}
	says := "V accepts the file"
	if near >= 0 {
		says = fmt.Sprintf("V says at %d:%d: %s", v.list[near].Line, v.list[near].Col, v.list[near].Message)
	} else if v.late {
		says = "V does not finish"
	} else if v.loose != "" {
		says = "V says: " + v.loose
	}
	r.bad("false: "+d.Code+": "+general(d.Msg), place(c, path, l, d.Span.Pos()), "%s, %s. %s", d.Msg, where, says)
	return false
}

func abs(n int) int { return max(n, -n) }

var quoted = regexp.MustCompile("`[^`]*`|'[^']*'|\"[^\"]*\"|[0-9]+")

// general takes the names and numbers out of a message.
func general(msg string) string { return quoted.ReplaceAllString(msg, "`_`") }

// located finds what V says in the output that its tests expect.
var located = regexp.MustCompile(`(?m)^(\S+\.vv?):([0-9]+):([0-9]+): (error|warning|notice|cgen error|builder error|parser error|checker error): (.*)$`)

// fixtures compares the errors in the code that V is tested with. Each has the output of V
// next to it, but only for some options, so V is asked too.
func fixtures(c *corpus, r *report, v *asked) error {
	all, err := open(c.root, "1/1", ".vv")
	if err != nil {
		return err
	}
	tests := slices.DeleteFunc(all.files, func(path string) bool { return !c.mine(c.rel(path)) }) // most are in the same folder
	s := cache.New(project.Detect(c.root))
	cache.Parallel(len(tests), func(i int) {
		path := tests[i]
		in := s.Check(path)
		if in == nil {
			r.bad("no package", c.rel(path), "")
			return
		}
		says := v.check(s.Config.Target, path)
		says.list = slices.Clone(says.list)
		outs, _ := filepath.Glob(strings.TrimSuffix(path, ".vv") + "*.out")
		for _, p := range outs {
			text, _ := os.ReadFile(p)
			for _, m := range located.FindAllStringSubmatch(string(text), -1) {
				x := said{File: filepath.Join(c.root, m[1]), Severity: m[4], Message: m[5]}
				fmt.Sscan(m[2], &x.Line)
				fmt.Sscan(m[3], &x.Col)
				if !strings.Contains(m[1], "/") {
					x.File = filepath.Join(filepath.Dir(path), m[1])
				}
				if x.Severity != "warning" && x.Severity != "notice" {
					x.Severity = "error"
				}
				if !slices.Contains(says.list, x) {
					says.list = append(says.list, x)
				}
			}
		}
		lines := map[int]bool{}
		f := s.File(path)
		for _, d := range slices.Concat(syntaxOf(f), s.Problems(path)) {
			if agree(c, r, s, path, d, says, "in a fixture") {
				line, _ := f.Lines().Position(d.Span.Pos())
				lines[int(line)+1] = true
			}
		}
		told := map[string]bool{}
		for _, x := range says.list {
			key := fmt.Sprint(x.Line, general(x.Message))
			if x.File != path || x.Severity != "error" || told[key] {
				continue
			}
			told[key] = true
			if lines[x.Line] {
				r.ok("errors of the fixtures reported", 1)
			} else {
				r.miss("fixture: "+general(x.Message), fmt.Sprintf("%s:%d:%d", c.rel(path), x.Line, x.Col), "%s", x.Message)
			}
		}
	})
	return nil
}

func syntaxOf(f *cache.File) (out []sema.Diag) {
	for _, e := range f.SyntaxErrors() {
		out = append(out, sema.Diag{Severity: sema.Error, Code: "syntax", Msg: e.Msg})
		out[len(out)-1].Span.P, out[len(out)-1].Span.E = e.Pos, e.End
	}
	return out
}
