package main

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// errors compares what vlupus says that is wrong with what V says: about the code as it
// is, about the tests that V has for its own errors, and about code broken on purpose.
func init() {
	tracks["errors-mutants"] = mutations
	tracks["errors-edited"] = afterEdits
	tracks["errors"] = func(c *corpus, r *report) error {
		shops, err := workshops(c.root)
		if err != nil {
			return err
		}
		v := &oracle{v: compiler{root: c.root, longest: usual}, known: map[inquiry]*oneRuling{}, shops: make(chan *workshop, len(shops))}
		for _, w := range shops {
			v.shops <- w
		}
		asIs(c, r, v)
		return fixtures(c, r, v)
	}
}

// oracle remembers what V says about each program.
type oracle struct {
	v     compiler
	shops chan *workshop
	mu    sync.Mutex
	known map[inquiry]*oneRuling
}

type inquiry struct {
	target project.Target
	what   string
	flags  string
}

type oneRuling struct {
	once sync.Once
	ruling
}

func (a *oracle) check(t project.Target, what string, flags ...string) ruling {
	return a.once(inquiry{t, what, strings.Join(flags, " ")}, func() ruling { return a.v.check(t, what, flags...) })
}

// stops reports whether something in a program does not let V look into the functions of
// a file.
func (a *oracle) stops(s *cache.Snapshot, path string, t project.Target, what string, flags ...string) bool {
	v := a.once(inquiry{t, what, path}, func() ruling {
		w := <-a.shops
		defer func() { a.shops <- w }()
		head, tail := based(s, path)
		v, err := w.check(t, what, map[string]string{path: head + tail}, flags...)
		if err != nil {
			v.loose += err.Error()
		}
		return v
	})
	return !slices.ContainsFunc(v.list, func(x said) bool { return strings.Contains(x.Message, sentinel) })
}

func (a *oracle) once(q inquiry, f func() ruling) ruling {
	a.mu.Lock()
	n := a.known[q]
	if n == nil {
		n = &oneRuling{}
		a.known[q] = n
	}
	a.mu.Unlock()
	n.once.Do(func() { n.ruling = f() })
	return n.ruling
}

// skippedBefore are the folders that vcheck leaves out.
var skippedBefore = regexp.MustCompile(`testdata|/\.checks|checker/tests|parser/tests|v/slow_tests|gen/js/tests|preludes_js`)

// asIs analyzes every file for the platform that it is for, and for the most usual ones if
// they build it. V has to agree with all that is said.
func asIs(c *corpus, r *report, v *oracle) {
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
			var says ruling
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
				agree(c, r, s, path, d, says, "for "+os, func() bool { return v.stops(s, path, t, pkg.Key, vflags(s.File(path).Text())...) })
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

// agree looks for something that V says about what d is about. stops tells whether V
// looks at the functions of the file at all.
func agree(c *corpus, r *report, s *cache.Snapshot, path string, d sema.Diag, v ruling, where string, stops func() bool) bool {
	f := s.File(path)
	l := f.Lines()
	at, _ := l.Position(d.Span.Pos())
	line := int(at) + 1
	how := ""
	var first, near *said
	for i := range v.list {
		x := &v.list[i]
		if x.File != path {
			continue
		}
		if x.Line == line && (x.Severity == "error" || d.Severity != sema.Error) {
			how = "in the same line"
			break
		} else if x.Severity != "error" {
			continue
		}
		if off := l.Offset(uint32(x.Line-1), 0) + x.Col - 1; d.Code == "syntax" && d.Span.End() <= off && off <= len(f.Text()) && blank(f.Text()[d.Span.End():off]) {
			how = "about what is missing, which V says at what comes next"
		} else if sameName(d.Msg, x.Message) {
			how = "about the same name, which V does not say every time"
		}
		if first == nil || x.Line < first.Line {
			first = x
		}
		if near == nil || abs(x.Line-line) < abs(near.Line-line) {
			near = x
		}
	}
	if how != "" {
		r.ok("reports that V agrees with, "+how, 1)
		return true
	}
	if elsewhere.MatchString(f.Text()) {
		r.skip("reports about files with a `#line`, for which V says other places", 1)
		return false
	} else if d.Code == "syntax" && first != nil && first.Line < line {
		r.skip("errors of syntax after the one where V stops", 1)
		return false
	} else if from := functionAt(f, d.Span.Pos()); slices.ContainsFunc(v.list, func(x said) bool {
		return x.File == path && x.Line < line && halts.MatchString(x.Message) && l.Offset(uint32(x.Line-1), 0) >= from
	}) {
		r.skip("reports about the rest of a function, where V stops at a name that does not exist", 1)
		return false
	} else if d.Code != "syntax" && stops() {
		r.skip("reports about files that V does not check, because of what is wrong before", 1)
		return false
	}
	says := "V accepts the file"
	if near != nil {
		says = fmt.Sprintf("V says at %d:%d: %s", near.Line, near.Col, near.Message)
	} else if v.late {
		says = "V does not finish"
	} else if v.loose != "" {
		says = "V says: " + v.loose
	}
	r.bad("false: "+d.Code+": "+general(d.Msg), place(c, path, l, d.Span.Pos()), "%s, %s. %s", d.Msg, where, says)
	return false
}

// halts tells the errors of V after which it does not look at the rest of the function.
var halts = regexp.MustCompile("^undefined (variable|ident)")

// functionAt returns where the function that has a place of a file begins, or 0.
func functionAt(f *cache.File, off int) int {
	for _, d := range f.Unit().File.Decls {
		if d, ok := d.(*syntax.FnDecl); ok && d.Pos() <= off && off < d.End() {
			return d.Pos()
		}
	}
	return 0
}

// blank reports whether there are only comments in a text.
func blank(text string) bool {
	for line := range strings.Lines(text) {
		if code, _, _ := strings.Cut(line, "//"); strings.TrimSpace(code) != "" {
			return false
		}
	}
	return true
}

// undefined and noMember find the name that a message says that does not exist.
var (
	undefined = regexp.MustCompile("^(?:undefined|unknown) (?:name|ident:|identifier|variable:?|function:|type) `?([\\w.]+)`?")
	isType    = regexp.MustCompile("^`(\\w+)` is a type, not a value$")
	noMember  = regexp.MustCompile("(?:unknown method or field: `(?:[^`]*\\.)?|has no (?:property|field or method|field named|field) `)(\\w+)`")
)

// sameName reports whether two messages say that the same name does not exist.
func sameName(a, b string) bool {
	a = isType.ReplaceAllString(a, "undefined name `$1`") // V does not tell them apart
	return slices.ContainsFunc([]*regexp.Regexp{undefined, noMember}, func(r *regexp.Regexp) bool {
		x, y := r.FindStringSubmatch(a), r.FindStringSubmatch(b)
		return x != nil && y != nil && x[1] == y[1]
	})
}

func abs(n int) int { return max(n, -n) }

var quoted = regexp.MustCompile("`[^`]*`|'[^']*'|\"[^\"]*\"|[0-9]+")

// general takes the names and numbers out of a message.
func general(msg string) string { return quoted.ReplaceAllString(msg, "`_`") }

// located finds what V says in the output that its tests expect.
var located = regexp.MustCompile(`(?m)^(\S+\.vv?):([0-9]+):([0-9]+): (error|warning|notice|cgen error|builder error|parser error|checker error): (.*)$`)

// fixtures compares the errors in the code that V is tested with. Each has the output of V
// next to it, but only for some options, so V is asked too.
func fixtures(c *corpus, r *report, v *oracle) error {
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
			if agree(c, r, s, path, d, says, "in a fixture", func() bool { return v.stops(s, path, s.Config.Target, path) }) {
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
