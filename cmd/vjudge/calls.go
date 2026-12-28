package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// complete-calls compares the signature that is shown at the beginning and at the end of
// every argument of every call with what V says of the call, by a V that has
// complete-calls.v.
func init() {
	tracks["complete-calls"] = func(c *corpus, r *report) error {
		base := cache.New(project.Detect(c.root))
		var asked, compared time.Duration
		var mu sync.Mutex
		list := programs(c, base)
		cache.Parallel(len(list), func(i int) {
			start := time.Now()
			said := askCalls(c, list[i])
			between := time.Now()
			for _, path := range list[i].files {
				(&caller{c: c, r: r, path: path, s: base}).file(said[path])
			}
			mu.Lock()
			asked += between.Sub(start)
			compared += time.Since(between)
			mu.Unlock()
		})
		fmt.Printf("  %d programs, V took %v and the server %v\n", len(list), asked.Round(time.Second), compared.Round(time.Second))
		return nil
	}
}

// program is what V checks at once: a folder, or some files of it.
type program struct {
	input []string
	files []string // those of the part
}

// programs groups the files of the part. The tests of a folder go together.
func programs(c *corpus, s *cache.Snapshot) (out []program) {
	at := map[string]int{}
	for _, path := range c.files {
		key, input := path, path
		if _, p, _ := s.PackageOf(path); p != nil && p.Key != path {
			key, input = p.Key, p.Key
		} else if strings.HasSuffix(path, "_test.v") || strings.HasSuffix(path, "_test.c.v") {
			key = filepath.Dir(path) + " tests"
		}
		i, ok := at[key]
		if !ok {
			i = len(out)
			at[key] = i
			out = append(out, program{})
		}
		if len(out[i].input) == 0 || out[i].input[0] != input {
			out[i].input = append(out[i].input, input)
		}
		out[i].files = append(out[i].files, path)
	}
	return out
}

// said is a call as V sees it. sign is nil if it does not know what is called.
type said struct {
	from int
	args [][2]int
	name string // with the module and the type
	sign []string
}

// askCalls returns the calls that V sees in each file that it reads, by where they end.
func askCalls(c *corpus, p program) map[string]map[int]said {
	out := map[string]map[int]said{}
	questions := make([]string, len(p.files))
	for i, path := range p.files {
		questions[i] = c.rel(path) + ":1:fn^0"
	}
	args := append([]string{"-check", "-line-info", strings.Join(questions, "\t") + "\t" + questions[0]}, p.input...)
	cmd := exec.Command(filepath.Join(c.root, "vcalls"), args...)
	cmd.Dir = c.root
	text, _ := cmd.Output()
	answered := false
	for line := range strings.Lines(string(text)) {
		n, calls, _ := strings.Cut(strings.TrimSuffix(line, "\n"), "\t")
		i, err := strconv.Atoi(n)
		if err != nil || i >= len(p.files) {
			continue
		}
		answered = true
		if calls == "" { // it is not part of the program, or calls nothing
			continue
		}
		in := map[int]said{}
		for call := range strings.SplitSeq(calls, "\x01") {
			parts := strings.Split(call, "\x02")
			var skipped bool
			var from, end int
			var spans string
			if k, _ := fmt.Sscan(parts[0], &skipped, &from, &end, &spans); k < 3 || len(parts) < 3 {
				continue
			}
			if _, ok := in[end]; ok {
				continue // it was seen before the branches that are not built
			}
			x := said{from: from, name: parts[1]}
			for span := range strings.SplitSeq(spans, ",") {
				var a [2]int
				if k, _ := fmt.Sscanf(span, "%d-%d", &a[0], &a[1]); k == 2 {
					x.args = append(x.args, a)
				}
			}
			if len(parts) == 5 {
				x.sign = parts[2:]
			}
			in[end] = x
		}
		out[p.files[i]] = in
	}
	if !answered && len(p.input) > 1 { // one of them has the fault
		for _, path := range p.files {
			for k, v := range askCalls(c, program{[]string{path}, []string{path}}) {
				out[k] = v
			}
		}
	}
	return out
}

// caller asks for the signatures of a file.
type caller struct {
	c    *corpus
	r    *report
	path string
	s    *cache.Snapshot
	src  string
}

func (t *caller) file(calls map[int]said) {
	text, err := os.ReadFile(t.path)
	if err != nil {
		t.r.bad("unreadable", t.c.rel(t.path), "%v", err)
		return
	}
	t.src = string(text)
	t.s = t.s.WithOpen(t.path, t.src, 1)
	in := t.s.Check(t.path)
	if in == nil {
		t.r.bad("no analysis", t.c.rel(t.path), "")
		return
	}
	in.Diags()
	seen := map[int]bool{}
	for _, d := range in.Unit.File.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			if x, ok := n.(*syntax.Call); ok {
				seen[x.End()] = true
				t.call(x, calls)
			}
			return true
		})
	}
	for end, x := range calls {
		if !seen[end] {
			t.r.bad("V sees a call", t.where(x.from), "%s: %s", x.name, around(t.src, syntax.Span{P: int32(x.from), E: int32(max(x.from, end))}))
		}
	}
}

func (t *caller) where(off int) string {
	return place(t.c, t.path, t.s.File(t.path).Lines(), off)
}

func (t *caller) call(x *syntax.Call, calls map[int]said) {
	where, line := t.where(int(x.LParen)), around(t.src, syntax.Span{P: int32(x.Fn.Pos()), E: int32(x.Fn.End())})
	defer func() {
		if e := recover(); e != nil {
			t.r.bad("panic", where, "%v", e)
		}
	}()
	v, ok := calls[x.End()]
	places := []int{int(x.LParen) + 1}
	for _, a := range x.Args {
		places = append(places, a.Pos(), a.End())
	}
	slices.Sort(places)
	for _, off := range slices.Compact(places) {
		got := ide.SignatureHelp(t.s, t.path, off)
		switch {
		case calls == nil:
			t.r.skip("V does not check the file", 1)
			continue
		case !ok:
			t.r.skip("V sees no call", 1)
			continue
		case v.sign == nil && got == nil:
			t.r.skip("neither knows what is called", 1)
			continue
		case v.sign == nil:
			t.r.skip("V does not know what is called", 1)
			continue
		case got == nil:
			t.r.bad("nothing is shown", where, "V says %s(%s): %s", v.name, strings.ReplaceAll(v.sign[1], "\x03", ", "), line)
			return
		}
		if why, detail := compareCall(got, v, off); why != "" {
			t.r.bad(why, where, "V says %s(%s)%s, the server %s, %s: %s", v.name, strings.ReplaceAll(v.sign[1], "\x03", ", "), v.sign[2], got.Label, detail, line)
			return
		}
		t.r.ok("places in calls", 1)
	}
}

// compareCall tells what is wrong in a signature.
func compareCall(got *ide.Signature, v said, off int) (why, detail string) {
	name, _, _ := strings.Cut(strings.TrimPrefix(got.Label, "fn "), "(")
	if name != v.sign[0] {
		return "another function", ""
	}
	var params []string
	if v.sign[1] != "" {
		params = strings.Split(v.sign[1], "\x03")
	}
	if len(params) != len(got.Params) {
		return "the number of parameters", ""
	}
	for i, p := range got.Params {
		have, want := got.Label[p[0]:p[1]], params[i]
		if !sameParam(have, want) {
			return "a parameter", fmt.Sprintf("%q is not %q", have, want)
		}
	}
	after := got.Label[strings.LastIndexByte(got.Label, ')')+1:]
	if len(got.Params) > 0 {
		after = strings.TrimPrefix(got.Label[got.Params[len(got.Params)-1][1]:], ")")
	}
	if !sameType(strings.TrimSpace(after), strings.TrimSpace(v.sign[2])) {
		return "the result", ""
	}
	active := 0
	for i, a := range v.args {
		if a[1] < off {
			active = i + 1
		}
	}
	active = min(active, max(0, len(params)-1))
	if got.Active != active {
		return "the active parameter", fmt.Sprintf("%d is not %d", got.Active, active)
	}
	return "", ""
}

// sameParam compares parameters, of which V leaves out mut.
func sameParam(have, want string) bool {
	have = strings.TrimPrefix(have, "mut ")
	a, at, _ := strings.Cut(have, " ")
	b, bt, _ := strings.Cut(want, " ")
	return a == b && sameType(at, bt) || b == "" && sameType(have, bt)
}

var (
	qualifier = regexp.MustCompile(`\b(?:\w+\.)+`)
	parameter = regexp.MustCompile(`\\?\b[A-Z]\b`)
)

// sameType compares types, whatever the names of the modules. Where V has a type
// parameter there may be the type that it stands for.
func sameType(have, want string) bool {
	plain := func(s string) string { return strings.ReplaceAll(qualifier.ReplaceAllString(s, ""), " ", "") }
	have, want = plain(have), plain(want)
	if have == want {
		return true
	}
	if !parameter.MatchString(want) {
		return false
	}
	re, err := regexp.Compile("^" + parameter.ReplaceAllString(regexp.QuoteMeta(want), "(.+)") + "$")
	return err == nil && re.MatchString(have)
}
