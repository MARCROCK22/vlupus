package main

import (
	"context"
	"fmt"
	"maps"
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
		list := bundles(c, base, nil)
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

// vbuild is what V checks at once: a folder, or some files of it.
type vbuild struct {
	input []string
	files []string // those of the part
	flags string
}

// bundles groups the files of the part. The tests of a folder go together if they do not
// declare the same names. of tells for the files that it has what V builds them with.
func bundles(c *corpus, s *cache.Snapshot, of map[string]program) (out []vbuild) {
	at := map[string]int{}
	type batch struct {
		i     int
		names map[string]bool
	}
	tests := map[string][]batch{}
next:
	for _, path := range c.files {
		_, p, u := s.PackageOf(path)
		input := path
		if p != nil {
			input = p.Key
		}
		built, ok := of[c.rel(path)]
		if ok {
			input = filepath.Join(c.root, filepath.FromSlash(built.path))
		} else if of != nil {
			built.flags = needs(filepath.Base(path))
		} else if name := (project.Target{}).With(s.File(path).Text()).Define; name != "" { // as the server does
			built.flags = option(name)
		}
		if input == path && p != nil && u.Module == "main" && !cache.IsSource(p.Key) {
			input = p.Key // a file next to it only writes `fn main` in a text
		}
		if input != path {
			i, ok := at[input+" "+built.flags]
			if !ok {
				i = len(out)
				at[input+" "+built.flags] = i
				out = append(out, vbuild{input: []string{input}, flags: built.flags})
			}
			out[i].files = append(out[i].files, path)
			continue
		}
		if u != nil && (strings.HasSuffix(path, "_test.v") || strings.HasSuffix(path, "_test.c.v")) {
			key, names := filepath.Dir(path)+" "+u.Module+" "+built.flags, topNames(u.File)
			for _, b := range tests[key] {
				if len(out[b.i].files) < 40 && !slices.ContainsFunc(names, func(n string) bool { return b.names[n] }) {
					for _, n := range names {
						b.names[n] = true
					}
					out[b.i].input = append(out[b.i].input, path)
					out[b.i].files = append(out[b.i].files, path)
					continue next
				}
			}
			b := batch{len(out), map[string]bool{}}
			for _, n := range names {
				b.names[n] = true
			}
			tests[key] = append(tests[key], b)
		}
		out = append(out, vbuild{[]string{path}, []string{path}, built.flags})
	}
	return out
}

// needs returns what V has to be told to compile a file with that name.
func needs(name string) string {
	switch flag, absent := project.Define(name); {
	case absent || flag == "":
	case !strings.HasPrefix(flag, "gcboehm"):
		return option(flag)
	}
	v := project.Target{OS: "linux", Arch: "amd64"}
	for t := range v.Others() {
		if t.Fits(name) {
			return others("-os "+t.OS+" -arch "+t.Arch, v)
		}
	}
	return ""
}

// option returns how V is told to set a flag.
func option(flag string) string {
	switch flag {
	case "autofree", "ownership", "prealloc", "race":
		return "-" + flag
	case "vgc":
		return "-gc vgc"
	case "gcboehm", "gcboehm_full", "gcboehm_opt": // V has it, and does not take its flags by themselves
		return ""
	}
	return "-d " + flag
}

// topNames lists the names that a file declares for all of its module.
func topNames(f *syntax.File) (out []string) {
	add := func(id *syntax.Ident) {
		if id != nil {
			out = append(out, id.Name)
		}
	}
	for _, d := range f.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.FnDecl:
				if n.Receiver != nil {
					out = append(out, f.Src[n.Receiver.Type.Pos():n.Receiver.Type.End()]+"."+n.Name.Name)
				} else if n.Static != nil {
					out = append(out, n.Static.Name+"."+n.Name.Name)
				} else {
					add(n.Name)
				}
			case *syntax.StructDecl:
				add(n.Name)
			case *syntax.InterfaceDecl:
				add(n.Name)
			case *syntax.EnumDecl:
				add(n.Name)
			case *syntax.TypeDecl:
				add(n.Name)
			case *syntax.ConstSpec:
				if n.Static != nil {
					out = append(out, n.Static.Name+"."+n.Name.Name)
				} else {
					add(n.Name)
				}
			case *syntax.GlobalSpec:
				add(n.Name)
			case *syntax.ConstDecl, *syntax.GlobalDecl, *syntax.ComptimeIfDecl, *syntax.If, *syntax.IfBranch, *syntax.Block:
				return true
			}
			return false
		})
	}
	return out
}

// saidCall is a call as V sees it. sign is nil if it does not know what is called.
type saidCall struct {
	from int
	args [][3]int // where they begin and end, and 1 if they are `name: value`
	name string   // with the module and the type
	sign []string
}

// askCalls returns the calls that V sees in each file that it reads, by where they end.
func askCalls(c *corpus, p vbuild) map[string]map[int]saidCall {
	out := map[string]map[int]saidCall{}
	questions := make([]string, len(p.files))
	for i, path := range p.files {
		questions[i] = c.rel(path) + ":1:fn^0"
	}
	flags, v := strings.Fields(p.flags), "vcalls"
	if slices.Contains(flags, "-ownership") || slices.Contains(flags, "-autofree") {
		v = "vcalls_own"
	}
	args := slices.Concat([]string{"-check", "-line-info", strings.Join(questions, "\t") + "\t" + questions[0]}, flags, p.input)
	ctx, stop := context.WithTimeout(context.Background(), 10*time.Minute)
	defer stop()
	cmd := exec.CommandContext(ctx, filepath.Join(c.root, v), args...)
	cmd.Dir = c.root
	text, _ := cmd.Output()
	if ctx.Err() != nil {
		panic(fmt.Sprintf("V does not end: %s %s", v, args))
	}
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
		in := map[int]saidCall{}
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
			x := saidCall{from: from, name: parts[1]}
			for span := range strings.SplitSeq(spans, ",") {
				var a [3]int
				if k, _ := fmt.Sscanf(span, "%d-%d-%d", &a[0], &a[1], &a[2]); k == 3 {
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
	// One of them has the fault, or V changed the names that several have, and the places.
	if len(p.input) > 1 && (!answered || strings.Contains(string(text), "vbatch")) {
		for _, path := range p.files {
			maps.Copy(out, askCalls(c, vbuild{[]string{path}, []string{path}, p.flags}))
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

func (t *caller) file(calls map[int]saidCall) {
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
		if end > len(t.src) || x.from > end {
			t.r.bad("V sees a call outside of the file", t.c.rel(t.path), "%s at %d", x.name, x.from)
		} else if x.name == "" {
			t.r.skip("V does not know what is called", 1) // $compile_error() and the like
		} else if !seen[end] {
			t.r.bad("V sees a call", t.where(x.from), "%s: %s", x.name, lineAround(t.src, syntax.Span{P: int32(x.from), E: int32(end)}))
		}
	}
}

func (t *caller) where(off int) string {
	return place(t.c, t.path, t.s.File(t.path).Lines(), off)
}

func (t *caller) call(x *syntax.Call, calls map[int]saidCall) {
	where, line := t.where(int(x.LParen)), lineAround(t.src, syntax.Span{P: int32(x.Fn.Pos()), E: int32(x.Fn.End())})
	defer func() {
		if e := recover(); e != nil {
			t.r.bad("panic", where, "%v", e)
		}
	}()
	v, ok := calls[x.End()]
	for i, a := range v.args { // for V, those that change begin after their mut, c'text' after the c, and @FILE where it ends
		for _, b := range x.Args {
			if b.Pos() <= a[0] && a[0] <= b.End() {
				v.args[i][0] = b.Pos()
			}
		}
	}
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
		if strings.Contains(got.Label, "shared ") && !strings.Contains(v.sign[1], "shared ") {
			t.r.skip("that a parameter is `shared`: V leaves it out", 1)
		}
	}
}

// compareCall tells what is wrong in a signature.
func compareCall(got *ide.Signature, v saidCall, off int) (why, detail string) {
	name, _, _ := strings.Cut(strings.TrimPrefix(got.Label, "fn "), "(")
	if name != v.sign[0] {
		return "another function", ""
	}
	lists := strings.HasPrefix(v.name, "array.") || strings.HasPrefix(v.name, "map.")
	var params []string
	if v.sign[1] != "" {
		params = strings.Split(v.sign[1], "\x03")
	}
	if len(params) != len(got.Params) {
		return "the number of parameters", ""
	}
	for i, p := range got.Params {
		have, want := got.Label[p[0]:p[1]], params[i]
		if !sameParam(have, want, lists) {
			return "a parameter", fmt.Sprintf("%q is not %q", have, want)
		}
	}
	after := strings.TrimPrefix(got.Label, "fn "+name+"(")
	if len(got.Params) > 0 {
		after = got.Label[got.Params[len(got.Params)-1][1]:]
	}
	after = strings.TrimPrefix(after, ")")
	if !sameType(strings.TrimSpace(after), strings.TrimSpace(v.sign[2]), lists) {
		return "the result", ""
	}
	active := 0
	for i, a := range v.args {
		// V fills one struct with those that have a name.
		if i > 0 && a[0] <= off && (a[2] == 0 || v.args[i-1][2] == 0) {
			active++
		}
	}
	active = min(active, max(0, len(params)-1))
	if got.Active != active {
		return "the active parameter", fmt.Sprintf("%d is not %d", got.Active, active)
	}
	return "", ""
}

// sameParam compares parameters.
func sameParam(have, want string, lists bool) bool {
	have, mut := strings.CutPrefix(have, "mut ")
	a, at, _ := strings.Cut(have, " ")
	b, bt, _ := strings.Cut(want, " ")
	if b == "" {
		a, at = "", have
	}
	if a == "shared" && b != "shared" { // V writes it after the name, or not at all
		a, at, _ = strings.Cut(at, " ")
		bt = strings.TrimPrefix(bt, "shared ")
	}
	// V writes what is mut as the pointer that it is.
	to := strings.TrimPrefix(bt, "&")
	return a == b && (sameType(at, bt, lists) || mut && (sameType(at, to, lists) || sameType(at, strings.Replace(to, "?&", "?", 1), lists)))
}

var (
	qualifier  = regexp.MustCompile(`\b(?:\w+\.)+`)
	typeLetter = regexp.MustCompile(`\b[A-Z]\b`)
	sizeName   = regexp.MustCompile(`(^|[^p])\\\[[a-z_]\w*\\\]`) // quoted, and not that of map[string]
	anonymous  = regexp.MustCompile(`\bAnonStruct\w*`)
	anything   = regexp.MustCompile(`\bvoidptr\b|\barray\b|\bmap\b`)
	tight      = regexp.MustCompile(`(\W) | (\W)`)
	namedOnes  = regexp.MustCompile(`([(,]|\bmut) ?[a-z_]\w* ([^,)])`) // the parameters of a function type
	nothing    = regexp.MustCompile(`([!?])void\b`)
)

// sameType compares types, whatever the names of the modules and those of the parameters
// of a function type. V writes chan mut T as chan &T. Where V has a type parameter or does not
// know, a constant as the size of an array, or in the methods of lists a pointer to anything,
// there may be what it stands for.
func sameType(have, want string, lists bool) bool {
	plain := func(s string) string {
		s = nothing.ReplaceAllString(qualifier.ReplaceAllString(s, ""), "$1")
		s = strings.NewReplacer("fn (", "fn(", "byteptr", "&u8", "charptr", "&char", "...void", "...", "chan mut ", "chan &").Replace(s)
		for range 2 { // each one ends where the next one begins
			s = namedOnes.ReplaceAllString(s, "$1 $2")
		}
		return tight.ReplaceAllString(s, "$1$2")
	}
	if lists {
		want = strings.ReplaceAll(want, "FnSortCB", "fn (voidptr, voidptr) int")
	}
	have, want = plain(have), plain(want)
	if have == want {
		return true
	}
	re := strings.ReplaceAll(typeLetter.ReplaceAllString(regexp.QuoteMeta(want), "(.+)"), "unknown", "(.+)")
	for range 2 { // as in [rows][columns]int
		re = sizeName.ReplaceAllString(re, `$1\[(\d+|\.\.)\]`)
	}
	re = anonymous.ReplaceAllString(re, `struct\{.*\}`)
	if lists {
		re = anything.ReplaceAllString(re, "(.*)")
	}
	ok, err := regexp.MatchString("^"+re+"$", have)
	return err == nil && ok
}
