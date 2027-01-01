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
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// The hover of V tells the declared type of a variable in some places where a smart cast is
// in force, and nothing in others. There the judge is the check of V, with an error made on
// purpose: judge__1(x, x), for which it tells what x is and not what is wanted.

// question is a name to ask about in that way, in the file that of judges.
type question struct {
	of  *typesOf
	off int         // the name
	at  syntax.Span // the same, with what it is a field of
	put int         // where to ask in a statement of its own, 0 to do it in the place of the name
	use using       // the function to do it in, after all the code of the file
	// hear gets the type, "" if V tells nothing, and the place of the name in the file with
	// the error.
	hear func(says string, in *typesOf, off int)
}

func (q question) path() string { return q.of.c.rel(q.of.path) }

// span returns the code that the question takes.
func (q question) span() syntax.Span {
	if q.put > 0 {
		return syntax.Span{P: int32(q.put), E: int32(q.put)}
	}
	return q.at
}

type program struct{ path, flags string }

// programs returns what V checked to answer about each file.
func programs() (map[string]program, error) {
	parts, _ := filepath.Glob(filepath.Join(os.Getenv("ANSWERS"), "answers-*", "status-*.tsv"))
	out := map[string]program{}
	for _, p := range parts {
		text, err := os.ReadFile(p)
		if err != nil {
			return nil, err
		}
		for line := range strings.Lines(string(text)) {
			if f := strings.Split(line, "\t"); len(f) > 2 {
				out[f[0]] = program{f[1], f[2]}
			}
		}
	}
	return out, nil
}

// askAll asks V all the questions, several programs at a time.
func askAll(c *corpus, list []question) error {
	of, err := programs()
	if err != nil {
		return err
	}
	by := map[program][]question{}
	for _, q := range list {
		p := of[q.path()]
		p.flags = strings.ReplaceAll(p.flags, "-ownership", "-d ownership")
		p.flags = with(p.flags, flagsAt(q.of.f.Unit().File.PathTo(q.off)))
		by[p] = append(by[p], q)
	}
	work := make(chan program)
	errs := make([]error, runtime.GOMAXPROCS(0))
	var wg sync.WaitGroup
	for i := range errs {
		wg.Go(func() {
			root := fmt.Sprintf("%s-%d", c.root, i) // where nobody else changes the files
			if out, err := exec.Command("cp", "-al", c.root, root).CombinedOutput(); err != nil {
				errs[i] = fmt.Errorf("%w: %s", err, out)
			}
			for p := range work {
				if errs[i] == nil {
					start := time.Now()
					errs[i] = ask(c, root, p, by[p])
					if took := time.Since(start); took > 20*time.Second {
						fmt.Printf("## %s %s took %s for %d names\n", p.path, p.flags, took.Round(time.Second), len(by[p]))
					}
				}
			}
		})
	}
	long := func(p program) int { // the V for ownership is still being built
		if strings.Contains(p.flags, "-d ownership") {
			return len(by[p]) - len(list)
		}
		return len(by[p])
	}
	order := slices.SortedFunc(maps.Keys(by), func(a, b program) int { return cmp.Compare(long(b), long(a)) })
	for _, p := range order { // the longest first
		work <- p
	}
	close(work)
	wg.Wait()
	return cmp.Or(errs...)
}

// with adds the flags that a program does not have, and that do not say otherwise.
func with(flags string, more []string) string {
	for _, flag := range more {
		if name, _, _ := strings.Cut(flag, " "); !strings.Contains(flags, flag) && (name == "-d" || !strings.Contains(flags, name+" ")) {
			flags = strings.TrimSpace(flags + " " + flag)
		}
	}
	return flags
}

// flagsAt returns what V has to be told to check the code at the end of path: what the
// $if around it ask for.
func flagsAt(path []syntax.Node) (flags []string) {
	var add func(x syntax.Expr)
	add = func(x syntax.Expr) {
		switch x := x.(type) {
		case *syntax.Paren:
			add(x.X)
		case *syntax.Binary:
			if add(x.X); x.Op == syntax.AndAnd {
				add(x.Y)
			}
		case *syntax.Postfix:
			if id, ok := x.X.(*syntax.Ident); ok {
				switch { // V does not take the flags of a garbage collector by themselves
				case id.Name == "vgc":
					flags = append(flags, "-gc vgc")
				case !strings.HasPrefix(id.Name, "gcboehm"): // it has that one
					flags = append(flags, "-d "+id.Name)
				}
			}
		case *syntax.Ident:
			switch x.Name {
			case "windows", "macos", "freebsd", "openbsd", "netbsd", "dragonfly", "solaris", "android", "ios", "termux":
				flags = append(flags, "-os "+x.Name)
			case "darwin", "mac":
				flags = append(flags, "-os macos")
			case "arm64", "arm32", "i386", "rv64":
				flags = append(flags, "-arch "+x.Name)
			case "autofree":
				flags = append(flags, "-d autofree")
			case "prealloc", "prod":
				flags = append(flags, "-"+x.Name)
			case "debug":
				flags = append(flags, "-cg")
			case "msvc":
				flags = append(flags, "-cc msvc")
			}
		}
	}
	for i, n := range path {
		if f, ok := n.(*syntax.If); ok && f.Comptime && i+2 < len(path) {
			if b, ok := path[i+1].(*syntax.IfBranch); ok && b.Cond != nil && path[i+2] == syntax.Node(b.Body) {
				add(b.Cond)
			}
		}
	}
	return flags
}

var (
	// told is an error made on purpose. The function has another name in generic code.
	told = regexp.MustCompile("cannot use `(.*?)` as (?:`[^`]*` in )?argument 2 to `(?:\\w+\\.)*judge__(\\d+)(?:_\\w+)?`")
	// other is one that V finds in what was changed.
	sized   = regexp.MustCompile(`(?m)^(\S+?:\d+):\d+: error: fixed size cannot be zero or negative \(fixed_size: (-?\d+)\)`)
	other   = regexp.MustCompile(`(?m)^(\S+?:\d+):\d+: error: `)
	failure = regexp.MustCompile(`(?m)^(?:\S+:\d+:\d+: )?(?:\w+ )?(?:error|panic|fatal)\b.*$`)
)

// ask changes the files of p in root, which is a copy of the code of V, and checks it.
func ask(c *corpus, root string, p program, left []question) error {
	for tries := 0; len(left) > 0; {
		slices.SortFunc(left, func(a, b question) int {
			x, y := a.span(), b.span()
			return cmp.Or(strings.Compare(a.path(), b.path()), cmp.Compare(x.P, y.P), cmp.Compare(x.E, y.E))
		})
		m, err := mistakes(c, left)
		if err != nil {
			return err
		}
		out, err := m.check(c, root, p)
		if err != nil {
			return err
		}
		if strings.Contains(out, "compile with `v -shared`") && !strings.Contains(p.flags, "-shared") { // a module
			p.flags = strings.TrimSpace(p.flags + " -shared")
			continue
		}
		lines, stops := m.lines(c), map[int]bool{} // those in a line where V finds another error
		for _, found := range other.FindAllStringSubmatch(out, -1) {
			if i, ok := lines[found[1]]; ok {
				stops[i] = true
			}
		}
		says, some := make([]string, len(m.now)), false
		for _, found := range told.FindAllStringSubmatch(out, -1) {
			if n, err := strconv.Atoi(found[2]); err == nil && n < len(says) {
				says[n], some = found[1], true
			}
		}
		for _, found := range sized.FindAllStringSubmatch(out, -1) {
			if i, ok := lines[found[1]]; ok {
				says[i], some = found[2], true
			}
		}
		left = m.later
		with := map[*cache.Snapshot]*cache.Snapshot{}  // one for each way in which V was asked
		again := !some && len(stops) > 0 && tries < 12 // V did not go on
		if again {
			tries++
		} else if !some {
			why := strings.Join(failure.FindAllString(out, 3), "\n")
			if m.late {
				why = "V does not end"
			} else if why == "" {
				why = out[max(0, len(out)-400):]
			}
			fmt.Printf("%s %s tells nothing about %d names: %.1500s\n", p.path, p.flags, len(m.now), why)
			if m.late { // nor will it for the others
				for _, q := range left {
					q.hear("", q.of, q.off)
				}
				left = nil
			}
		}
		for i, q := range m.now {
			if again && !stops[i] {
				left = append(left, q)
				continue
			}
			in, s := *q.of, with[q.of.s]
			if s == nil {
				s = q.of.s.WithEdits(m.changed)
				with[q.of.s] = s
			}
			in.s, in.f, in.in = s, s.File(in.path), s.Check(in.path)
			in.f.Unit().File.Fill()
			q.hear(says[i], &in, m.places[i])
		}
	}
	return nil
}

// mistake is a program with an error for each name to ask about.
type mistake struct {
	now, later []question // later are those inside of another one
	places     []int      // of each name in the changed files
	changed    map[string]string
	late       bool // V did not end
}

func mistakes(c *corpus, list []question) (*mistake, error) {
	m := &mistake{changed: map[string]string{}}
	for i := 0; i < len(list); {
		path := list[i].path()
		text, err := os.ReadFile(filepath.Join(c.root, path))
		if err != nil {
			return nil, err
		}
		src, start := string(text), syntax.Parse(string(text))
		head := 0
		if strings.HasPrefix(src, "#!") {
			head = strings.IndexByte(src, '\n')
		}
		if start.Module != nil {
			head = start.Module.End()
		}
		for _, d := range start.Decls { // the imports can be in a $if
			if slices.ContainsFunc(start.Imports, func(im *syntax.ImportDecl) bool { return d.Pos() <= im.Pos() && im.End() <= d.End() }) {
				head = d.End()
			}
		}
		var fns, b strings.Builder
		at, from := 0, len(m.now)
		fmt.Fprintf(&fns, "struct Judge__%d {}\n", from)
		before, after := "", -1 // the first question after head, where the functions go
		pass := func() {
			before, after, at = b.String()+src[at:head]+"\n", len(m.now), head
			b.Reset()
		}
		for ; i < len(list) && list[i].path() == path; i++ {
			q := list[i]
			span := q.span()
			if span.Pos() < at {
				m.later = append(m.later, q)
				continue
			}
			if after < 0 && span.Pos() >= head {
				pass()
			}
			x, line, end, name := q.at.Text(src), "", "", q.off-q.at.Pos()
			if q.put > 0 {
				line, end = "\n", "\n"
			}
			if q.use.code != "" {
				x, name = q.use.code, q.use.name
				line, end = fmt.Sprintf("\nfn judge__use_%d(%s) {\n", len(m.now), q.use.takes), "\n}\n"
			}
			fmt.Fprintf(&fns, "fn judge__%d[T](x T, y Judge__%d) T { return x }\n", len(m.now), from)
			fmt.Fprintf(&b, "%s%sjudge__%d(", src[at:span.Pos()], line, len(m.now))
			m.places = append(m.places, b.Len()+name)
			fmt.Fprintf(&b, "%s, %s)%s", x, x, end)
			at = span.End()
			m.now = append(m.now, q)
		}
		if after < 0 {
			pass()
		}
		before += fns.String()
		for i := range m.places[after:] {
			m.places[after+i] += len(before)
		}
		m.changed[filepath.Join(c.root, path)] = before + b.String() + src[at:]
	}
	return m, nil
}

const limit = 60 // seconds that V has for a program

// check returns what V says of the program.
func (m *mistake) check(c *corpus, root string, p program) (out string, err error) {
	out, m.late, err = runV(c, root, p, m.changed, nil, "-nocolor")
	return out, err
}

// runV returns what V says of a program with other texts in some files, and whether it had no
// time to end. It leaves the files in root as they were.
func runV(c *corpus, root string, p program, changed map[string]string, env []string, more ...string) (string, bool, error) {
	for path, text := range changed {
		if err := replace(filepath.Join(root, c.rel(path)), text); err != nil {
			return "", false, err
		}
	}
	v, err := builtFor(c, root, p.flags)
	if err != nil {
		return "", false, err
	}
	flags := strings.Fields(strings.ReplaceAll(p.flags, "-autofree", "-d autofree"))
	args := append([]string{"-s", "KILL", strconv.Itoa(limit), v}, flags...) // with all that it runs
	args = append(append(args, "-check", "-nocache", "-no-parallel", "-message-limit", "1000000"), more...)
	cmd := exec.Command("timeout", append(args, p.path)...)
	cmd.Dir = root
	cmd.Env = append(append(os.Environ(), "VFLAGS="), env...)
	cmd.WaitDelay = time.Second
	start := time.Now()
	out, _ := cmd.CombinedOutput() // it fails: that is what it is for
	late := time.Since(start) >= limit*time.Second
	for path := range changed {
		text, err := os.ReadFile(path)
		if err != nil {
			return "", false, err
		}
		if err := replace(filepath.Join(root, c.rel(path)), string(text)); err != nil {
			return "", false, err
		}
	}
	return string(out), late, nil
}

// builtFor returns the V of root, a copy of its code, that some flags need.
func builtFor(c *corpus, root, flags string) (string, error) {
	v := filepath.Join(root, "v")
	if !strings.Contains(flags, "-d ownership") {
		return v, nil
	}
	own, err := withOwnership(c.root)
	if err != nil {
		return "", err
	}
	v += "_own"
	if out, err := exec.Command("cp", "-l", own, v).CombinedOutput(); err != nil && !strings.Contains(string(out), "exists") {
		return "", fmt.Errorf("%w: %s", err, out)
	}
	return v, nil
}

var (
	buildOnce sync.Once
	buildErr  error
)

// withOwnership builds a V that knows of ownership. V does it by itself, with all the
// optimizations, and that takes minutes.
func withOwnership(root string) (string, error) {
	path := filepath.Join(root, "v_owner")
	buildOnce.Do(func() {
		cmd := exec.Command(filepath.Join(root, "v"), "-d", "ownership", "-gc", "none", "-cc", "gcc", "-cflags", "-O1", "-o", path, "cmd/v")
		cmd.Dir = root
		if out, err := cmd.CombinedOutput(); err != nil {
			buildErr = fmt.Errorf("the V for ownership: %w: %s", err, out)
		}
	})
	return path, buildErr
}

// lines tells which name is in each `path:line`. They are in the order of the files.
func (m *mistake) lines(c *corpus) map[string]int {
	out := map[string]int{}
	path, at, line := "", 0, 1
	for i, q := range m.now {
		if q.path() != path {
			path, at, line = q.path(), 0, 1
		}
		text := m.changed[filepath.Join(c.root, path)]
		line += strings.Count(text[at:m.places[i]], "\n")
		at = m.places[i]
		out[fmt.Sprintf("%s:%d", path, line)] = i
	}
	return out
}

// replace writes a file that may be a link to that of another folder.
func replace(path, text string) error {
	if err := os.Remove(path); err != nil {
		return err
	}
	return os.WriteFile(path, []byte(text), 0o644)
}

// whole returns the place in path of the name at its end with what it is a field of.
func whole(path []syntax.Node) (i int, id *syntax.Ident) {
	if i = len(path) - 1; i < 1 {
		return 0, nil
	}
	if id, _ = path[i].(*syntax.Ident); id == nil {
		return 0, nil
	}
	if s, ok := path[i-1].(*syntax.Selector); ok && s.Sel == id {
		i--
	} else if ok && (id.Name == "C" || id.Name == "JS") {
		return 0, nil
	}
	return i, id
}

// beside returns where a statement can ask about the name at the end of path: before the one
// it is in, or after what declares it.
func beside(path []syntax.Node) (at syntax.Span, put int, ok bool) {
	i, id := whole(path)
	if id == nil {
		return at, 0, false
	}
	x := path[i]
	at = syntax.Span{P: int32(x.Pos()), E: int32(x.End())}
	declares := func(list []*syntax.Binding) bool {
		return slices.ContainsFunc(list, func(b *syntax.Binding) bool { return b.Name == id })
	}
	in := func(b *syntax.Block) (syntax.Span, int, bool) {
		if b == nil {
			return at, 0, false
		}
		return at, b.Pos() + 1, true
	}
	param := false
	for i--; i >= 0; i-- {
		switch n := path[i].(type) {
		case *syntax.Param:
			param = n.Name == id
		case *syntax.FnDecl:
			if param {
				return in(n.Body)
			}
			return at, 0, false
		case *syntax.FnLit:
			if param {
				return in(n.Body)
			}
		case *syntax.Lambda, *syntax.Asm, *syntax.Sql:
			return at, 0, false
		case *syntax.ForIn:
			if declares(n.Vars) {
				return in(n.Body)
			}
		case *syntax.Guard:
			if b, ok := path[max(i-1, 0)].(*syntax.IfBranch); ok && declares(n.Vars) {
				return in(b.Body)
			}
		case *syntax.DefineStmt:
			if !declares(n.Vars) {
				continue
			}
			switch b := path[max(i-1, 0)].(type) {
			case *syntax.Block:
				return at, n.End(), true
			case *syntax.For:
				return in(b.Body)
			}
			return at, 0, false
		case *syntax.Block:
			return at, path[i+1].Pos(), true
		}
	}
	return at, 0, false
}

// wrapped returns the name at the end of path, with what it is a field of, and whether a call
// can take its place there without changing the type of anything.
func wrapped(path []syntax.Node) (at syntax.Span, ok bool) {
	i, id := whole(path)
	if id == nil {
		return at, false
	}
	x := path[i]
	at = syntax.Span{P: int32(x.Pos()), E: int32(x.End())}
	for i, n := range path {
		switch n := n.(type) {
		case *syntax.Sql, *syntax.Asm, *syntax.ComptimeCall, *syntax.ComptimeSelector:
			return at, false
		case *syntax.IfBranch: // nothing is called to know what a $if says
			if f, ok := path[i-1].(*syntax.If); ok && f.Comptime && n.Cond != nil && n.Cond.Pos() <= id.Pos() && id.End() <= n.Cond.End() {
				return at, false
			}
		case *syntax.Builtin:
			if n.Kind != syntax.KwTypeOf && n.Kind != syntax.KwDump {
				return at, false
			}
		}
	}
	for i--; i >= 0; i-- {
		switch p := path[i].(type) {
		case *syntax.Selector, *syntax.Paren:
		case *syntax.Index:
			if p.X != x {
				return at, true
			}
		case *syntax.Arg:
			return at, !p.Mut && p.X == x
		case *syntax.Unary:
			return at, p.Op != syntax.Amp
		case *syntax.Postfix:
			return at, p.Op != syntax.Inc && p.Op != syntax.Dec
		case *syntax.Binary:
			switch p.Op {
			case syntax.KwIs, syntax.NotIs, syntax.Shl, syntax.Arrow:
				return at, p.Y == x && (p.Op == syntax.Shl || p.Op == syntax.Arrow)
			}
			return at, true
		case *syntax.AssignStmt:
			return at, slices.ContainsFunc(p.Rhs, func(r syntax.Expr) bool { return r == x })
		case *syntax.MapLit:
			return at, !p.Orm
		case *syntax.If:
			return at, !p.Comptime
		case *syntax.ForIn:
			return at, p.X == x && !slices.ContainsFunc(p.Vars, func(v *syntax.Binding) bool { return v.Mut })
		case *syntax.Call, *syntax.Builtin, *syntax.DefineStmt, *syntax.Return, *syntax.ArrayLit, *syntax.StringLit, *syntax.AsExpr, *syntax.OrExpr,
			*syntax.ExprStmt, *syntax.Assert, *syntax.For, *syntax.Range, *syntax.Guard:
			return at, true
		case *syntax.IfBranch:
			f, _ := path[max(i-1, 0)].(*syntax.If)
			return at, f == nil || !f.Comptime
		default:
			return at, false
		}
		x = path[i]
	}
	return at, false
}
