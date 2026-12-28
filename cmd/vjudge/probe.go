package main

import (
	"cmp"
	"context"
	"fmt"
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
	// hear gets the type, "" if V tells nothing, and the place of the name in the file with
	// the error.
	hear func(says string, in *typesOf, off int)
}

func (q question) path() string { return q.of.c.rel(q.of.path) }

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
		by[of[q.path()]] = append(by[of[q.path()]], q)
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
					errs[i] = ask(c, root, p, by[p])
				}
			}
		})
	}
	for p := range by {
		work <- p
	}
	close(work)
	wg.Wait()
	return cmp.Or(errs...)
}

var told = regexp.MustCompile("cannot use `(.*?)` as `[^`]*` in argument 2 to `(?:\\w+\\.)*judge__(\\d+)`")

var failure = regexp.MustCompile(`(?m)^.*(?:error|panic|fatal).*$`)

// ask changes the files of p in root, which is a copy of the code of V, and checks it.
func ask(c *corpus, root string, p program, left []question) error {
	slices.SortFunc(left, func(a, b question) int {
		return cmp.Or(strings.Compare(a.path(), b.path()), cmp.Compare(a.at.P, b.at.P), cmp.Compare(a.at.E, b.at.E))
	})
	for len(left) > 0 {
		var now, later []question
		var places []int // of each name in the changed files
		changed := map[string]string{}
		for i := 0; i < len(left); {
			path := left[i].path()
			text, err := os.ReadFile(filepath.Join(c.root, path))
			if err != nil {
				return err
			}
			src, start := string(text), syntax.Parse(string(text))
			var fns, b strings.Builder
			if len(now) == 0 {
				fns.WriteString("struct Judge__ {}\n")
			}
			head := 0
			if strings.HasPrefix(src, "#!") {
				head = strings.IndexByte(src, '\n')
			}
			if start.Module != nil {
				head = start.Module.End()
			}
			for _, im := range start.Imports {
				head = im.End()
			}
			at := head
			from := len(now)
			for ; i < len(left) && left[i].path() == path; i++ {
				q := left[i]
				if q.at.Pos() < at { // inside of another one
					later = append(later, q)
					continue
				}
				x := q.at.Text(src)
				fmt.Fprintf(&fns, "fn judge__%d[T](x T, y Judge__) T { return x }\n", len(now))
				fmt.Fprintf(&b, "%sjudge__%d(", src[at:q.at.Pos()], len(now))
				places = append(places, b.Len()+q.off-q.at.Pos())
				fmt.Fprintf(&b, "%s, %s)", x, x)
				at = q.at.End()
				now = append(now, q)
			}
			before := src[:head] + "\n" + fns.String()
			for i := range places[from:] {
				places[from+i] += len(before)
			}
			changed[filepath.Join(c.root, path)] = before + b.String() + src[at:]
			if err := replace(filepath.Join(root, path), before+b.String()+src[at:]); err != nil {
				return err
			}
		}
		ctx, cancel := context.WithTimeout(context.Background(), 4*time.Minute)
		args := append(strings.Fields(p.flags), "-check", "-nocache", "-no-parallel", "-nocolor", "-message-limit", "1000000", p.path)
		cmd := exec.CommandContext(ctx, filepath.Join(root, "v"), args...)
		cmd.Dir = root
		cmd.Env = append(os.Environ(), "VFLAGS=")
		out, _ := cmd.CombinedOutput() // it fails: that is what it is for
		cancel()
		says := make([]string, len(now))
		for _, m := range told.FindAllStringSubmatch(string(out), -1) {
			if n, err := strconv.Atoi(m[2]); err == nil && n < len(says) {
				says[n] = m[1]
			}
		}
		if !slices.ContainsFunc(says, func(s string) bool { return s != "" }) {
			why := strings.Join(failure.FindAllString(string(out), 3), "\n")
			fmt.Printf("%s %s tells nothing about %d names: %.600s\n", p.path, p.flags, len(now), cmp.Or(why, string(out)))
		}
		for path := range changed {
			text, err := os.ReadFile(path)
			if err != nil {
				return err
			}
			if err := replace(filepath.Join(root, c.rel(path)), string(text)); err != nil {
				return err
			}
		}
		s := now[0].of.s.WithEdits(changed)
		for i, q := range now {
			in := *q.of
			in.s, in.f, in.in = s, s.File(in.path), s.Check(in.path)
			in.f.Unit().File.Fill()
			q.hear(says[i], &in, places[i])
		}
		left = later
	}
	return nil
}

// replace writes a file that may be a link to that of another folder.
func replace(path, text string) error {
	if err := os.Remove(path); err != nil {
		return err
	}
	return os.WriteFile(path, []byte(text), 0o644)
}

// wrapped returns the name at the end of path, with what it is a field of, and whether a call
// can take its place there without changing the type of anything.
func wrapped(path []syntax.Node) (at syntax.Span, ok bool) {
	i := len(path) - 1
	id, isName := path[max(i, 0)].(*syntax.Ident)
	if !isName || i == 0 {
		return at, false
	}
	var x syntax.Node = id
	if s, isField := path[i-1].(*syntax.Selector); isField && s.Sel == id {
		x, i = s, i-1
	}
	at = syntax.Span{P: int32(x.Pos()), E: int32(x.End())}
	for _, n := range path {
		switch n := n.(type) {
		case *syntax.Sql, *syntax.Asm, *syntax.ComptimeCall, *syntax.ComptimeSelector:
			return at, false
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
