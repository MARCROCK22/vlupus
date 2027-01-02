package main

import (
	"cmp"
	"fmt"
	"maps"
	"math/rand/v2"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

// constraints compares what vlupus and V say about generic code with constraints, `[T Named]`,
// and without them, in random programs. Each one is made of many pieces that have nothing to do
// with each other, most of them almost right. Only the lines are compared, not the messages.
func init() {
	tracks["constraints"] = func(c *corpus, r *report) error {
		const programs, each = 2400, 200 // in all the parts
		dir, err := os.MkdirTemp("", "judge")
		if err != nil {
			return err
		}
		defer os.RemoveAll(dir)
		j := &constraintJudge{r: r, v: compiler{root: c.root, longest: usual}, s: cache.New(project.Detect(c.root)), show: c.seed >= 0}
		if j.show { // only this one, to see what is wrong with it
			j.judge(filepath.Join(dir, strconv.Itoa(c.seed)), makePieces(rand.New(rand.NewPCG(uint64(c.seed), 2)), each))
			return nil
		}
		cache.Parallel(programs, func(i int) {
			if !c.mine(strconv.Itoa(i)) {
				return
			}
			if !c.until.IsZero() && time.Now().After(c.until) {
				r.late("pieces that there was no time for", each)
				return
			}
			j.judge(filepath.Join(dir, strconv.Itoa(i)), makePieces(rand.New(rand.NewPCG(uint64(i), 2)), each))
		})
		return nil
	}
}

type constraintJudge struct {
	r    *report
	v    compiler
	s    *cache.Snapshot
	show bool // to print the programs
}

// remarks is what somebody says about the lines of a piece, from 0.
type remarks map[int][]string

// ruled is what V says about a piece.
type ruled struct {
	remarks
	stops  bool     // it does not go on after that
	silent string   // why it says nothing of it
	vague  []string // errors without their place, of any piece of the program
}

// judge compares what V and vlupus say about each line of the pieces of a program, whose name is
// that of its folder.
func (j *constraintJudge) judge(dir string, list []piece) {
	v := j.ask(dir, list)
	l := j.look(dir, list, v)
	if j.show {
		j.print(list, v, l)
	}
	// V does not say all that is wrong when there is something else before. These are asked about
	// again without the lines that it refuses.
	var again []piece
	var from []int
	for i, p := range list {
		if onlyIn(l[i], v[i].remarks) == nil || len(v[i].remarks) == 0 || v[i].silent != "" {
			continue
		}
		p.lines = slices.Clone(p.lines)
		needed := false
		for n := range v[i].remarks {
			needed = needed || p.lines[n].instead == "?"
			p.lines[n].text = p.lines[n].instead
		}
		if needed {
			continue
		}
		again, from = append(again, p), append(from, i)
	}
	second, secondLook := make([]*ruled, len(list)), make([]remarks, len(list))
	if len(again) > 0 {
		w := j.ask(dir+"b", again)
		x := j.look(dir+"b", again, w)
		for k, i := range from {
			second[i], secondLook[i] = &w[k], x[k]
		}
		if j.show {
			fmt.Println("// Without the lines that V refuses:")
			j.print(again, w, x)
		}
	}
	closed := j.closed(dir+"c", list, v, l, second)
	alone := 0
	for i, p := range list {
		// V may have said it in the place of another piece, or without one. To ask about a piece
		// takes almost as long as about all, so it is only done with some.
		if left := slices.DeleteFunc(onlyIn(l[i], v[i].remarks), func(n int) bool {
			return closed[i][n] != nil || second[i] != nil && second[i].remarks[n] != nil
		}); len(left) > 0 && !v[i].stops && v[i].silent == "" && alone < 5 {
			alone++
			w := j.ask(fmt.Sprintf("%so%d", dir, i), list[i:i+1])[0]
			v[i].vague = w.vague
			for _, n := range left {
				if w.remarks[n] != nil {
					v[i].remarks = maps.Clone(v[i].remarks)
					if v[i].remarks == nil {
						v[i].remarks = remarks{}
					}
					v[i].remarks[n] = w.remarks[n]
				}
			}
		}
		j.compare(filepath.Base(dir)+":"+strconv.Itoa(i), p, v[i], l[i], second[i], secondLook[i], closed[i])
	}
}

// closed tells what V says about the generic functions when there are types in the place of their
// type parameters, for those with lines that only vlupus says something about.
func (j *constraintJudge) closed(dir string, list []piece, v []ruled, l []remarks, second []*ruled) []remarks {
	out := make([]remarks, len(list))
	var all []piece
	var from []int
	for i, p := range list {
		if p.open == nil || !slices.ContainsFunc(onlyIn(l[i], v[i].remarks), func(n int) bool {
			return n < p.open.lines && (second[i] == nil || second[i].remarks[n] == nil)
		}) {
			continue
		}
		for k := range p.open.types {
			all, from = append(all, p.closed(k)), append(from, i)
		}
	}
	if len(all) == 0 {
		return out
	}
	said := j.ask(dir, all)
	for k, i := range from {
		if out[i] == nil {
			out[i] = remarks{}
		}
		for n, all := range said[k].remarks {
			for _, m := range all {
				if !strings.HasPrefix(m, "mutable arguments are only allowed for") { // `mut z T` is right
					out[i][n] = append(out[i][n], m)
				}
			}
		}
	}
	if j.show {
		fmt.Println("// With types in the place of the type parameters:")
		j.print(all, said, make([]remarks, len(all)))
	}
	return out
}

// text returns the code of a piece in one line.
func (p piece) text() string {
	var out []string
	for _, l := range p.lines {
		out = append(out, strings.TrimSpace(l.text))
	}
	return strings.Join(out, " ⏎ ")
}

// onlyIn returns the lines that the first says something about and the other does not.
func onlyIn(a, b remarks) (out []int) {
	for n := range a {
		if b[n] == nil {
			out = append(out, n)
		}
	}
	slices.Sort(out)
	return out
}

func (j *constraintJudge) compare(at string, p piece, v ruled, l remarks, again *ruled, secondLook, closed remarks) {
	r := j.r
	if v.silent != "" {
		r.skip("pieces that V does not check, or not to the end: "+general(v.silent), 1, at+": "+p.lines[0].text)
		return
	}
	if len(v.remarks) == 0 && len(l) == 0 {
		r.ok("pieces that both take", 1)
		r.ok("lines that both take, with nothing wrong near", len(p.lines))
		return
	}
	for n := range p.lines {
		if v.remarks[n] == nil && l[n] == nil && !v.stops {
			r.ok("lines that both take, near others", 1)
		}
	}
	for n := range v.remarks {
		if l[n] != nil {
			r.ok("lines that both refuse", 1)
			continue
		} else if why := mistaken(p.lines[n].text, v.remarks[n]); why != "" {
			r.skip("lines that V should not refuse: "+why, 1, at+":"+strconv.Itoa(n+1)+": "+strings.TrimSpace(p.lines[n].text))
			continue
		}
		first, _, _ := strings.Cut(v.remarks[n][0], "\n")
		r.miss(general(first), at+":"+strconv.Itoa(n+1), "%s: %s: %s", p.kind, strings.TrimSpace(p.lines[n].text), strings.Join(v.remarks[n], " + "))
	}
	for _, n := range onlyIn(l, v.remarks) {
		place, line := at+":"+strconv.Itoa(n+1), strings.TrimSpace(p.lines[n].text)
		switch {
		case v.stops:
			r.skip("reports in pieces where V does not go on", 1)
		case closed[n] != nil:
			r.ok("lines that both refuse, V with a type in the place of the type parameter", 1)
		case len(v.vague) > 0:
			r.skip("reports in pieces where V says something without its place", 1, place+": "+line+": "+l[n][0]+". V: "+strings.Join(v.vague, " + "))
		case len(v.remarks) == 0:
			r.bad("false: "+general(l[n][0]), place, "%s: %s: %s. V takes all the piece: %s", p.kind, line, l[n][0], p.text())
		case again == nil:
			r.skip("reports in pieces with something else that V refuses, which other lines need", 1)
		case again.silent != "" || again.stops:
			r.skip("reports in pieces that V does not check without what it refuses", 1)
		case again.remarks[n] != nil:
			r.ok("lines that both refuse, V when nothing else is wrong", 1)
		case secondLook[n] == nil:
			r.bad("only when there is something else wrong: "+general(l[n][0]), place, "%s: %s: %s. V says of others: %s", p.kind, line, l[n][0], v.all())
		default:
			r.bad("false: "+general(l[n][0]), place, "%s: %s: %s. V says of others: %s", p.kind, line, l[n][0], v.all())
		}
	}
}

// falseError is an error of V, at the end of 2026, about code that is right: of a line, a tab and
// what V says of it.
type falseError struct {
	*regexp.Regexp
	why string
}

var falseErrors = []falseError{
	{regexp.MustCompile("\t(.* )?` \\w"), "the second argument of a type, for the blank before it"},
	{regexp.MustCompile("(sizeof\\(T\\)|T\\{\\}).*\tunknown (type|struct) `T`"), "`sizeof(T)` and `T{}` in a function with constraints"},
	{regexp.MustCompile("\tcould not infer generic type `T` in call to `own"), "a method that has the type parameter of its receiver too"},
	{regexp.MustCompile("\tunknown method or field: `Cell\\[\\w+\\]\\.own_ref`"), "a method that has the type parameter of its receiver too"},
	{regexp.MustCompile("\ttype `\\w` has no method `(get|own)`: `(Box|Cell)\\["), "a method of a generic struct that the constraint names"},
	{regexp.MustCompile("\ttype `\\w` has no method `(put|with)`: `Box\\["), "a method of a generic struct that the constraint names"},
	{regexp.MustCompile("\ttype `\\w` has no field named `(name|age)`: `(Citizen|OtherPerson)`"), "a field of a struct that the constraint names with an alias"},
}

// mistaken returns why nothing of what V says of a line is right, or "".
func mistaken(line string, all []string) (why string) {
	for _, m := range all {
		if i := slices.IndexFunc(falseErrors, func(x falseError) bool { return x.MatchString(line + "\t" + m) }); i >= 0 {
			why = falseErrors[i].why
		} else if m != "`println` can not print void expressions" { // because of the other
			return ""
		}
	}
	return why
}

// all returns what is said of all the lines.
func (t remarks) all() string {
	var out []string
	for _, n := range onlyIn(t, nil) {
		out = append(out, fmt.Sprintf("%d: %s", n+1, strings.Join(t[n], " + ")))
	}
	return strings.Join(out, "; ")
}

// ask tells what V says about each piece. V looks at the instances of the functions without
// constraints only if there is nothing else wrong in the program, so it is asked again about the
// pieces that it has nothing against.
func (j *constraintJudge) ask(dir string, list []piece) []ruled {
	out := make([]ruled, len(list))
	which := make([]int, len(list))
	for i := range which {
		which[i] = i
	}
	j.askSome(dir+"v", list, which, bodiesEnd, out)
	which = slices.DeleteFunc(which, func(i int) bool { return len(out[i].remarks) > 0 || out[i].silent != "" })
	j.askSome(dir+"i", list, which, instancesEnd, out)
	return out
}

// askSome asks V about a program with some of the pieces. If it does not get to its end, it is
// asked again without those that do not let it, or about each half if it does not say which.
func (j *constraintJudge) askSome(dir string, list []piece, which []int, end string, out []ruled) {
	for len(which) > 0 {
		path, starts, err := writePieces(dir, list, which, end)
		if err != nil {
			j.r.bad("no file", path, "%v", err)
			return
		}
		said := j.v.check(j.s.Config.Target, path)
		done, found := false, map[int]remarks{}
		var vague []string
		for text := range strings.Lines(said.loose) {
			if _, msg, ok := strings.Cut(text, `"severity":"error","message":"`); ok {
				vague = append(vague, strings.TrimSuffix(strings.TrimSpace(msg), `"}`))
			}
		}
		for _, x := range said.list {
			if x.Severity != "error" || x.File != path {
				continue
			}
			if strings.Contains(x.Message, sentinel) {
				done = true
				continue
			}
			k, _ := slices.BinarySearch(starts, x.Line+1)
			if k--; k < 0 || k == len(which) {
				j.r.skip("errors of V in what all the pieces use", 1, fmt.Sprintf("%s:%d: %s", filepath.Base(dir), x.Line, x.Message))
				continue
			}
			if found[k] == nil {
				found[k] = remarks{}
			}
			if n := x.Line - starts[k]; !slices.Contains(found[k][n], x.Message) {
				found[k][n] = append(found[k][n], x.Message)
			}
		}
		for _, i := range which {
			out[i].vague = append(out[i].vague, vague...)
		}
		for k, t := range found {
			out[which[k]].remarks, out[which[k]].stops = t, !done
		}
		if done {
			return
		}
		if len(found) == 0 && len(which) == 1 {
			out[which[0]].silent = cmp.Or(refusal(said.loose), "nothing")
			return
		}
		if len(found) == 0 {
			j.askSome(dir+"l", list, which[:len(which)/2], end, out)
			j.askSome(dir+"r", list, which[len(which)/2:], end, out)
			return
		}
		var left []int
		for k, i := range which {
			if found[k] == nil {
				left = append(left, i)
			}
		}
		which = left
	}
}

// writePieces writes a program with some of the pieces and returns the first line of each one,
// and that of what is after them.
func writePieces(dir string, list []piece, which []int, end string) (path string, starts []int, err error) {
	path = filepath.Join(dir, "main.v")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return path, nil, err
	}
	var b strings.Builder
	b.WriteString(constraintsHead)
	line := strings.Count(constraintsHead, "\n") + 1
	for _, i := range which {
		starts = append(starts, line)
		for _, l := range list[i].lines {
			b.WriteString(l.text)
			b.WriteByte('\n')
		}
		line += len(list[i].lines)
	}
	b.WriteString(end)
	return path, append(starts, line), os.WriteFile(path, []byte(b.String()), 0o644)
}

// look tells what vlupus says about each piece. Those that V cannot read are in programs of their
// own, for them not to spoil the others.
func (j *constraintJudge) look(dir string, list []piece, v []ruled) []remarks {
	out := make([]remarks, len(list))
	var whole []int
	for i := range list {
		if v[i].stops {
			j.lookSome(dir+"o"+strconv.Itoa(i), list, []int{i}, out)
		} else if v[i].silent == "" {
			whole = append(whole, i)
		}
	}
	j.lookSome(dir+"o", list, whole, out)
	return out
}

func (j *constraintJudge) lookSome(dir string, list []piece, which []int, out []remarks) {
	path, starts, err := writePieces(dir, list, which, "")
	if err != nil {
		j.r.bad("no file", path, "%v", err)
		return
	}
	found := ide.Diagnostics(j.s, path)
	if j.s.Check(path).Silent() {
		j.r.bad("vlupus says nothing about a program", dir, "")
	}
	l := j.s.File(path).Lines()
	for _, d := range found {
		if d.Severity != sema.Error {
			continue
		}
		at, _ := l.Position(d.Span.Pos())
		line := int(at) + 1
		k, _ := slices.BinarySearch(starts, line+1)
		if k--; k < 0 || k == len(which) {
			j.r.bad("false: in what all the pieces use: "+general(d.Msg), fmt.Sprintf("%s:%d:1", filepath.Base(dir), line), "%s: %s", d.Code, d.Msg)
			continue
		}
		i := which[k]
		if out[i] == nil {
			out[i] = remarks{}
		}
		out[i][line-starts[k]] = append(out[i][line-starts[k]], d.Code+": "+d.Msg)
	}
}

// print writes the pieces with what V and vlupus say of each line.
func (j *constraintJudge) print(list []piece, v []ruled, l []remarks) {
	if len(list) > 0 && list[0].lines != nil {
		fmt.Print(constraintsHead)
	}
	for i, p := range list {
		fmt.Printf("// %d: %s\n", i, p.kind)
		if v[i].silent != "" {
			fmt.Printf("// V does not check it: %s\n", v[i].silent)
		} else if v[i].stops {
			fmt.Println("// V does not go on after this one")
		}
		for n, x := range p.lines {
			fmt.Println(x.text)
			for _, m := range v[i].remarks[n] {
				fmt.Println("//\tV: " + strings.ReplaceAll(m, "\n", " "))
			}
			for _, m := range l[i][n] {
				fmt.Println("//\tvlupus: " + strings.ReplaceAll(m, "\n", " "))
			}
		}
	}
}
