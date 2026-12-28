package main

import (
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

// reasons are those that can be true of any new name.
var reasons = []string{
	"has a meaning of its own", "is a name of ", "is provided by the language", "modules are named after their directory",
}

// refusal is a name, or a group of them, that the server does not rename.
type refusal struct {
	n      int
	at     spot // one of the places
	reason string
}

// refused counts a refusal. It is false if its reason cannot be true of a new name.
func (j *renames) refused(o *sema.Object, at spot, err error) bool {
	i := slices.IndexFunc(reasons, func(why string) bool { return strings.Contains(err.Error(), why) })
	if i < 0 {
		return false
	}
	name := o.Name
	switch {
	case o.Kind == sema.ModuleObj && o.Magic && o.Import != "":
		name = "main."
	case o.Kind == sema.ModuleObj && !o.Magic:
		name = "import"
	case o.Lang != "":
		name = o.Lang + "."
	}
	j.mu.Lock()
	defer j.mu.Unlock()
	if j.refusals == nil {
		j.refusals = map[string]*refusal{}
	}
	if j.refusals[name] == nil {
		j.refusals[name] = &refusal{at: at, reason: strings.TrimSpace(reasons[i])}
	}
	j.refusals[name].n++
	return true
}

// meanings are programs that V does not take, or that print something else, when what they
// have as NAME gets another name. Each one is for a name that the server does not change.
// Only the lines with a > count.
var meanings = map[string]struct{ old, flags, src string }{
	"main":            {src: "fn NAME() {\n\tprintln('> 1')\n}\n"},
	"init":            {src: "fn NAME() {\n\tprintln('> 1')\n}\n\nfn main() {}\n"},
	"cleanup":         {src: "fn NAME() {\n\tprintln('> 1')\n}\n\nfn main() {}\n"},
	"testsuite_begin": {src: "fn NAME() {\n\tprintln('> 1')\n}\n\nfn test_a() {\n\tassert true\n}\n"},
	"testsuite_end":   {src: "fn NAME() {\n\tprintln('> 1')\n}\n\nfn test_a() {\n\tassert true\n}\n"},
	"before_each":     {src: "fn NAME() {\n\tprintln('> 1')\n}\n\nfn test_a() {\n\tassert true\n}\n"},
	"after_each":      {src: "fn NAME() {\n\tprintln('> 1')\n}\n\nfn test_a() {\n\tassert true\n}\n"},
	"str":             {src: "struct A {}\n\nfn (a A) NAME() string {\n\treturn '> 1'\n}\n\nfn main() {\n\tprintln(A{})\n}\n"},
	"free":            {flags: "-autofree", src: "struct A {\n\tx int\n}\n\nfn (a &A) NAME() {\n\tprintln('> 1')\n}\n\nfn f() {\n\ta := A{1}\n\tprintln(a.x)\n}\n\nfn main() {\n\tf()\n}\n"},
	"next":            {src: "struct A {\nmut:\n\tn int\n}\n\nfn (mut a A) NAME() ?int {\n\tif a.n > 1 {\n\t\treturn none\n\t}\n\ta.n++\n\treturn a.n\n}\n\nfn main() {\n\tfor x in A{} {\n\t\tprintln('> ${x}')\n\t}\n}\n"},
	"it":              {src: "fn main() {\n\tprintln('> ${[1, 2].map(NAME * 2)}')\n}\n"},
	"a":               {src: "fn main() {\n\tmut l := [1, 2]\n\tl.sort(NAME > b)\n\tprintln('> ${l}')\n}\n"},
	"b":               {src: "fn main() {\n\tmut l := [1, 2]\n\tl.sort(a > NAME)\n\tprintln('> ${l}')\n}\n"},
	"index":           {src: "fn main() {\n\tprintln('> ${[]int{len: 3, init: NAME}}')\n}\n"},
	"err":             {src: "fn f() ! {\n\treturn error('no')\n}\n\nfn main() {\n\tf() or { println('> ${NAME}') }\n}\n"},
	"import":          {old: "os", src: "import NAME\n\nfn main() {\n\tprintln('> ${NAME.args.len}')\n}\n"},
	"main.":           {old: "main", src: "fn f() int {\n\treturn 1\n}\n\nfn main() {\n\tprintln('> ${NAME.f()}')\n}\n"},
	"C.":              {old: "puts", src: "fn C.NAME(&char) int\n\nfn main() {\n\tC.NAME(c'> 1')\n}\n"},
	"JS.":             {old: "log", flags: "-b js", src: "fn JS.console.NAME(any)\n\nfn main() {\n\tJS.console.NAME('> 1'.str)\n}\n"},
}

func init() {
	for op, value := range map[string]string{"+": "3", "-": "-1", "*": "2", "/": "0", "%": "1", "**": "1", "|": "3", "&": "0", "^": "3", "<<": "4", ">>": "0"} {
		meanings[op] = struct{ old, flags, src string }{src: "struct A {\n\tx int\n}\n\nfn (a A) NAME (b A) A {\n\treturn A{" + value + "}\n}\n\nfn main() {\n\tprintln('> ${(A{1} " + op + " A{2}).x}')\n}\n"}
	}
	for _, op := range []string{"==", "<"} {
		meanings[op] = struct{ old, flags, src string }{src: "struct A {\n\tx int\n}\n\nfn (a A) NAME (b A) bool {\n\treturn a.x == 1\n}\n\nfn main() {\n\tprintln('> ${A{1} " + op + " A{2}}')\n}\n"}
	}
	meanings["[]"] = struct{ old, flags, src string }{src: "struct A {\n\tx int\n}\n\nfn (a A) NAME (i int) int {\n\treturn i\n}\n\nfn main() {\n\tprintln('> ${A{1}[2]}')\n}\n"}
	meanings["[]="] = struct{ old, flags, src string }{src: "struct A {\nmut:\n\tx int\n}\n\nfn (mut a A) NAME (i int, x int) {\n\ta.x = x\n}\n\nfn main() {\n\tmut a := A{1}\n\ta[0] = 2\n\tprintln('> ${a.x}')\n}\n"}
}

var told = regexp.MustCompile(`(?m)^> .*$`)

// reason has V run a program for each name that was refused, as it is and with another name.
func (j *renames) reason() error {
	dir := j.c.root + "-names"
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	names := slices.Sorted(maps.Keys(j.refusals))
	fail := make([]error, len(names))
	cache.Parallel(len(names), func(i int) {
		name, r := names[i], j.refusals[names[i]]
		m, ok := meanings[name]
		if !ok {
			j.r.bad("refusal that nobody verifies", j.place(r.at), "`%s`: %s", name, r.reason)
			return
		}
		run := func(as string) (out string, ok bool) {
			file := filepath.Join(dir, fmt.Sprintf("p%d_%d.v", i, len(as)))
			args := append(strings.Fields(m.flags), "run", file)
			if strings.Contains(m.src, "fn test_") {
				file = strings.TrimSuffix(file, ".v") + "_test.v"
				args = []string{file}
			}
			if err := os.WriteFile(file, []byte(strings.ReplaceAll(m.src, "NAME", as)), 0o644); err != nil {
				fail[i] = err
				return "", false
			}
			b, err := exec.Command(filepath.Join(j.c.root, "v"), args...).CombinedOutput()
			return string(b), err == nil
		}
		old := m.old
		if old == "" {
			old = name
		}
		before, ok := run(old)
		if want := told.FindAllString(before, -1); !ok || len(want) == 0 {
			j.r.bad("program for a name that V does not take", j.place(r.at), "`%s`: %s", name, failure(before))
		} else if after, ok := run("other_name"); ok && slices.Equal(want, told.FindAllString(after, -1)) {
			j.r.bad("refusal without a reason", j.place(r.at), "`%s`: %s", name, r.reason)
		} else {
			j.r.ok("refused, and V shows why: "+r.reason+" "+name, r.n)
		}
	})
	for _, err := range fail {
		if err != nil {
			return err
		}
	}
	return nil
}
