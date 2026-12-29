package main

import (
	"cmp"
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/sema"
)

// reasons are those that can be true of any new name.
var reasons = []string{
	"has a meaning of its own", "is a name of ", "is provided by the language", "modules are named after their directory",
	"is also the name of its template", "a `$if` can only ask for",
}

// refused counts a refusal. It is false if its reason cannot be true of a new name. Why a
// name that V needs has to stay is in meanings, and those that the compiler has are for
// needed.
func (j *renames) refused(o *sema.Object, at point, err error) bool {
	why := err.Error()
	if _, which, ok := strings.Cut(why, goes); ok {
		if x := j.declared(o); x != nil && x.why != nil {
			j.mu.Lock()
			if j.with[o.Name+which] == nil {
				j.with[o.Name+which] = x
			}
			j.mu.Unlock()
		}
		j.r.ok("refused with another name that has to stay", 1)
		return true
	}
	if strings.Contains(why, looked) {
		j.r.ok("refused, for the compiler of V has the name", 1)
		return true
	}
	i := slices.IndexFunc(reasons, func(reason string) bool { return strings.Contains(why, reason) })
	if i < 0 {
		return false
	}
	name := o.Name
	switch {
	case o.Kind == sema.ModuleObj && o.Magic && o.Import != "":
		name = "main."
	case o.Kind == sema.ModuleObj && !o.Magic:
		name = "import"
	case strings.HasPrefix(reasons[i], "is also the name of its template"):
		name = "template"
	case strings.HasPrefix(reasons[i], "a `$if`"):
		name = "attribute"
	case o.Lang != "":
		name, _, _ = strings.Cut(o.Lang, ".")
		name += "."
	case strings.HasPrefix(reasons[i], "is a name of "):
		_, lang, _ := strings.Cut(why, reasons[i]) // not always that of its owner: a struct inside of one of C has no name
		name = lang + " " + kindNames[o.Kind]
	}
	if strings.HasPrefix(name, "JS ") {
		// Of the code for JavaScript, V 0.5.3 only runs JS.eval and what prints a text.
		j.r.skip("names of the members of JavaScript, which V does not run", 1, j.place(at))
		return true
	}
	if _, ok := meanings[name]; !ok {
		j.r.bad("refusal that nobody verifies", j.place(at), "`%s`: %s", name, why)
		return true
	}
	j.r.ok("refused, and V shows why: "+strings.TrimSpace(reasons[i])+" "+name, 1)
	return true
}

// meaning is a program that V does not take, or that prints something else, when what it has
// as NAME gets another name.
type meaning struct{ old, flags, src string }

// meanings has one for each name that the server does not change. If a program runs, only
// the lines with a > count.
var meanings = map[string]meaning{
	"main":            {src: "fn NAME() {\n\tprintln('> 1')\n}\n"},
	"init":            {src: "fn NAME() {\n\tprintln('> 1')\n}\n\nfn main() {}\n"},
	"cleanup":         {src: "fn NAME() {\n\tprintln('> 1')\n}\n\nfn main() {}\n"},
	"testsuite_begin": {src: "fn NAME() {\n\tprintln('> 1')\n}\n\nfn test_a() {\n\tassert true\n}\n"},
	"testsuite_end":   {src: "fn NAME() {\n\tprintln('> 1')\n}\n\nfn test_a() {\n\tassert true\n}\n"},
	"before_each":     {src: "fn NAME() {\n\tprintln('> 1')\n}\n\nfn test_a() {\n\tassert true\n}\n"},
	"after_each":      {src: "fn NAME() {\n\tprintln('> 1')\n}\n\nfn test_a() {\n\tassert true\n}\n"},
	"str":             {src: "struct A {}\n\nfn (a A) NAME() string {\n\treturn '> 1'\n}\n\nfn main() {\n\tprintln(A{})\n}\n"},
	"free":            {flags: "-autofree", src: "struct A {\n\tx int\n}\n\nfn (a &A) NAME() {\n\tprintln('> 1')\n}\n\nfn f() {\n\ta := A{1}\n\tprintln(a.x)\n}\n\nfn main() {\n\tf()\n}\n"},
	"drop":            {src: "import time\n\nstruct A {\n\tdone chan int\n}\n\nfn (mut a A) NAME() {\n\ta.done <- 1\n}\n\nfn make(done chan int) A {\n\treturn A{\n\t\tdone: done\n\t}\n}\n\nfn main() {\n\tdone := chan int{cap: 1}\n\tspawn make(done)\n\tselect {\n\t\tx := <-done {\n\t\t\tprintln('> ${x}')\n\t\t}\n\t\t5 * time.second {\n\t\t\tprintln('> 0')\n\t\t}\n\t}\n}\n"},
	"next":            {src: "struct A {\nmut:\n\tn int\n}\n\nfn (mut a A) NAME() ?int {\n\tif a.n > 1 {\n\t\treturn none\n\t}\n\ta.n++\n\treturn a.n\n}\n\nfn main() {\n\tfor x in A{} {\n\t\tprintln('> ${x}')\n\t}\n}\n"},
	"it":              {src: "fn main() {\n\tprintln('> ${[1, 2].map(NAME * 2)}')\n}\n"},
	"a":               {src: "fn main() {\n\tmut l := [1, 2]\n\tl.sort(NAME > b)\n\tprintln('> ${l}')\n}\n"},
	"b":               {src: "fn main() {\n\tmut l := [1, 2]\n\tl.sort(a > NAME)\n\tprintln('> ${l}')\n}\n"},
	"index":           {src: "fn main() {\n\tprintln('> ${[]int{len: 3, init: NAME}}')\n}\n"},
	"err":             {src: "fn f() ! {\n\treturn error('no')\n}\n\nfn main() {\n\tf() or { println('> ${NAME}') }\n}\n"},
	"import":          {old: "os", src: "import NAME\n\nfn main() {\n\tprintln('> ${NAME.args.len}')\n}\n"},
	"main.":           {old: "main", flags: "-check", src: "const value = 1\n\nfn main() {\n\tx := NAME.value\n\tprintln(x)\n}\n"},
	"ctx":             {flags: "-check", src: "import veb\n\nstruct App {}\n\nstruct Context {\n\tveb.Context\n}\n\nfn (mut app App) index() veb.Result {\n\treturn NAME.text('hi')\n}\n\nfn main() {\n\tmut app := &App{}\n\tveb.run[App, Context](mut app, 8080)\n}\n"},
	"Context":         {flags: "-check", src: "import veb\n\nstruct App {}\n\nstruct NAME {\n\tveb.Context\n}\n\nfn (mut app App) index() veb.Result {\n\treturn ctx.text('hi')\n}\n\nfn main() {\n\tmut app := &App{}\n\tveb.run[App, NAME](mut app, 8080)\n}\n"},
	"template":        {old: "page", flags: "-check", src: "import veb\n\nstruct App {}\n\nstruct Context {\n\tveb.Context\n}\n\nfn (mut app App) NAME() veb.Result {\n\treturn $veb.html()\n}\n\nfn main() {\n\tmut app := &App{}\n\tveb.run[App, Context](mut app, 8080)\n}\n"},
	"html":            {src: "import veb\n\nstruct App {}\n\nstruct Context {\n\tveb.Context\n}\n\nfn (mut ctx Context) NAME(s string) veb.Result {\n\tprintln('> 1')\n\treturn veb.no_result()\n}\n\nfn (app &App) page(mut ctx Context) veb.Result {\n\treturn $veb.html()\n}\n\nfn main() {\n\tapp := &App{}\n\tmut ctx := Context{}\n\tapp.page(mut ctx)\n}\n"},
	"attribute":       {old: "name", src: "@[attribute]\nstruct Label {\n\tNAME string\n}\n\n@[Label('big')]\nstruct A {}\n\nfn main() {\n\t$for attr in A.attributes {\n\t\t$if attr is Label {\n\t\t\t$if attr.NAME == 'big' {\n\t\t\t\tprintln('> 1')\n\t\t\t}\n\t\t}\n\t}\n}\n"},
	"C.":              {old: "puts", src: "fn C.NAME(&char) int\n\nfn main() {\n\tC.NAME(c'> 1')\n}\n"},
	"C field":         {old: "tm_sec", src: "#include <time.h>\n\nstruct C.tm {\n\tNAME int\n}\n\nfn main() {\n\tt := C.tm{\n\t\tNAME: 7\n\t}\n\tprintln('> ${t.NAME}')\n}\n"},
	"JS.":             {old: "eval", flags: "-b js", src: "fn JS.NAME(string) int\n\nfn main() {\n\tJS.NAME(\"console.log('> 1')\".str)\n}\n"},
	// What it asks of who runs it has the name.
	"WASM.": {old: "sum_bytes", src: "import os\n\nfn main() {\n\tfile := os.join_path(os.dir(@FILE), 'host')\n\tos.write_file(file + '.wasm.v', '@[wasm_import_namespace: \"env\"]\\nfn WASM.NAME(x int) int\\n\\npub fn give(x int) int {\\n\\treturn WASM.NAME(x)\\n}\\n')!\n\tmade := os.exec([@VEXE, '-b', 'wasm', '-o', file + '.wasm', file + '.wasm.v'])\n\tif made.exit_code != 0 {\n\t\tpanic(made.output)\n\t}\n\tasks := os.read_file(file + '.wasm')!.contains('sum_bytes')\n\tprintln('> ${asks}')\n}\n"},
}

func init() {
	for op, value := range map[string]string{"+": "3", "-": "-1", "*": "2", "/": "0", "%": "1", "**": "1"} {
		meanings[op] = meaning{src: "struct A {\n\tx int\n}\n\nfn (a A) NAME (b A) A {\n\treturn A{" + value + "}\n}\n\nfn main() {\n\tprintln('> ${(A{1} " + op + " A{2}).x}')\n}\n"}
	}
	for _, op := range []string{"==", "<"} {
		meanings[op] = meaning{src: "struct A {\n\tx int\n}\n\nfn (a A) NAME (b A) bool {\n\treturn a.x == 1\n}\n\nfn main() {\n\tprintln('> ${A{1} " + op + " A{2}}')\n}\n"}
	}
	meanings["[]"] = meaning{src: "struct A {\n\tx int\n}\n\nfn (a A) NAME (i int) int {\n\treturn i\n}\n\nfn main() {\n\tprintln('> ${A{1}[2]}')\n}\n"}
	meanings["[]="] = meaning{src: "struct A {\nmut:\n\tx int\n}\n\nfn (mut a A) NAME (i int, x int) {\n\ta.x = x\n}\n\nfn main() {\n\tmut a := A{1}\n\ta[0] = 2\n\tprintln('> ${a.x}')\n}\n"}
}

var printed = regexp.MustCompile(`(?m)^> .*$`)

// reason has V see the programs of the names that are for this part, as they are and with
// another name.
func (j *renames) reason() error {
	var wg sync.WaitGroup
	fail := make(chan error, len(meanings))
	for name, m := range meanings {
		if j.c.mine("the name " + name) {
			wg.Go(func() { fail <- j.prove(name, m) })
		}
	}
	wg.Wait()
	close(fail)
	var all []error
	for err := range fail {
		all = append(all, err)
	}
	return errors.Join(all...)
}

func (j *renames) prove(name string, m meaning) error {
	dir, err := os.MkdirTemp("", "name")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	v := filepath.Join(j.c.root, "v")
	run := func(args ...string) (out string, ok bool) {
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
		defer cancel()
		cmd := exec.CommandContext(ctx, v, args...)
		cmd.WaitDelay = 10 * time.Second
		b, err := cmd.CombinedOutput()
		return colors.ReplaceAllString(string(b), ""), err == nil
	}
	if m.flags == "-autofree" {
		// It takes another compiler, which V would make with all the optimizations.
		own := v + "-ownership"
		if out, ok := run("-d", "ownership", "-gc", "none", "-prealloc", "-o", own, filepath.Join(j.c.root, "cmd", "v")); !ok {
			return errors.New("V does not make its compiler for -autofree: " + whyFailed(out))
		}
		defer os.Remove(own)
		v = own
	}
	if err := os.WriteFile(filepath.Join(dir, "page.html"), []byte("<p>hi</p>\n"), 0o644); err != nil {
		return err
	}
	try := func(file, as string) (said []string, out string, ok bool) {
		args := strings.Fields(m.flags)
		switch {
		case strings.Contains(m.src, "fn test_"):
			file += "_test"
		case m.flags != "-check":
			args = append(args, "run")
		}
		file = filepath.Join(dir, file+".v")
		if err = os.WriteFile(file, []byte(strings.ReplaceAll(m.src, "NAME", as)), 0o644); err != nil {
			return nil, "", false
		}
		out, ok = run(append(args, file)...)
		return printed.FindAllString(out, -1), out, ok
	}
	was, out, ok := try("old", cmp.Or(m.old, name))
	if err == nil && (!ok || len(was) == 0 && m.flags != "-check") {
		j.r.bad("program for a name that V does not take", "rename_why.go:1:1", "`%s`: %s", name, whyFailed(out))
	} else if now, _, ok := try("new", "other_name"); err == nil && ok && slices.Equal(was, now) {
		j.r.bad("refusal without a reason", "rename_why.go:1:1", "`%s`", name)
	} else {
		j.r.ok("names that V needs, as a program shows", 1)
	}
	return err
}
