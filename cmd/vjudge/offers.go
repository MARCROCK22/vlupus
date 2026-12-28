package main

import (
	"bytes"
	"cmp"
	"encoding/json"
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
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// complete-offers takes what is offered at places of the code of V, writes a line that uses
// each thing there, and lets V tell whether it exists. Next to them is one that uses
// something that does not: if V says nothing about it, it does not check that place.
func init() {
	tracks["complete-offers"] = func(c *corpus, r *report) error {
		base := cache.New(project.Detect(c.root))
		o := &offers{c: c, r: r, base: base, said: map[string]int{}, stops: map[string]int{}}
		var list []program
		for _, p := range programs(c, base) {
			// All the folders, and some of the files that are a program.
			if p.files[0] != p.input[0] || c.hash(p.files[0])/c.parts%programsOf == 0 {
				list = append(list, p)
			} else {
				r.skip("files of the programs that are not in the sample", len(p.files))
			}
		}
		// Each worker has a copy of V where it can write.
		copies := make(chan string, runtime.GOMAXPROCS(0))
		for i := range cap(copies) {
			to := fmt.Sprintf("%s-%d", c.root, i)
			if text, err := exec.Command("cp", "-al", c.root, to).CombinedOutput(); err != nil {
				return fmt.Errorf("%v: %s", err, text)
			}
			copies <- to
		}
		next := make(chan program)
		var wg sync.WaitGroup
		for range cap(copies) {
			wg.Go(func() {
				root := <-copies
				for p := range next {
					o.program(p, root)
				}
			})
		}
		slices.SortStableFunc(list, func(a, b program) int { return len(b.files) - len(a.files) })
		for _, p := range list {
			next <- p
		}
		close(next)
		wg.Wait()
		fmt.Printf("  %d programs, V took %v and the server %v\n", len(list), o.asked.Round(time.Second), o.offered.Round(time.Second))
		fmt.Println("  what V says of things that exist:")
		most(o.said)
		fmt.Println("  why V does not check a program:")
		most(o.stops)
		return nil
	}
}

func most(times map[string]int) {
	often := slices.SortedFunc(maps.Keys(times), func(a, b string) int { return cmp.Or(times[b]-times[a], strings.Compare(a, b)) })
	for _, s := range often[:min(len(often), 50)] {
		fmt.Printf("  %9d x %.200s\n", times[s], s)
	}
}

const (
	programsOf  = 3  // one of this many files that are programs
	placesOf    = 5  // in each file
	receiversOf = 25 // in each file
	afterDot    = "after a dot"
	none        = "vjudge_none"
	noneType    = "VjudgeNone"
	letters     = "abcdefghijklmnopqrstuvwxyz_ABCDEFGHIJKLMNOPQRSTUVWXYZ"
	linux       = "$if linux { %s } // vjudge %d" // V goes on after an error in one of these
	imported    = "%s // vjudge %d"
	importsOf   = 3 // one of this many programs gets other imports
)

type offers struct {
	c    *corpus
	r    *report
	base *cache.Snapshot

	mu             sync.Mutex
	said, stops    map[string]int
	asked, offered time.Duration
}

// probe is a line that uses one thing. form is how, with %s for the name.
type probe struct {
	what, path, where string
	form, name        string
	// The same with a name that does not exist, and another one after all those of the
	// place: V has to say something about both.
	none, end *probe
	says      []string
}

// written is a program with the lines that V has to check.
type written struct {
	o      *offers
	files  map[string]string // with what they have now
	probes []*probe
	seen   map[string]bool   // what does not need another line, by the form and the name
	none   map[string]*probe // by the place and the form
}

func (o *offers) write() *written {
	return &written{o: o, files: map[string]string{}, seen: map[string]bool{}, none: map[string]*probe{}}
}

func (o *offers) program(p program, root string) {
	start := time.Now()
	uses, adds, paths := o.write(), o.write(), o.write()
	for i, path := range p.files {
		src, err := os.ReadFile(path)
		if err != nil {
			o.r.bad("unreadable", o.c.rel(path), "%v", err)
			continue
		}
		s := o.base.WithOpen(path, string(src), 1)
		in := s.Check(path)
		if in == nil {
			o.r.bad("no analysis", o.c.rel(path), "")
			continue
		}
		write := func(w *written, f func(*asker)) {
			a := &asker{w: w, path: path, src: string(src), s: s, file: in.Unit.File, lines: map[int][]string{}, ends: map[int]end{}}
			f(a)
			w.files[path] = a.text()
		}
		write(uses, (*asker).places)
		if i == 0 && o.c.hash(path)/o.c.parts/programsOf%importsOf == 0 {
			write(adds, (*asker).adds)
			write(paths, (*asker).paths)
		}
	}
	o.mu.Lock()
	o.offered += time.Since(start)
	o.mu.Unlock()
	for _, w := range []*written{uses, adds, paths} {
		if len(w.probes) > 0 {
			w.judge(p, root)
		}
	}
}

// asker writes the lines of a file.
type asker struct {
	w     *written
	path  string
	src   string
	s     *cache.Snapshot
	file  *syntax.File
	lines map[int][]string // by where they go
	ends  map[int]end      // the last one of each place
	at    int
}

type end struct {
	*probe
	wrap string
}

// line is that of a probe, which has a number to find it.
func (w *written) line(p *probe, wrap string) string {
	w.probes = append(w.probes, p)
	return fmt.Sprintf(wrap, fmt.Sprintf(p.form, p.name), len(w.probes)-1)
}

func (f *asker) text() string {
	var b strings.Builder
	from := 0
	for _, at := range slices.Sorted(maps.Keys(f.lines)) {
		b.WriteString(f.src[from:at])
		b.WriteString("\n" + strings.Join(f.lines[at], "\n") + "\n")
		if e, ok := f.ends[at]; ok {
			b.WriteString(f.w.line(e.probe, e.wrap) + "\n")
		}
		from = at
	}
	return b.String() + f.src[from:]
}

// ask completes at the ¦ of code that is written at the place.
func (f *asker) ask(code string) *ide.Completion {
	before, after, _ := strings.Cut(code, "¦")
	s := f.s.WithEdited(f.s.File(f.path).Edited(f.at, f.at, "\n"+before+after+"\n"), 2)
	return ide.Complete(s, f.path, f.at+1+len(before))
}

// all is what ask gives, or what it gives after each letter if there is more.
func (f *asker) all(code string) (out []ide.Choice) {
	list := f.ask(code)
	if list == nil || !list.Partial {
		if list != nil {
			out = list.Items
		}
		return out
	}
	seen := map[string]bool{}
	for _, l := range letters {
		if list := f.ask(strings.Replace(code, "¦", string(l)+"¦", 1)); list != nil {
			for _, it := range list.Items {
				if key := fmt.Sprint(it.Label, it.Kind, it.Detail, len(it.Edits)); !seen[key] {
					seen[key] = true
					out = append(out, it)
				}
			}
		}
	}
	return out
}

// use adds a line for something that is offered, and one for something that is not.
func (f *asker) use(what, form, name, wrap string) {
	where := place(f.w.o.c, f.path, f.s.File(f.path).Lines(), f.at)
	seen := form + "\n" + name
	if what == afterDot { // of a variable, which is another one elsewhere
		seen += where
	}
	if !f.first(seen) {
		return
	}
	add := func(name string) *probe {
		p := &probe{what: what, path: f.path, where: where, form: form, name: name}
		f.lines[f.at] = append(f.lines[f.at], f.w.line(p, wrap))
		return p
	}
	fake := none
	if name[0] >= 'A' && name[0] <= 'Z' {
		fake = noneType
	}
	key := where + " " + fake + " " + form
	if f.w.none[key] == nil {
		f.w.none[key] = add(fake)
	}
	p := add(name)
	p.none, p.end = f.w.none[key], f.last(form, fake, wrap)
}

// last returns the line that ends the place.
func (f *asker) last(form, fake, wrap string) *probe {
	if _, ok := f.ends[f.at]; !ok {
		f.lines[f.at] = append(f.lines[f.at], "")
		f.ends[f.at] = end{&probe{path: f.path, form: form, name: fake}, wrap}
	}
	return f.ends[f.at].probe
}

// inserted is the name that is written for an item.
func inserted(it ide.Choice) string {
	name, _, _ := strings.Cut(cmp.Or(it.Insert, it.Label), ":")
	name, _, _ = strings.Cut(name, "(")
	return strings.TrimSpace(name)
}

// member uses something of x, "" if it is a name by itself.
func (f *asker) member(what, x string, it ide.Choice) {
	name := inserted(it)
	switch it.Kind {
	case ide.KindField, ide.KindVariable, ide.KindConstant, ide.KindEnumMember:
		f.use(what, "_ = "+x+"%s", name, linux)
	case ide.KindMethod, ide.KindFunction:
		f.use(what, x+"%s()", name, linux)
	case ide.KindStruct, ide.KindInterface, ide.KindEnum, ide.KindType:
		f.use(what, "_ = sizeof("+x+"%s)", name, linux)
	case ide.KindModule:
		if f.first("module " + name) {
			f.w.o.r.skip("a module as a name", 1)
		}
	default:
		if f.first("word " + name) {
			f.w.o.r.skip("words of V", 1)
		}
	}
}

// places asks at some blocks of the functions of the file, before their last statement:
// that is where most is declared.
func (f *asker) places() {
	var all []int
	add := func(b *syntax.Block) {
		if b == nil || len(b.Stmts) == 0 {
			return
		}
		all = append(all, b.Stmts[len(b.Stmts)-1].Pos())
	}
	for _, d := range f.file.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.Block:
				add(n)
			case *syntax.FnDecl:
				return n.Body != nil
			case *syntax.Attr:
				return false
			}
			return true
		})
	}
	hash := func(at int) uint32 { return f.w.o.c.hash(f.path + strconv.Itoa(at)) }
	slices.SortFunc(all, func(a, b int) int { return cmp.Or(cmp.Compare(hash(a), hash(b)), a-b) })
	all = slices.Compact(all)
	receivers := 0
	for i, at := range all[:min(len(all), placesOf)] {
		f.at = at
		var items []ide.Choice
		if i == 0 {
			items = f.all("¦")
		} else if list := f.ask("¦"); list != nil {
			items = list.Items
		}
		type value struct{ name, typ string }
		var values []value
		for _, it := range items {
			if len(it.Edits) > 0 {
				continue
			}
			f.member("a name", "", it)
			switch it.Kind {
			case ide.KindVariable, ide.KindConstant:
				values = append(values, value{inserted(it), it.Detail})
			case ide.KindModule:
				if name := inserted(it); i == 0 && name != "C" && name != "JS" && f.first("in module "+name) {
					f.module(name)
				}
			case ide.KindStruct:
				f.literal(inserted(it))
			case ide.KindEnum:
				f.enum(inserted(it))
			}
		}
		// The members of the values, and then those of their fields.
		for n := 0; n < len(values) && receivers < receiversOf; n++ {
			x := values[n]
			typ := strings.TrimLeft(x.typ, "&")
			if typ == "" || typ[0] == '?' || typ[0] == '!' || !f.first("of "+kindOf(typ)) {
				continue
			}
			receivers++
			for _, it := range f.all("_ = " + x.name + ".¦") {
				f.member(afterDot, x.name+".", it)
				if it.Kind == ide.KindField && strings.Count(x.name, ".") < 3 {
					values = append(values, value{x.name + "." + inserted(it), it.Detail})
				}
			}
		}
		if i == 0 {
			for _, it := range f.all("mut vjudge := []¦{}") {
				if it.Kind != ide.KindModule && it.Kind != ide.KindKeyword && len(it.Edits) == 0 {
					f.use("a type", "_ = []%s{}", inserted(it), linux)
				}
			}
		}
	}
}

// kindOf is typ, but that of any list for a list: they have the same members.
func kindOf(typ string) string {
	if strings.HasPrefix(typ, "[]") {
		return "[]"
	}
	if strings.HasPrefix(typ, "map[") {
		return "map"
	}
	return typ
}

func (f *asker) first(what string) bool {
	if f.w.seen[what] {
		return false
	}
	f.w.seen[what] = true
	return true
}

func (f *asker) module(name string) {
	for _, it := range f.all("_ = " + name + ".¦") {
		f.member("of a module", name+".", it)
		switch it.Kind {
		case ide.KindStruct:
			f.literal(name + "." + inserted(it))
		case ide.KindEnum:
			f.enum(name + "." + inserted(it))
		}
	}
}

// literal uses the fields of a struct.
func (f *asker) literal(name string) {
	if !f.first("literal " + name) {
		return
	}
	for _, it := range f.all("_ = " + name + "{¦}") {
		if it.Kind == ide.KindField {
			f.use("a field in a literal", "_ = "+name+"{%s: unsafe { nil }}", inserted(it), linux)
		}
	}
}

// enum uses the values of an enum, with its name and without.
func (f *asker) enum(name string) {
	if !f.first("enum " + name) {
		return
	}
	value := ""
	for _, it := range f.all("_ = " + name + ".¦") {
		f.member("of an enum", name+".", it)
		if it.Kind == ide.KindEnumMember {
			value = inserted(it)
		}
	}
	if value == "" {
		return
	}
	for _, it := range f.all("_ = " + name + "." + value + " == .¦") {
		f.use("a value without its enum", "_ = "+name+"."+value+" == .%s", inserted(it), linux)
	}
}

// adds uses what comes with an import of its module.
func (f *asker) adds() {
	i := slices.IndexFunc(f.file.Decls, func(d syntax.Stmt) bool {
		fn, ok := d.(*syntax.FnDecl)
		return ok && fn.Body != nil && len(fn.Body.Stmts) > 0
	})
	if i < 0 {
		return
	}
	body := f.file.Decls[i].(*syntax.FnDecl).Body
	f.at = body.Stmts[len(body.Stmts)-1].Pos()
	added := map[string]string{} // the import for each name
	take := func(x string, items []ide.Choice) (modules []string) {
		for _, it := range items {
			if len(it.Edits) != 1 {
				continue
			}
			line := strings.TrimSpace(it.Edits[0].New)
			path, ok := strings.CutPrefix(line, "import ")
			name := path[strings.LastIndexByte(path, '.')+1:]
			if !ok || strings.ContainsAny(path, " \n") {
				f.w.o.r.bad("an edit that is not an import", place(f.w.o.c, f.path, f.s.File(f.path).Lines(), f.at), "%q", it.Edits[0].New)
				continue
			}
			if was, ok := added[name]; ok && was != line {
				continue
			}
			if _, ok := added[name]; !ok {
				if len(added) == 30 {
					continue
				}
				added[name] = line
				at := it.Edits[0].Span.Pos()
				p := &probe{what: "an import that is added", path: f.path, where: f.w.o.c.rel(f.path), form: "import %s", name: path}
				f.lines[at] = append(f.lines[at], strings.Replace(it.Edits[0].New, line, f.w.line(p, imported), 1))
				p.end = f.last("%s()", none, linux)
			}
			if it.Kind == ide.KindModule {
				modules = append(modules, name)
			} else {
				f.member("what adds an import", x, it)
			}
		}
		return modules
	}
	modules := take("", f.all("¦"))
	for _, m := range modules {
		take(m+".", f.all("_ = "+m+".¦"))
	}
}

// paths uses the paths and the symbols that an import can have.
func (f *asker) paths() {
	n := len(f.file.Imports)
	if n == 0 {
		return
	}
	f.at = f.file.Imports[n-1].End()
	for _, it := range f.all("import ¦") {
		if f.w.o.c.hash(f.path+it.Label)%10 != 0 {
			continue
		}
		path := it.Label
		for under := f.all("import " + path + ".¦"); len(under) > 0; under = f.all("import " + path + ".¦") {
			path += "." + under[f.w.o.c.hash(path)%uint32(len(under))].Label
		}
		f.use("the path of an import", "import %s as _", path, imported)
	}
	for _, d := range f.file.Imports[:min(n, 4)] {
		var names []string
		for _, id := range d.Path {
			names = append(names, id.Name)
		}
		path := strings.Join(names, ".")
		for _, it := range f.all("import " + path + " { ¦ }") {
			if f.w.o.c.hash(f.path+it.Label)%4 == 0 {
				f.use("a symbol of an import", "import "+path+" { %s }", inserted(it), imported)
			}
		}
	}
}

// judge lets V check the program, and compares what it says of the lines.
func (w *written) judge(p program, root string) {
	c, r := w.o.c, w.o.r
	at := map[string]*probe{} // by file and line
	mine := slices.DeleteFunc(slices.Clone(w.probes), func(x *probe) bool { return !slices.Contains(p.files, x.path) })
	copied := func(path string) string { return filepath.Join(root, filepath.FromSlash(c.rel(path))) }
	if len(mine) == 0 {
		return
	}
	for _, path := range p.files {
		text, ok := w.files[path]
		if !ok {
			continue
		}
		n := 0
		for line := range strings.Lines(text) {
			n++
			if _, id, ok := strings.Cut(strings.TrimSuffix(line, "\n"), "// vjudge "); ok {
				if i, err := strconv.Atoi(id); err == nil {
					at[fmt.Sprint(copied(path), ":", n)] = w.probes[i]
				}
			}
		}
		os.Remove(copied(path)) // it is the same file as that of the other copies
		if err := os.WriteFile(copied(path), []byte(text), 0o644); err != nil {
			r.bad("unwritable", c.rel(path), "%v", err)
		}
		defer func() {
			os.Remove(copied(path))
			if err := os.Link(path, copied(path)); err != nil {
				r.bad("unwritable", c.rel(path), "%v", err)
			}
		}()
	}
	args := []string{"-check", "-json-errors"}
	for _, in := range p.input {
		args = append(args, copied(in))
	}
	start := time.Now()
	cmd := exec.Command(filepath.Join(root, "v"), args...)
	cmd.Dir = root
	text, _ := cmd.CombinedOutput()
	other, checked := "", false
	for line := range bytes.Lines(text) {
		var e struct {
			File, Severity, Message string
			Line                    int
		}
		if json.Unmarshal(line, &e) != nil || e.Severity != "error" {
			continue
		}
		if !filepath.IsAbs(e.File) {
			e.File = filepath.Join(root, e.File)
		}
		if p := at[fmt.Sprint(e.File, ":", e.Line)]; p != nil {
			p.says = append(p.says, e.Message)
			checked = true
		} else if other == "" {
			other = e.Message
		}
	}
	// One of them has the fault, or V changed the names that several have, and the places.
	if len(p.input) > 1 && (!checked || bytes.Contains(text, []byte("vbatch"))) {
		for _, x := range mine {
			x.says = nil
		}
		for _, path := range p.files {
			w.judge(program{[]string{path}, []string{path}}, root)
		}
		return
	}
	w.o.mu.Lock()
	defer w.o.mu.Unlock()
	w.o.asked += time.Since(start)
	if !checked {
		w.o.stops[quoted.ReplaceAllString(other, "`…`")]++
	}
	for _, x := range mine {
		if x.end == nil { // it does not exist
			continue
		}
		code := fmt.Sprintf(x.form, x.name)
		if x.none != nil && len(x.none.says) == 0 || len(x.end.says) == 0 {
			r.skip("V does not check the place", 1)
			continue
		}
		bad := ""
		for _, m := range x.says {
			if x.none == nil || unknown.MatchString(m) || slices.ContainsFunc(x.none.says, func(n string) bool {
				return m == strings.NewReplacer(none, x.name, noneType, x.name).Replace(n)
			}) {
				bad = m
			}
			w.o.said[quoted.ReplaceAllString(m, "`…`")]++
		}
		if bad != "" {
			r.bad("V does not know "+x.what, x.where, "%s: %s", code, bad)
		} else {
			r.ok("V knows "+x.what, 1)
		}
	}
}

var (
	unknown = regexp.MustCompile(`\b(private|not public|unknown|undefined|not found|does not exist|not declared|no such|has no|cannot find)\b`)
	quoted  = regexp.MustCompile("`[^`]*`|'[^']*'|\"[^\"]*\"")
)
