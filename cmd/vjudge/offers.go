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
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// complete-offers takes what is offered at places of the code of V, writes a line that uses
// each thing there, and lets V tell whether it exists. After them come others that use
// something that does not: if V says nothing about them, it does not check the place.
func init() {
	tracks["complete-offers"] = func(c *corpus, r *report) error {
		base := cache.New(project.Detect(c.root))
		o := &offers{c: c, r: r, base: base, said: map[string]int{}, stops: map[string]int{}}
		of, err := programs()
		if err != nil {
			return err
		}
		var list []vbuild
		for _, p := range bundles(c, base, of) {
			if strings.Contains(p.flags, "-b ") {
				r.skip("files for JavaScript and WebAssembly, which V does not check", len(p.files))
				continue
			}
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
		next := make(chan vbuild)
		var wg sync.WaitGroup
		for range cap(copies) {
			wg.Go(func() {
				root := <-copies
				for p := range next {
					o.program(p, root)
				}
			})
		}
		slices.SortStableFunc(list, func(a, b vbuild) int { return len(b.files) - len(a.files) })
		for _, p := range list {
			next <- p
		}
		close(next)
		wg.Wait()
		fmt.Printf("  %d programs, V took %v and the server %v\n", len(list), o.asked.Round(time.Second), o.offered.Round(time.Second))
		fmt.Println("  what V says of things that exist, and of what it does not reach:")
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
	addedOf     = 3  // one of this many programs gets other imports
	modulesOf   = 20 // and it is one of this many
	placesOf    = 5  // in each file
	receiversOf = 25 // in each file

	afterDot  = "after a dot"
	aVariable = "a variable"
	aSymbol   = "a symbol of an import"

	anyValue = "_ = %s"
	inBlock  = "if true { %s } // vjudge %d"
	imported = "%s // vjudge %d"
	letters  = "abcdefghijklmnopqrstuvwxyz_ABCDEFGHIJKLMNOPQRSTUVWXYZ"
)

type offers struct {
	c    *corpus
	r    *report
	base *cache.Snapshot

	mu             sync.Mutex
	said, stops    map[string]int
	asked, offered time.Duration
}

// probe is a line that uses one thing.
type probe struct {
	what, path, where string
	at                int
	form, name        string // how it is used, with %s for the name
	wrap              string // the line, with %s for that and %d for its number
	none              *probe // V has to complain about this one, which comes later
	alone             bool   // and then no error is right
	maybe             bool   // it is declared for a flag that V may not have
	says              []string
}

// sheet is a program with the lines that V has to check.
type sheet struct {
	o      *offers
	files  map[string]string // as they are
	probes []*probe
	nones  []*probe
	seen   map[string]bool   // what does not need another line
	none   map[string]*probe // by the place and the form
}

func (o *offers) write() *sheet {
	return &sheet{o: o, files: map[string]string{}, seen: map[string]bool{}, none: map[string]*probe{}}
}

func (o *offers) program(p vbuild, root string) {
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
		write := func(w *sheet, f func(*chooser)) {
			w.files[path] = string(src)
			f(&chooser{w: w, path: path, s: s, file: in.Unit.File, flags: strings.Fields(p.flags)})
		}
		write(uses, (*chooser).places)
		if i == 0 && o.c.hash(path)/o.c.parts/programsOf%addedOf == 0 {
			write(adds, (*chooser).adds)
			write(paths, (*chooser).paths)
		}
	}
	o.mu.Lock()
	o.offered += time.Since(start)
	o.mu.Unlock()
	for _, w := range []*sheet{uses, adds, paths} {
		if len(w.probes) > 0 {
			w.judge(p, root)
		}
	}
}

// chooser chooses the lines of a file.
type chooser struct {
	w     *sheet
	path  string
	s     *cache.Snapshot
	file  *syntax.File
	flags []string
	at    int
	maybe bool // what is asked about is of something that V may not have
}

// ask completes at the ¦ of code that is written at the place.
func (f *chooser) ask(code string) *ide.Completion {
	before, after, _ := strings.Cut(code, "¦")
	s := f.s.WithEdited(f.s.File(f.path).Edited(f.at, f.at, "\n"+before+after+"\n"), 2)
	return ide.Complete(s, f.path, f.at+1+len(before))
}

// all is what ask gives, or what it gives after each letter if there is more.
func (f *chooser) all(code string) (out []ide.Choice) {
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

// use adds a line for something that is offered.
func (f *chooser) use(what, form, name, wrap string, it ide.Choice) {
	seen := form + "\n" + name
	if what == afterDot || what == aVariable { // it is another one elsewhere
		seen += strconv.Itoa(f.at)
	}
	if f.first(seen) {
		p := f.probe(what, form, name, wrap)
		p.none, p.maybe = f.nothing(form, name, wrap), f.maybe || f.doubtful(it.Object())
		f.w.probes = append(f.w.probes, p)
	}
}

// doubtful reports whether V may be right in not having o, for it builds the program with other
// flags than the server.
func (f *chooser) doubtful(o *sema.Object) bool {
	if o == nil || o.Unsure || o.Unit == nil || o.Pkg == nil {
		return o != nil && o.Unsure
	}
	in := f.s.Check(f.path)
	if o.Kind == sema.GlobalObj && slices.ContainsFunc(in.Unit.Imports, func(im sema.Import) bool {
		return in.World.Resolve(in.Unit, im.Path) == o.Pkg.Key && f.conditional(im.Decl)
	}) {
		return true
	}
	v, given, has := project.Target{OS: "linux", Arch: "amd64"}, map[string]bool{"v3_backend": true}, "boehm"
	for i, flag := range f.flags[:max(len(f.flags)-1, 0)] {
		switch next := f.flags[i+1]; flag {
		case "-os":
			v.OS, has = next, "none"
		case "-arch":
			v.Arch, has = next, "none"
		case "-d":
			given[next] = true
		}
	}
	for _, flag := range []string{"autofree", "ownership", "prealloc"} {
		given[flag] = given[flag] || slices.Contains(f.flags, option(flag))
	}
	if slices.Contains(f.flags, "-race") || given["freestanding"] || given["is_coroutine"] {
		has = "none"
	}
	if i := slices.Index(f.flags, "-gc"); i >= 0 && has != "none" {
		has = f.flags[i+1]
	} else if strings.HasPrefix(f.w.o.c.rel(f.path), "cmd/v/") { // V itself has no collector
		has = "none"
	}
	given[has] = true
	if strings.HasPrefix(has, "boehm") {
		given["gcboehm"], given["gcboehm_full"], given["gcboehm_opt"] = true, true, true
	}
	name := filepath.Base(o.Unit.Path)
	flag, absent := project.Define(name)
	return flag != "" && given[flag] == absent || !v.Fits(name) && in.World.Target.Fits(name)
}

func (f *chooser) probe(what, form, name, wrap string) *probe {
	return &probe{what: what, path: f.path, where: place(f.w.o.c, f.path, f.s.File(f.path).Lines(), f.at), at: f.at, form: form, name: name, wrap: wrap}
}

// nothing uses like name something that does not exist. There is one for each form.
func (f *chooser) nothing(form, name, wrap string) *probe {
	fake := "vjudge_none%d"
	if name != "" && name[0] >= 'A' && name[0] <= 'Z' && form != anyValue {
		fake = "VjudgeNone%d"
	}
	key := fmt.Sprint(f.path, f.at, fake, form)
	p := f.w.none[key]
	if p == nil {
		p = f.probe("", form, fmt.Sprintf(fake, len(f.w.nones)), wrap)
		f.w.none[key] = p
		f.w.nones = append(f.w.nones, p)
	}
	return p
}

// inserted is the name that is written for an item.
func inserted(it ide.Choice) string {
	name, _, _ := strings.Cut(cmp.Or(it.Insert, it.Label), ":")
	name, _, _ = strings.Cut(name, "(")
	return strings.TrimSpace(name)
}

// member uses something of x, "" if it is a name by itself.
func (f *chooser) member(what, x string, it ide.Choice) {
	name := inserted(it)
	switch it.Kind {
	case ide.KindField, ide.KindVariable, ide.KindConstant, ide.KindEnumMember:
		f.use(what, "_ = "+x+"%s", name, inBlock, it)
	case ide.KindMethod, ide.KindFunction:
		if it.Snippet == "" { // it is a value
			f.use(what, "_ = "+x+"%s", name, inBlock, it)
		} else {
			f.use(what, x+"%s()", name, inBlock, it)
		}
	case ide.KindStruct, ide.KindInterface, ide.KindEnum, ide.KindType:
		f.use(what, "_ = sizeof("+x+"%s)", name, inBlock, it)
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
func (f *chooser) places() {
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
		type value struct {
			name, typ string
			maybe     bool
		}
		var values []value
		for _, it := range items {
			if len(it.Edits) > 0 {
				continue
			}
			what := "a name"
			if it.Kind == ide.KindVariable {
				what = aVariable
			}
			f.member(what, "", it)
			switch it.Kind {
			case ide.KindVariable, ide.KindConstant:
				values = append(values, value{inserted(it), it.Detail, f.doubtful(it.Object())})
			case ide.KindModule:
				if name := inserted(it); i == 0 && name != "C" && name != "JS" && f.first("in module "+name) {
					if slices.ContainsFunc(f.s.Check(f.path).Unit.Imports, func(im sema.Import) bool { return im.Name == name && f.conditional(im.Decl) }) {
						f.w.o.r.skip("the names of a module that is imported in an $if", 1)
					} else {
						f.module(name)
					}
				}
			case ide.KindStruct:
				f.literal(inserted(it), it.Object())
			case ide.KindEnum:
				f.enum(inserted(it), it.Object())
			}
		}
		// The members of the values, and then those of their fields.
		for n := 0; n < len(values) && receivers < receiversOf; n++ {
			x := values[n]
			typ := strings.TrimLeft(x.typ, "&")
			if typ == "" || typ[0] == '?' || typ[0] == '!' || !f.first("of "+sortOf(typ)) {
				continue
			}
			receivers++
			f.maybe = x.maybe
			for _, it := range f.all("_ = " + x.name + ".¦") {
				f.member(afterDot, x.name+".", it)
				if it.Kind == ide.KindField && strings.Count(x.name, ".") < 3 {
					values = append(values, value{x.name + "." + inserted(it), it.Detail, x.maybe || f.doubtful(it.Object())})
				}
			}
			f.maybe = false
		}
		if i == 0 {
			for _, it := range f.all("mut vjudge := []¦{}") {
				if it.Kind != ide.KindModule && it.Kind != ide.KindKeyword && len(it.Edits) == 0 {
					f.use("a type", "_ = []%s{}", inserted(it), inBlock, it)
				}
			}
		}
	}
}

// conditional reports whether an import is in an $if.
func (f *chooser) conditional(d *syntax.ImportDecl) bool {
	return slices.ContainsFunc(f.file.Decls, func(x syntax.Stmt) bool {
		_, is := x.(*syntax.ComptimeIfDecl)
		return is && x.Pos() <= d.Pos() && d.End() <= x.End()
	})
}

// sortOf is typ, but that of any list for a list: they have the same members.
func sortOf(typ string) string {
	if strings.HasPrefix(typ, "[]") {
		return "[]"
	}
	if strings.HasPrefix(typ, "map[") {
		return "map"
	}
	return typ
}

func (f *chooser) first(what string) bool {
	if f.w.seen[what] {
		return false
	}
	f.w.seen[what] = true
	return true
}

func (f *chooser) module(name string) {
	for _, it := range f.all("_ = " + name + ".¦") {
		f.member("of a module", name+".", it)
		switch it.Kind {
		case ide.KindStruct:
			f.literal(name+"."+inserted(it), it.Object())
		case ide.KindEnum:
			f.enum(name+"."+inserted(it), it.Object())
		}
	}
}

// literal uses the fields of the struct o.
func (f *chooser) literal(name string, o *sema.Object) {
	if !f.first("literal " + name) {
		return
	}
	defer func(was bool) { f.maybe = was }(f.maybe)
	f.maybe = f.maybe || f.doubtful(o)
	if name == "map" { // map{} is an old way of writing a map
		f.w.o.r.skip("the fields of map", 1)
		return
	}
	for _, it := range f.all("_ = " + name + "{¦}") {
		if it.Kind == ide.KindField {
			f.use("a field in a literal", "_ = "+name+"{%s: unsafe { nil }}", inserted(it), inBlock, it)
		}
	}
}

// enum uses the values of the enum o, with its name and without.
func (f *chooser) enum(name string, o *sema.Object) {
	if !f.first("enum " + name) {
		return
	}
	defer func(was bool) { f.maybe = was }(f.maybe)
	f.maybe = f.maybe || f.doubtful(o)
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
		f.use("a value without its enum", "_ = "+name+"."+value+" == .%s", inserted(it), inBlock, it)
	}
}

// adds uses what comes with an import of its module.
func (f *chooser) adds() {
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
	take := func(x string, list *ide.Completion) {
		if list == nil {
			return
		}
		for _, it := range list.Items {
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
				added[name] = line
				p := f.probe("an import that is added", "import %s", path, strings.Replace(it.Edits[0].New, line, imported, 1))
				p.at, p.none, p.alone = it.Edits[0].Span.Pos(), f.nothing(anyValue, "", inBlock), true
				f.w.probes = append(f.w.probes, p)
			}
			if it.Kind != ide.KindModule {
				f.member("what adds an import", x, it)
			}
		}
	}
	for _, m := range f.s.Modules(filepath.Dir(f.path)) {
		if name := m.Name(); f.w.o.c.hash(f.path+m.Path)%modulesOf == 0 {
			take("", f.ask(name[:min(2, len(name))]+"¦"))
			take(name+".", f.ask("_ = "+name+".¦"))
		}
	}
}

// paths uses the paths and the symbols that an import can have.
func (f *chooser) paths() {
	list := slices.DeleteFunc(slices.Clone(f.file.Imports), f.conditional)
	n := len(list)
	if n == 0 {
		return
	}
	// Those imports need braces for more symbols.
	src := f.w.files[f.path]
	for _, d := range slices.Backward(list[:min(n, 4)]) {
		if len(d.Syms) == 0 {
			src = src[:d.End()] + " {}" + src[d.End():]
		}
	}
	f.w.files[f.path] = src
	f.s = f.s.WithOpen(f.path, src, 2)
	f.file = f.s.Check(f.path).Unit.File
	list = slices.DeleteFunc(slices.Clone(f.file.Imports), f.conditional)
	f.at = list[n-1].End()
	for _, it := range f.all("import ¦") {
		if f.w.o.c.hash(f.path+it.Label)%modulesOf != 0 {
			continue
		}
		path := it.Label
		for under := f.all("import " + path + ".¦"); len(under) > 0; under = f.all("import " + path + ".¦") {
			path += "." + under[f.w.o.c.hash(path)%uint32(len(under))].Label
		}
		f.use("the path of an import", "import %s as _", path, imported, it)
	}
	for _, d := range list[:min(n, 4)] {
		var names []string
		for _, id := range d.Path {
			names = append(names, id.Name)
		}
		path := strings.Join(names, ".")
		items := f.all("import " + path + " { ¦ }")
		was := f.at
		f.at = d.Pos() + strings.IndexByte(src[d.Pos():], '{') + 1
		for _, it := range items {
			if f.w.o.c.hash(f.path+it.Label)%4 == 0 {
				f.use(aSymbol, "%s", inserted(it), "%s, // vjudge %d", it)
			}
		}
		f.at = was
	}
}

// judge lets V check the program, and compares what it says of the lines.
func (w *sheet) judge(p vbuild, root string) {
	left := slices.DeleteFunc(slices.Clone(w.probes), func(x *probe) bool { return !slices.Contains(p.files, x.path) })
	for round := 0; len(left) > 0; round++ {
		answered := w.ask(p, root, left)
		if !answered && len(p.input) > 1 { // one of them has the fault
			for _, path := range p.files {
				w.judge(vbuild{[]string{path}, []string{path}, p.flags}, root)
			}
			return
		}
		// V leaves a block at some faults. Without what it told already, it goes further.
		var again []*probe
		for _, x := range left {
			if len(x.says)+len(x.none.says) > 0 {
				w.o.verdict(x)
			} else {
				again = append(again, x)
			}
		}
		if len(again) == len(left) || round == 9 {
			w.o.r.skip("V says nothing of a name that does not exist there", len(again))
			return
		}
		left = again
	}
}

func (o *offers) verdict(x *probe) {
	if m := x.refusal(); m != "" && x.maybe {
		o.r.skip("V does not know what is declared for a flag: "+x.what, 1)
		return
	} else if m != "" {
		o.r.bad("V does not know "+x.what, x.where, "%s: %s", fmt.Sprintf(x.form, x.name), m)
		return
	}
	says := x.says
	if x.alone || x.none.refusal() != "" {
		o.r.ok("V knows "+x.what, 1)
	} else {
		o.r.skip("V does not get as far as the name: "+x.what, 1)
		says = x.none.says
	}
	o.mu.Lock()
	defer o.mu.Unlock()
	for _, m := range says {
		o.said[quoted.ReplaceAllString(m, "`…`")]++
	}
}

// refusal is what V says against the name in the line, "" if it says nothing.
func (x *probe) refusal() string {
	name := regexp.MustCompile(`(^|\W)` + regexp.QuoteMeta(x.name) + `(\W|$)`)
	for _, m := range x.says {
		if x.alone ||
			unknown.MatchString(quoted.ReplaceAllString(m, "")) && name.MatchString(m) {
			return m
		}
	}
	return ""
}

// ask writes the lines in a copy of V, checks the program there and keeps what V says. It
// tells whether that is something about the lines.
func (w *sheet) ask(p vbuild, root string, probes []*probe) bool {
	c := w.o.c
	lines := map[string]map[int][]*probe{} // by file and place
	add := func(x *probe) {
		if lines[x.path] == nil {
			lines[x.path] = map[int][]*probe{}
		}
		lines[x.path][x.at] = append(lines[x.path][x.at], x)
	}
	needed := map[*probe]bool{}
	for _, x := range probes {
		add(x)
		needed[x.none] = true
	}
	var last []*probe
	for _, x := range w.nones {
		x.says = nil
		if needed[x] && x.form == anyValue { // V does not go further
			last = append(last, x)
		} else if needed[x] {
			add(x)
		}
	}
	for _, x := range last {
		add(x)
	}
	var all []*probe
	at := map[string]*probe{} // by file and line
	copied := func(path string) string { return filepath.Join(root, filepath.FromSlash(c.rel(path))) }
	for path, places := range lines {
		src := w.files[path]
		var b strings.Builder
		from := 0
		for _, i := range slices.Sorted(maps.Keys(places)) {
			b.WriteString(src[from:i])
			for _, x := range places[i] {
				b.WriteString("\n")
				fmt.Fprintf(&b, x.wrap, fmt.Sprintf(x.form, x.name), len(all))
				all = append(all, x)
			}
			b.WriteString("\n")
			from = i
		}
		b.WriteString(src[from:])
		n := 0
		for line := range strings.Lines(b.String()) {
			n++
			if _, id, ok := strings.Cut(strings.TrimSpace(line), " // vjudge "); ok {
				if i, err := strconv.Atoi(id); err == nil {
					at[fmt.Sprint(copied(path), ":", n)] = all[i]
				}
			}
		}
		os.Remove(copied(path)) // it is the same file as that of the other copies
		if err := os.WriteFile(copied(path), []byte(b.String()), 0o644); err != nil {
			w.o.r.bad("unwritable", c.rel(path), "%v", err)
		}
		defer func() {
			os.Remove(copied(path))
			if err := os.Link(path, copied(path)); err != nil {
				w.o.r.bad("unwritable", c.rel(path), "%v", err)
			}
		}()
	}
	flags := slices.DeleteFunc(strings.Fields(p.flags), func(s string) bool { return s == "-W" }) // an import without a use is no error
	args := append([]string{"-check", "-json-errors"}, flags...)
	for _, in := range p.input {
		args = append(args, copied(in))
	}
	start := time.Now()
	cmd := exec.Command(filepath.Join(root, "v"), args...)
	cmd.Dir = root
	text, _ := cmd.CombinedOutput()
	other, answered := "", false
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
		if strings.Contains(e.Message, fmt.Sprintf("already imported on line %d`", e.Line)) {
			continue // V reads the files of builtin twice
		}
		if x := at[fmt.Sprint(e.File, ":", e.Line)]; x != nil {
			x.says = append(x.says, e.Message)
			answered = true
		} else if other == "" {
			other = e.Message
		}
	}
	// V changed the names that several files declare, and the places.
	if len(p.input) > 1 && bytes.Contains(text, []byte("vbatch")) {
		for _, x := range all {
			x.says = nil
		}
		answered = false
	}
	w.o.mu.Lock()
	defer w.o.mu.Unlock()
	w.o.asked += time.Since(start)
	if !answered {
		w.o.stops[quoted.ReplaceAllString(cmp.Or(other, "nothing"), "`…`")]++
	}
	return answered
}

var unknown = regexp.MustCompile(`\b(private|not public|unknown|undefined|not found|does not exist|not declared|no such|has no|does not have|is not a value of|cannot find|cannot selectively import|already imported)\b`)
