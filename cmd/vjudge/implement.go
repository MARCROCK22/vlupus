package main

import (
	"cmp"
	"context"
	"fmt"
	"maps"
	"math/big"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

// implement checks which types implement each interface. V has to accept a value of the
// type where the interface is wanted, in a program written for that, and no other type
// with a member called like one of the interface.
func init() { tracks["actions-implement"] = implementations }

// typeOf is a type declaration with the package it is seen from.
type typeOf struct {
	w   *sema.World
	pkg *sema.Package
	o   *sema.Object
}

func (t typeOf) at() spot { return spot{t.o.Unit.Path, int(t.o.Span.P)} }

func (t typeOf) isInterface() bool { return t.o.Kind == sema.InterfaceObj }

// alone reports whether nothing can import the package of the type.
func (t typeOf) alone() bool { return cache.IsSource(t.pkg.Key) || t.pkg.Name == "main" }

type spot struct {
	path string
	off  int
}

// pair is the question whether a type implements an interface.
type pair struct {
	t, i typeOf
	says opinion
	why  string
}

type opinion uint8

const (
	notAsked opinion = iota
	accepts
	rejects
)

type implementing struct {
	c     *corpus
	r     *report
	s     *cache.Snapshot
	v     compiler
	types []typeOf
	at    map[spot]typeOf
	ids   map[string]int      // of the packages, by key
	used  map[string]*big.Int // the packages that one uses, by key
	with  []*big.Int          // those that are in some program with each

	mu    sync.Mutex
	paths map[string]map[string]string // what each folder can import
	pairs map[[2]spot]*pair
}

func implementations(c *corpus, r *report) error {
	v, err := newCompiler(c.root)
	if err != nil {
		return err
	}
	j := &implementing{c: c, r: r, v: v, at: map[spot]typeOf{}, ids: map[string]int{}, used: map[string]*big.Int{}, paths: map[string]map[string]string{}, pairs: map[[2]spot]*pair{}}
	j.s = cache.New(project.Detect(c.root, c.root))
	j.s.Index([]string{c.root}, func() bool { return true })
	j.collect()

	// What the server says.
	names := map[string]bool{} // of the members of all interfaces
	for _, t := range j.types {
		if t.isInterface() {
			for _, m := range t.members() {
				names[m.Name] = true
			}
		}
	}
	type question struct {
		o     *sema.Object
		found []spot
	}
	var asked []*question
	seen := map[spot]bool{}
	ask := func(o *sema.Object) {
		if at := (spot{o.Unit.Path, int(o.Span.P)}); !seen[at] {
			seen[at] = true
			asked = append(asked, &question{o: o})
		}
	}
	for _, t := range j.types {
		ask(t.o)
		for _, m := range t.w.Members(t.pkg, t.o.Unit, named(t.o)) {
			if m.Obj != nil && m.Obj.Unit != nil && names[m.Name] {
				ask(m.Obj)
			}
		}
	}
	cache.Parallel(len(asked), func(i int) {
		q := asked[i]
		for _, l := range ide.Implementations(context.Background(), j.s, []string{c.root}, q.o.Unit.Path, q.o.Span.Pos()) {
			q.found = append(q.found, spot{l.File.Path, l.Span.Pos()})
		}
	})

	// What V says about the same, and about all that could be.
	for _, q := range asked {
		if !q.o.Kind.IsType() {
			continue
		}
		own := j.at[spot{q.o.Unit.Path, int(q.o.Span.P)}]
		for _, at := range q.found {
			if other, ok := j.at[at]; ok && own.isInterface() {
				j.pair(other, own)
			} else if ok {
				j.pair(own, other)
			}
		}
	}
	j.candidates()
	j.judge()

	// The two have to be the same.
	want := map[spot]map[spot]*pair{}
	link := func(a, b spot, p *pair) {
		if want[a] == nil {
			want[a] = map[spot]*pair{}
		}
		if old := want[a][b]; old == nil || p.says == accepts {
			want[a][b] = p
		}
	}
	for _, p := range j.pairs {
		if !p.t.isInterface() {
			link(p.t.at(), p.i.at(), p)
			link(p.i.at(), p.t.at(), p)
		}
		for _, m := range p.i.w.MembersOf(p.i.o) {
			if x := p.t.w.MemberOf(p.t.pkg, p.t.o, m.Name); x != nil && x.Unit != nil {
				a, b := spot{m.Unit.Path, int(m.Span.P)}, spot{x.Unit.Path, int(x.Span.P)}
				link(a, b, p)
				link(b, a, p)
			}
		}
	}
	for _, q := range asked {
		at := spot{q.o.Unit.Path, int(q.o.Span.P)}
		what := map[sema.Kind]string{sema.InterfaceObj: "interface", sema.MethodObj: "method", sema.FieldObj: "field"}[q.o.Kind]
		what = cmp.Or(what, "type")
		for other, p := range want[at] {
			given := slices.Contains(q.found, other)
			switch {
			case p.says == notAsked:
				r.skip("implementation: "+p.why, 1)
			case given == (p.says == accepts):
				r.ok("implementation, from a "+what+map[bool]string{true: ", given", false: ", not given"}[given], 1)
			case given:
				r.bad(what+": V does not accept what is given", j.place(at), "%s: %s: %s", q.o.Name, j.place(other), p.why)
			default:
				r.bad(what+": it lacks what V accepts", j.place(at), "%s: %s, `%s` as `%s`", q.o.Name, j.place(other), p.t.o.Name, p.i.o.Name)
			}
		}
		for _, other := range q.found {
			if want[at][other] == nil {
				r.bad(what+": it gives something else", j.place(at), "%s: %s", q.o.Name, j.place(other))
			}
		}
	}
	return nil
}

func (j *implementing) place(p spot) string {
	return place(j.c, p.path, j.s.File(p.path).Lines(), p.off)
}

// members lists those that an interface asks for.
func (t typeOf) members() []sema.Member {
	return slices.DeleteFunc(t.w.Members(t.pkg, t.o.Unit, named(t.o)), func(m sema.Member) bool {
		return m.Obj == nil || m.Obj.Owner == nil // a method of its own
	})
}

// collect finds the types, and which packages are in the same programs.
func (j *implementing) collect() {
	found := make([][]typeOf, len(j.c.all))
	pkgs := make([]typeOf, len(j.c.all))
	cache.Parallel(len(j.c.all), func(i int) {
		w, p, u := j.s.PackageOf(j.c.all[i])
		if p == nil {
			return
		}
		pkgs[i] = typeOf{w: w, pkg: p}
		p.Types(func(o *sema.Object) {
			if o.Unit == u && o.Lang == "" {
				found[i] = append(found[i], typeOf{w, p, o})
			}
		})
	})
	j.types = slices.Concat(found...)
	for _, t := range j.types {
		j.at[t.at()] = t
	}
	for _, p := range pkgs {
		if p.pkg == nil {
			continue
		}
		all := j.uses(p.w, p.pkg)
		for id := range all.BitLen() {
			if all.Bit(id) == 1 {
				j.with[id].Or(j.with[id], all)
			}
		}
	}
}

func (j *implementing) id(p *sema.Package) int {
	id, ok := j.ids[p.Key]
	if !ok {
		id = len(j.with)
		j.ids[p.Key] = id
		j.with = append(j.with, new(big.Int))
	}
	return id
}

// uses returns the packages that one uses, itself included.
func (j *implementing) uses(w *sema.World, p *sema.Package) *big.Int {
	if all := j.used[p.Key]; all != nil {
		return all
	}
	all := new(big.Int)
	todo, seen := []*sema.Package{p, w.Builtin}, map[*sema.Package]bool{}
	for len(todo) > 0 {
		p := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if p == nil || seen[p] {
			continue
		}
		seen[p] = true
		all.SetBit(all, j.id(p), 1)
		if p.Base != nil {
			todo = append(todo, p.Base)
		}
		for _, u := range p.Units {
			for _, im := range u.Imports {
				todo = append(todo, w.Package(w.Resolve(u, im.Path)))
			}
			if filepath.Ext(u.Path) == ".vsh" {
				todo = append(todo, w.Package(filepath.Join(j.c.root, "vlib", "os")))
			}
		}
	}
	j.used[p.Key] = all
	return all
}

func (j *implementing) pair(t, i typeOf) {
	if k := [2]spot{t.at(), i.at()}; t.o != i.o && j.pairs[k] == nil {
		j.pairs[k] = &pair{t: t, i: i}
	}
}

// candidates adds the types that have a member called like one of an interface, if some
// program has both.
func (j *implementing) candidates() {
	having := map[string][]typeOf{}
	for _, t := range j.types {
		for _, m := range t.w.Members(t.pkg, t.o.Unit, named(t.o)) {
			having[m.Name] = append(having[m.Name], t)
		}
	}
	for _, i := range j.types {
		if !i.isInterface() {
			continue
		}
		for _, m := range i.members() {
			for _, t := range having[m.Name] {
				if j.with[j.id(i.pkg)].Bit(j.id(t.pkg)) == 1 {
					j.pair(t, i)
				}
			}
		}
	}
}

// program is one that V is asked about.
type program struct {
	file  string // where the questions go, in the copy
	what  string // what to check
	w     *sema.World
	pkg   *sema.Package // that they are part of
	src   string        // what the file has already
	pairs []*pair
}

// home returns the program where V can see both sides of a pair, nil if there is none.
func (j *implementing) home(p *pair) *program {
	for _, t := range []typeOf{p.t, p.i} {
		if !t.alone() {
			continue
		}
		file := filepath.Join(t.pkg.Dir, "vj_questions.v")
		pr := &program{file: file, what: t.pkg.Dir, w: t.w, pkg: t.pkg}
		if cache.IsSource(t.pkg.Key) {
			pr.file, pr.what = t.pkg.Key, t.pkg.Key
			pr.src = j.s.File(t.pkg.Key).Text()
		}
		return pr
	}
	for _, dir := range []string{j.c.root, p.t.pkg.Dir, p.i.pkg.Dir} {
		if paths := j.importable(dir); (p.t.pkg == p.t.w.Builtin || paths[p.t.pkg.Dir] != "") && (p.i.pkg == p.i.w.Builtin || paths[p.i.pkg.Dir] != "") {
			file := filepath.Join(dir, "vj_"+strings.Join(strings.FieldsFunc(j.c.rel(p.t.pkg.Dir), func(r rune) bool { return r == '/' || r == '.' }), "_")+"_test.v")
			return &program{file: file, what: file, w: p.t.w, pkg: &sema.Package{Key: file, Dir: dir, Name: "main"}}
		}
	}
	return nil
}

func (j *implementing) importable(dir string) map[string]string {
	j.mu.Lock()
	defer j.mu.Unlock()
	if j.paths[dir] == nil {
		m := map[string]string{}
		for _, x := range j.s.Modules(dir) {
			if m[x.Dir] == "" {
				m[x.Dir] = x.Path
			}
		}
		j.paths[dir] = m
	}
	return j.paths[dir]
}

// judge asks V about all the pairs.
func (j *implementing) judge() {
	programs := map[string]*program{}
	keys := slices.SortedFunc(maps.Keys(j.pairs), func(a, b [2]spot) int {
		return cmp.Or(strings.Compare(a[0].path, b[0].path), a[0].off-b[0].off, strings.Compare(a[1].path, b[1].path), a[1].off-b[1].off)
	})
	for _, k := range keys {
		p := j.pairs[k]
		h := j.home(p)
		if h == nil {
			p.why = "no program can import both"
			continue
		}
		if programs[h.file] == nil {
			programs[h.file] = h
		}
		programs[h.file].pairs = append(programs[h.file].pairs, p)
	}
	list := slices.Collect(maps.Values(programs))
	slices.SortFunc(list, func(a, b *program) int { return len(b.pairs) - len(a.pairs) })
	fmt.Printf("%d pairs in %d programs\n", len(j.pairs), len(list))
	cache.Parallel(len(list), func(i int) { j.ask(list[i]) })
}

// ask writes a program with a function for each pair, which tries to use the type as the
// interface, and another that does so with a mutable value.
func (j *implementing) ask(pr *program) {
	aliases := map[string]string{}
	var imports, body strings.Builder
	paths := j.importable(pr.pkg.Dir)
	name := func(t typeOf) (string, bool) {
		text := t.o.Name
		if n := len(t.o.TypeParams()); n > 0 {
			text += "[" + strings.TrimSuffix(strings.Repeat("int, ", n), ", ") + "]"
		}
		if t.pkg == t.w.Builtin || t.pkg.Dir == pr.pkg.Dir && t.pkg.Name == pr.pkg.Name {
			return text, true
		}
		if aliases[t.pkg.Dir] == "" {
			path := paths[t.pkg.Dir]
			if path == "" {
				return "", false
			}
			aliases[t.pkg.Dir] = fmt.Sprintf("vj_m%d", len(aliases))
			fmt.Fprintf(&imports, "import %s as %s; ", path, aliases[t.pkg.Dir])
		}
		return aliases[t.pkg.Dir] + "." + text, true
	}
	body.WriteString("\nstruct VjNone {}\n\ninterface VjSome {\n\tvj_some()\n}\n\nfn vj_control(x &VjNone) { _ = VjSome(x) }\n")
	var asked []*pair
	for _, p := range pr.pairs {
		t, ok1 := name(p.t)
		i, ok2 := name(p.i)
		if !ok1 || !ok2 {
			p.why = "the program cannot import it"
			continue
		}
		n := len(asked)
		asked = append(asked, p)
		fmt.Fprintf(&body, "fn vj_a%d(x &%s) { _ = %s(x) }\nfn vj_b%d(mut x %s) { vj_c%d(mut x) } fn vj_c%d(mut x %s) {}\n", n, t, i, n, t, n, n, i)
	}
	src := pr.src
	head := "module " + pr.pkg.Name + "\n"
	if f := j.s.File(pr.pkg.Key); pr.src != "" && f != nil && f.Unit().File.Module != nil {
		end := f.Unit().File.Module.End()
		head, src = src[:end]+"\n", src[end:]
	}
	src = head + imports.String() + src + "\n"
	first := strings.Count(src+body.String()[:strings.Index(body.String(), "fn vj_control")], "\n") + 1
	src += body.String()
	file := j.v.in(j.c, pr.file)
	if pr.src == "" {
		defer os.Remove(file)
	} else {
		defer os.WriteFile(file, []byte(pr.src), 0o644)
	}
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		panic(err)
	}
	says := j.v.check(j.s.Config.Target.For(filepath.Base(pr.file)), j.v.in(j.c, pr.what))
	control := false
	bad := make([][2]string, len(asked))
	other := ""
	for _, x := range says.list {
		if x.Severity != "error" {
			continue
		}
		n := x.Line - first
		if filepath.Base(x.File) != filepath.Base(file) || n < 0 || n > 2*len(asked) {
			other = cmp.Or(other, x.Message)
			continue
		}
		if n == 0 {
			control = true
			continue
		}
		if b := &bad[(n-1)/2][(n-1)%2]; *b == "" || strings.Contains(x.Message, "implement") {
			*b = x.Message
		}
	}
	for n, p := range asked {
		a, b := bad[n][0], bad[n][1]
		switch no := func(s string) bool { return strings.Contains(s, "implement") }; {
		case !control:
			p.why = "V does not check the program: " + generalize(cmp.Or(other, says.loose, "nothing said"))
		case a == "" || b == "":
			p.says = accepts
			j.r.ok("implementation, V: "+map[bool]string{true: "accepted", false: "accepted in one way"}[a == b], 1)
			if a != b {
				j.r.miss(fmt.Sprintf("one way: value %q, mut %q", generalize(a), generalize(b)), j.place(p.t.at()), "%s as %s", p.t.o.Name, p.i.o.Name)
			}
		case no(a) || no(b):
			p.says, p.why = rejects, cmp.Or(a, b)
		default:
			p.why = "V says something else: " + generalize(a)
		}
	}
}
