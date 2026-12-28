package main

import (
	"cmp"
	"context"
	"fmt"
	"hash/crc32"
	"maps"
	"math/big"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// implement checks which types implement each interface. V has to accept a value of the
// type where the interface is wanted, in a program written for that, and no other type
// with a member called like one of the interface. The same with the variants of each sum type.
func init() { tracks["actions-implement"] = implementations }

// typeOf is a type declaration with the package it is seen from.
type typeOf struct {
	w    *sema.World
	pkg  *sema.Package
	o    *sema.Object
	file string // which has it, or a method of it for another platform
}

func (t typeOf) at() spot { return spot{t.o.Unit.Path, int(t.o.Span.P)} }

func (t typeOf) isInterface() bool { return t.o.Kind == sema.InterfaceObj }

func (t typeOf) isSum() bool { return t.o.Kind == sema.SumObj }

// text returns the declaration of the type.
func (t typeOf) text() string { return t.o.Unit.File.Src[t.o.Node.Pos():t.o.Node.End()] }

// writes reports whether something written for the type is what an interface asks for. V
// gives all types an `str`, and builtin those that are only a name of one of its own.
func (t typeOf) writes(i typeOf) bool {
	return slices.ContainsFunc(i.w.Demands(i.pkg, i.o), func(m sema.Member) bool {
		x := t.w.Gives(t.pkg, t.o, m.Obj)
		return x != nil && (x.Name != "str" || x.Pkg != t.w.Builtin || t.o.Kind != sema.AliasObj)
	})
}

// alone reports whether nothing can import the package of the type.
func (t typeOf) alone() bool { return cache.IsSource(t.pkg.Key) || t.pkg.Name == "main" }

// flags returns what V has to be told for the type to be there: the names that the
// compile-time branches around it ask for.
func (t typeOf) flags() (out []string) {
	for _, d := range t.o.Unit.File.Decls {
		if d, ok := d.(*syntax.ComptimeIfDecl); ok && d.Pos() <= t.o.Span.Pos() && t.o.Span.Pos() < d.End() {
			for _, b := range d.If.Branches {
				if b.Cond == nil || t.o.Span.Pos() < b.Body.Pos() || b.Body.End() <= t.o.Span.Pos() {
					continue
				}
				syntax.Walk(b.Cond, func(n syntax.Node) bool {
					if x, ok := n.(*syntax.Postfix); ok && x.Op == syntax.Question {
						if id, ok := x.X.(*syntax.Ident); ok {
							out = append(out, "-d", id.Name)
						}
					}
					return true
				})
			}
		}
	}
	return out
}

type spot struct {
	path string
	off  int
}

// pair is the question whether a type implements an interface, or is a variant of a sum type.
type pair struct {
	t, i  typeOf
	other bool // for another part to ask
	says  opinion
	why   string
}

type opinion uint8

const (
	rejects opinion = iota
	notAsked
	accepts
)

type implementing struct {
	c     *corpus
	r     *report
	s     *cache.Snapshot
	v     compiler
	types []typeOf
	at    map[spot]typeOf
	has   map[spot][]typeOf   // the types with each member
	ids   map[string]int      // of the packages, by key
	used  map[string]*big.Int // the packages that one uses, by key
	with  []*big.Int          // those that are in some program with each

	mu    sync.Mutex
	paths map[string]map[string]string // what each folder can import
	pairs map[couple]*pair
}

// couple is what V is asked about: whether a type of a file is what another one wants.
type couple struct {
	t, i spot
	file string
}

func implementations(c *corpus, r *report) error {
	v, err := newCompiler(c.root)
	if err != nil {
		return err
	}
	j := &implementing{c: c, r: r, v: v, at: map[spot]typeOf{}, has: map[spot][]typeOf{}, ids: map[string]int{}, used: map[string]*big.Int{}, paths: map[string]map[string]string{}, pairs: map[couple]*pair{}}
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
	type answer struct {
		o     *sema.Object
		found []spot
	}
	var asked []*answer
	seen := map[spot]bool{}
	ask := func(o *sema.Object) {
		if at := (spot{o.Unit.Path, int(o.Span.P)}); !seen[at] {
			seen[at] = true
			asked = append(asked, &answer{o: o})
		}
	}
	for _, t := range j.types {
		ask(t.o)
		for _, m := range t.w.Members(t.pkg, t.o.Unit, typeNamed(t.o)) {
			if m.Obj != nil && m.Obj.Unit != nil && names[m.Name] {
				ask(m.Obj)
				at := spot{m.Obj.Unit.Path, int(m.Obj.Span.P)}
				j.has[at] = append(j.has[at], t)
			}
		}
	}
	start := time.Now()
	defer func() { fmt.Printf("%v in all\n", time.Since(start).Round(time.Second)) }()
	cache.Parallel(len(asked), func(i int) {
		q := asked[i]
		for _, l := range ide.Implementations(context.Background(), j.s, []string{c.root}, q.o.Unit.Path, q.o.Span.Pos()) {
			q.found = append(q.found, spot{l.File.Path, l.Span.Pos()})
		}
	})

	fmt.Printf("%d questions in %v\n", len(asked), time.Since(start).Round(time.Millisecond))

	// What V says about the same, and about all that could be.
	j.candidates()
	linked := j.members()
	for _, q := range asked {
		if !q.o.Kind.IsType() {
			for _, at := range q.found {
				if own := (spot{q.o.Unit.Path, int(q.o.Span.P)}); linked[own][at] == nil {
					j.witness(own, at)
				}
			}
			continue
		}
		own := j.at[spot{q.o.Unit.Path, int(q.o.Span.P)}]
		for _, at := range q.found {
			if other, ok := j.at[at]; ok && (own.isInterface() || own.isSum() && !other.isInterface()) {
				j.pair(other, own)
			} else if ok {
				j.pair(own, other)
			}
		}
	}
	j.judge()

	// The two have to be the same.
	want := j.members()
	for _, p := range j.pairs {
		if p.i.isSum() {
			want.add(p.i.at(), p.t.at(), p)
		} else if !p.t.isInterface() {
			want.add(p.t.at(), p.i.at(), p)
			want.add(p.i.at(), p.t.at(), p)
		}
	}
	for _, q := range asked {
		at := spot{q.o.Unit.Path, int(q.o.Span.P)}
		what := map[sema.Kind]string{sema.InterfaceObj: "interface", sema.SumObj: "sum type", sema.MethodObj: "method", sema.FieldObj: "field"}[q.o.Kind]
		what = cmp.Or(what, "type")
		for other, p := range want[at] {
			given := slices.Contains(q.found, other)
			switch {
			case p.other:
			case p.says == notAsked:
				r.skip("implementation: "+p.why, 1)
			case given == (p.says == accepts):
				r.ok("implementation, from a "+what+map[bool]string{true: ", given", false: ", not given"}[given], 1)
			case given:
				r.bad(what+": V does not accept what is given", j.place(at), "%s: %s: %s", q.o.Name, j.place(other), p.why)
			default:
				note := ""
				if p.i.isInterface() && !p.t.writes(p.i) {
					note = ", which writes nothing of it"
				} else if p.i.isSum() && p.t.o.Kind == sema.AliasObj && !regexp.MustCompile(`[=|]\s*&?(\w+\.)*`+p.t.o.Name+`\b`).MatchString(p.i.text()) {
					note = ", an alias that it does not have as such"
				}
				r.bad(what+": it lacks what V accepts", j.place(at), "%s: %s, `%s` as `%s`%s", q.o.Name, j.place(other), p.t.o.Name, p.i.o.Name, note)
			}
		}
		for _, other := range q.found {
			if want[at][other] == nil && c.part == 0 {
				r.bad(what+": it gives something else", j.place(at), "%s: %s", q.o.Name, j.place(other))
			}
		}
	}
	return nil
}

// links tells which pair relates two places: that with the best answer.
type links map[spot]map[spot]*pair

func (l links) add(a, b spot, p *pair) {
	if l[a] == nil {
		l[a] = map[spot]*pair{}
	}
	if old := l[a][b]; old == nil || p.says > old.says {
		l[a][b] = p
	}
}

// members relates those of the interfaces with those of the types.
func (j *implementing) members() links {
	out := links{}
	for _, p := range j.pairs {
		if p.i.isSum() {
			continue
		}
		for _, m := range p.i.w.MembersOf(p.i.o) {
			if x := p.t.w.Gives(p.t.pkg, p.t.o, m); x != nil && !x.Same(m) {
				a, b := spot{m.Unit.Path, int(m.Span.P)}, spot{x.Unit.Path, int(x.Span.P)}
				out.add(a, b, p)
				out.add(b, a, p)
			}
		}
	}
	return out
}

// witness adds a type that has one of two members, and an interface that has the other. The
// method str of int is one of some type of numbers.
func (j *implementing) witness(a, b spot) {
	for _, x := range [][2]spot{{a, b}, {b, a}} {
		for _, i := range j.has[x[1]] {
			if i.isInterface() && len(j.has[x[0]]) > 0 {
				j.pair(j.has[x[0]][0], i)
				return
			}
		}
	}
}

func (j *implementing) place(p spot) string {
	return place(j.c, p.path, j.s.File(p.path).Lines(), p.off)
}

// members lists those that an interface asks for.
func (t typeOf) members() []sema.Member {
	return slices.DeleteFunc(t.w.Members(t.pkg, t.o.Unit, typeNamed(t.o)), func(m sema.Member) bool {
		return m.Obj == nil || m.Obj.Owner == nil // a method of its own
	})
}

// collect finds the types, and which packages are in the same programs.
func (j *implementing) collect() {
	found := make([][]typeOf, len(j.c.all))
	others := make([][]typeOf, len(j.c.all)) // those of C, which several files declare again
	pkgs := make([]typeOf, len(j.c.all))
	cache.Parallel(len(j.c.all), func(i int) {
		w, p, u := j.s.PackageOf(j.c.all[i])
		if p == nil {
			return
		}
		pkgs[i] = typeOf{w: w, pkg: p}
		p.Types(func(o *sema.Object) {
			if o.Unit == u && o.Lang == "" {
				found[i] = append(found[i], typeOf{w, p, o, u.Path})
			}
		})
		p.CNames(func(o *sema.Object) {
			if o.Unit == u && o.Kind.IsType() {
				others[i] = append(others[i], typeOf{w, p, o, u.Path})
			}
		})
		if j.s.Config.Target.For(filepath.Base(u.Path)) == j.s.Config.Target && !strings.HasSuffix(u.Path, ".js.v") {
			return
		}
		for _, d := range u.File.Decls {
			if f, ok := d.(*syntax.FnDecl); ok && f.Receiver != nil {
				for _, o := range p.Receivers(u, sema.Plain(f.Name.Name)) {
					if t := (typeOf{w, p, o, u.Path}); o.Unit != u && !slices.Contains(found[i], t) {
						found[i] = append(found[i], t)
					}
				}
			}
		}
	})
	j.types = slices.Concat(found...)
	for _, t := range slices.Concat(slices.Concat(others...), j.types) {
		if t.file == t.o.Unit.Path {
			j.at[t.at()] = t
		}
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
	if k := (couple{t.at(), i.at(), t.file}); t.o != i.o && j.pairs[k] == nil {
		j.pairs[k] = &pair{t: t, i: i}
	}
}

// candidates adds the types that have a member called like one of an interface, and those
// called like something in the declaration of a sum type, if some program has both.
func (j *implementing) candidates() {
	having, called := map[string][]typeOf{}, map[string][]typeOf{}
	for _, t := range j.types {
		declared := t.file == t.o.Unit.Path
		if declared {
			called[t.o.Name] = append(called[t.o.Name], t)
		}
		for _, m := range t.w.Members(t.pkg, t.o.Unit, typeNamed(t.o)) {
			if declared || m.Obj != nil && m.Obj.Unit != nil && m.Obj.Unit.Path == t.file {
				having[m.Name] = append(having[m.Name], t)
			}
		}
	}
	for _, i := range j.types {
		var all []typeOf
		if i.isInterface() {
			for _, m := range i.members() {
				all = append(all, having[m.Name]...)
			}
		} else if i.isSum() {
			for _, word := range regexp.MustCompile(`\w+`).FindAllString(i.text(), -1) {
				if lists[word] == "" {
					all = append(all, called[word]...)
				}
			}
		}
		for _, t := range all {
			if j.with[j.id(i.pkg)].Bit(j.id(t.pkg)) == 1 {
				j.pair(t, i)
			}
		}
	}
}

// inquiry is a program that V is asked about.
type inquiry struct {
	file   string // where the questions go
	what   string // what to check
	target project.Target
	flags  []string
	w      *sema.World
	pkg    *sema.Package // that they are part of
	src    string        // what the file has already
	pairs  []*pair
	asked  int
	took   time.Duration
	says   string // instead of checking it
}

// hides reports whether a type of the folder is not the one that has its name in the program:
// each test there can have its own.
func (q *inquiry) hides(t typeOf) bool {
	return cache.IsSource(q.pkg.Key) && another(q.pkg, t)
}

// another reports whether a type of the same folder has its name in the package.
func another(p *sema.Package, t typeOf) bool {
	if t.pkg.Dir != p.Dir || t.o.Lang != "" {
		return false
	}
	o := p.Lookup(t.o.Name)
	return o != nil && !o.Same(t.o)
}

// home returns the program where V can see both sides of a pair, or why there is none.
func (j *implementing) home(p *pair) (*inquiry, string) {
	for _, t := range []typeOf{p.t, p.i} {
		if t.pkg.Name == "builtin" && t.pkg != t.w.Builtin {
			return nil, "it is of the builtin of another backend"
		}
		if strings.HasSuffix(t.file, ".js.v") || strings.HasSuffix(t.file, ".wasm.v") {
			return nil, "V only checks code for C"
		}
	}
	own := j.s.Config.Target
	target := own.For(filepath.Base(p.t.file))
	if target == own {
		target = own.For(filepath.Base(p.i.file))
	} else if other := own.For(filepath.Base(p.i.file)); other != own && other != target {
		return nil, "they are of different platforms"
	}
	flags := append(p.t.flags(), p.i.flags()...)
	for _, t := range []typeOf{p.t, p.i} {
		if !t.alone() {
			continue
		}
		pr := &inquiry{file: filepath.Join(t.pkg.Dir, "vj_questions.v"), what: t.pkg.Dir, target: target, flags: flags, w: t.w, pkg: t.pkg}
		if cache.IsSource(t.pkg.Key) {
			pr.file, pr.what = t.pkg.Key, t.pkg.Key
			pr.src = j.s.File(t.pkg.Key).Text()
		}
		return pr, ""
	}
	for _, dir := range []string{j.c.root, p.t.pkg.Dir, p.i.pkg.Dir} {
		if paths := j.importable(dir); (p.t.pkg == p.t.w.Builtin || paths[p.t.pkg.Dir] != "") && (p.i.pkg == p.i.w.Builtin || paths[p.i.pkg.Dir] != "") {
			name := strings.Join(strings.FieldsFunc(j.c.rel(p.t.pkg.Dir), func(r rune) bool { return r == '/' || r == '.' }), "_")
			file := filepath.Join(dir, "vj_"+name+"_"+target.OS+target.Arch+target.Define+"_test.v")
			return &inquiry{file: file, what: file, target: target, flags: flags, w: p.t.w, pkg: &sema.Package{Key: file, Dir: dir, Name: "main"}}, ""
		}
	}
	return nil, "no program can import both"
}

// importable returns what to write to import each folder from another.
func (j *implementing) importable(dir string) map[string]string {
	j.mu.Lock()
	defer j.mu.Unlock()
	if j.paths[dir] == nil {
		m := map[string]string{}
		for _, x := range j.s.Modules(dir) {
			if old := m[x.Dir]; old == "" || len(x.Path) < len(old) {
				m[x.Dir] = x.Path
			}
		}
		j.paths[dir] = m
	}
	return j.paths[dir]
}

// judge asks V about the pairs of this part. All those of an interface are in the same one.
func (j *implementing) judge() {
	start := time.Now()
	keys := slices.SortedFunc(maps.Keys(j.pairs), func(a, b couple) int {
		return cmp.Or(strings.Compare(a.t.path, b.t.path), a.t.off-b.t.off, strings.Compare(a.i.path, b.i.path), a.i.off-b.i.off, strings.Compare(a.file, b.file))
	})
	homes := map[*pair]*inquiry{}
	costs := map[spot]map[string]bool{} // the programs of each interface
	for _, k := range keys {
		p := j.pairs[k]
		p.says = notAsked
		if costs[k.i] == nil {
			costs[k.i] = map[string]bool{}
		}
		if homes[p], p.why = j.home(p); homes[p] != nil {
			costs[k.i][homes[p].file] = true
		}
	}
	part, load := map[spot]uint32{}, make([]int, j.c.parts)
	for _, i := range slices.SortedFunc(maps.Keys(costs), func(a, b spot) int {
		return cmp.Or(len(costs[b])-len(costs[a]), strings.Compare(a.path, b.path), a.off-b.off)
	}) {
		least := slices.Index(load, slices.Min(load))
		part[i] = uint32(least)
		load[least] += len(costs[i])
	}
	programs := map[string]*inquiry{}
	n := 0
	for _, k := range keys {
		p := j.pairs[k]
		if p.other = part[k.i] != j.c.part; p.other {
			continue
		}
		n++
		if h := homes[p]; h != nil {
			key := h.file + " " + fmt.Sprint(h.target, h.flags)
			if programs[key] == nil {
				programs[key] = h
			}
			programs[key].pairs = append(programs[key].pairs, p)
		}
	}
	files := map[string][]*inquiry{} // those of different platforms are written in the same file
	for _, h := range programs {
		files[h.file] = append(files[h.file], h)
	}
	list := slices.SortedFunc(maps.Values(files), func(a, b []*inquiry) int {
		return cmp.Or(len(b[0].pairs)-len(a[0].pairs), strings.Compare(a[0].file, b[0].file))
	})
	fmt.Printf("ready to ask V in %v\n", time.Since(start).Round(time.Second))
	// V builds its compiler for ownership again if there is a new file in one of its modules.
	first := func(h *inquiry) bool { return h.target.Define == "ownership" }
	for _, now := range []bool{true, false} {
		cache.Parallel(len(list), func(i int) {
			for _, h := range list[i] {
				if first(h) == now {
					j.ask(h)
				}
			}
		})
	}
	fmt.Printf("%d pairs in %d programs. The slowest:\n", n, len(programs))
	for _, h := range slices.SortedFunc(maps.Values(programs), func(a, b *inquiry) int { return cmp.Compare(b.took, a.took) })[:min(len(programs), 5)] {
		fmt.Printf("  %v: %d questions, %s for %v %v: %s\n", h.took.Round(time.Millisecond), h.asked, j.c.rel(h.file), h.target, h.flags, h.says)
	}
}

// arguments lists what the type parameters of a type may stand for: the types that some
// members have, or nothing in particular.
func arguments(members []sema.Type) []sema.Type {
	out := []sema.Type{sema.Int}
	var add func(t sema.Type)
	add = func(t sema.Type) {
		switch t := t.(type) {
		case *sema.Fn:
			for _, x := range t.Params {
				add(x.Type)
			}
			add(t.Ret)
			return
		case *sema.Option:
			add(t.Elem)
		case *sema.Result:
			add(t.Elem)
			return
		case *sema.Pointer:
			add(t.Elem)
		case *sema.Array:
			add(t.Elem)
		case *sema.Map:
			add(t.Key)
			add(t.Val)
		case *sema.Tuple:
			for _, x := range t.Elems {
				add(x)
			}
			return
		case *sema.Named:
			for _, x := range t.Args {
				add(x)
			}
		case nil, *sema.TypeParam:
			return
		}
		if !slices.ContainsFunc(out, func(x sema.Type) bool { return sema.Format(x, "") == sema.Format(t, "") }) {
			out = append(out, t)
		}
	}
	for _, t := range members {
		add(t)
	}
	return out
}

// applied writes the arguments of a type.
func applied(args []string) string {
	if len(args) == 0 {
		return ""
	}
	return "[" + strings.Join(args, ", ") + "]"
}

// lists has how to write the types behind lists and maps, whose names only V itself can use.
var lists = map[string]string{"array": "[]int", "map": "map[string]int"}

// ask writes a program with a function for each pair, which tries to use the type as the
// interface, and another that does so with a mutable value. A sum type gets a value and a
// pointer.
func (j *implementing) ask(pr *inquiry) {
	aliases := map[string]string{}
	var imports, body strings.Builder
	paths := maps.Clone(j.importable(pr.pkg.Dir))
	for p := pr.pkg; p != nil; p = p.Base { // it may have modules of its own
		for _, u := range p.Units {
			for _, im := range u.Imports {
				paths[pr.w.Resolve(u, im.Path)] = im.Path
			}
		}
	}
	name := func(t typeOf) (string, bool) {
		if text := lists[t.o.Name]; t.pkg == t.w.Builtin && text != "" {
			return text, true
		}
		if t.o.Lang != "" {
			return t.o.Lang + "." + t.o.Name, true
		}
		if t.pkg == t.w.Builtin || t.pkg.Dir == pr.pkg.Dir && t.pkg.Name == pr.pkg.Name {
			return t.o.Name, true
		}
		if aliases[t.pkg.Dir] == "" {
			path := paths[t.pkg.Dir]
			if path == "" {
				return "", false
			}
			aliases[t.pkg.Dir] = fmt.Sprintf("vj_m%d", len(aliases))
			fmt.Fprintf(&imports, "import %s as %s; ", path, aliases[t.pkg.Dir])
		}
		return aliases[t.pkg.Dir] + "." + t.o.Name, true
	}
	// write returns the code of a type, with int for its parameters, "" if there is none.
	var write func(p *pair, t sema.Type) string
	write = func(p *pair, t sema.Type) string {
		around := func(before string, t sema.Type) string {
			if text := write(p, t); text != "" {
				return before + text
			}
			return ""
		}
		switch t := t.(type) {
		case *sema.Basic:
			if t != sema.Void {
				return t.Name
			}
		case *sema.Pointer:
			return around("&", t.Elem)
		case *sema.Option:
			return around("?", t.Elem)
		case *sema.Array:
			return around("[]", t.Elem)
		case *sema.Map:
			if key := write(p, t.Key); key != "" {
				return around("map["+key+"]", t.Val)
			}
		case *sema.TypeParam:
			return "int"
		case *sema.Named:
			var args []string
			for _, x := range t.Args {
				args = append(args, write(p, x))
			}
			for _, side := range []typeOf{p.t, p.i} {
				if o := side.w.DeclOf(side.pkg, t); o != nil && o.Unit != nil && !slices.Contains(args, "") {
					if text, ok := name(typeOf{side.w, o.Pkg, o, o.Unit.Path}); ok {
						return text + applied(args)
					}
				}
			}
		}
		return ""
	}
	var asked []*pair // more than once if there are type parameters
	var lines [][2]string
	question := func(p *pair, t, i string) {
		n := len(asked)
		asked = append(asked, p)
		if p.i.isSum() {
			lines = append(lines, [2]string{fmt.Sprintf("fn vj_a%d(x &%s) { _ = %s(*x) }", n, t, i), fmt.Sprintf("fn vj_b%d(x &%s) %s { return x }", n, t, i)})
			return
		}
		lines = append(lines, [2]string{fmt.Sprintf("fn vj_a%d(x &%s) { _ = %s(x) }", n, t, i), fmt.Sprintf("fn vj_b%d(mut x %s) { vj_c%d(mut x) } fn vj_c%d(mut x %s) {}", n, t, n, n, i)})
	}
	for _, p := range pr.pairs {
		t, ok1 := name(p.t)
		if b, ok := p.t.w.Under(p.t.pkg, typeNamed(p.t.o)).(*sema.Basic); ok && !ok1 {
			t, ok1 = b.Name, true // the program has that, if not the type of another
		}
		i, ok2 := name(p.i)
		if !ok1 || !ok2 {
			p.why = "the program cannot import it"
			j.r.miss(p.why, j.place(p.t.at()), "%s as %s, in %s", p.t.o.Name, p.i.o.Name, j.c.rel(pr.file))
			continue
		}
		if t == i || pr.hides(p.t) || pr.hides(p.i) || p.i.isSum() && another(p.i.pkg, p.t) {
			p.why = "another type has the same name in the program"
			continue
		}
		own, all := len(p.t.o.TypeParams()), len(p.t.o.TypeParams())+len(p.i.o.TypeParams())
		if own == all && own > 0 && p.i.isSum() { // as its declaration says
			text := p.i.text()
			uses := regexp.MustCompile(`\b`+p.t.o.Name+`\[`).FindAllStringIndex(text, -1)
			if len(uses) == 0 {
				p.why = "the sum type does not say what the type parameters of the other one are"
				j.r.miss(p.why, j.place(p.i.at()), "%s, %s", p.i.o.Name, p.t.o.Name)
			}
			for _, m := range uses {
				question(p, t+text[m[1]-1:closing(text, m[1]-1)+1], i)
			}
			continue
		}
		if all == 0 {
			question(p, t, i)
			continue
		}
		// What stands for a parameter of one side is something of the other, or the same
		// for all of them.
		var ours, theirs []sema.Type
		for _, m := range p.i.w.Demands(p.i.pkg, p.i.o) {
			if x := p.t.w.Gives(p.t.pkg, p.t.o, m.Obj); x != nil {
				ours, theirs = append(ours, p.t.w.TypeOf(x)), append(theirs, m.Type, p.i.w.TypeOf(m.Obj))
			}
		}
		texts := func(all []sema.Type) (out []string) {
			for _, a := range arguments(all) {
				if text := write(p, a); text != "" && !slices.Contains(out, text) {
					out = append(out, text)
				}
			}
			return out
		}
		picks := map[string]bool{}
		pick := make([]string, all)
		use := func() {
			if key := applied(pick); !picks[key] {
				picks[key] = true
				question(p, t+applied(pick[:own]), i+applied(pick[own:]))
			}
		}
		for _, text := range texts(slices.Concat(ours, theirs)) {
			for n := range pick {
				pick[n] = text
			}
			use()
		}
		of := [2][]string{texts(theirs), texts(ours)}
		var choose func(n int)
		choose = func(n int) {
			if n == all {
				use()
				return
			}
			for _, text := range of[map[bool]int{false: 0, true: 1}[n >= own]] {
				pick[n] = text
				choose(n + 1)
			}
		}
		choose(0)
	}
	src := pr.src
	head := "module " + pr.pkg.Name + "\n"
	if f := j.s.File(pr.pkg.Key); pr.src != "" && f != nil && f.Unit().File.Module != nil {
		end := f.Unit().File.Module.End()
		head, src = src[:end]+"\n", src[end:]
	}
	src = head + imports.String() + src + "\n\nstruct VjNone {}\n\ninterface VjSome {\n\tvj_some()\n}\n\n"
	first := strings.Count(src, "\n") + 1
	// A test can be checked while there are questions in the folder that it is part of.
	id := fmt.Sprintf("%08x", crc32.ChecksumIEEE([]byte(pr.file)))
	own := strings.NewReplacer("vj_", "vj"+id+"_", "VjNone", "Vj"+id+"None", "VjSome", "Vj"+id+"Some")
	file := j.v.in(j.c, pr.file)
	if pr.src == "" {
		defer os.Remove(file)
	} else {
		defer os.WriteFile(file, []byte(pr.src), 0o644)
	}
	bad := make([][2]string, len(asked))
	// V may stop at the errors of some declarations, before it gets to what functions do.
	// Then it is asked again without them.
	control, why := false, ""
	for again := true; again && !control; {
		body.Reset()
		body.WriteString("fn vj_control(x &VjNone) { _ = VjSome(x) }\n")
		for n, l := range lines {
			for k, text := range l {
				if bad[n][k] == "" {
					body.WriteString(text)
				}
				body.WriteString("\n")
			}
		}
		if err := os.WriteFile(file, []byte(own.Replace(src+body.String())), 0o644); err != nil {
			panic(err)
		}
		says := j.v.check(pr.target, j.v.in(j.c, pr.what), pr.flags...)
		pr.asked, pr.took = len(asked), pr.took+says.took
		again = false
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
			b := &bad[(n-1)/2][(n-1)%2]
			again = again || *b == ""
			if *b == "" || strings.Contains(x.Message, "implement") {
				*b = x.Message
			}
		}
		why, _, _ = strings.Cut(cmp.Or(other, strings.TrimSpace(says.loose), "nothing said"), "\n")
	}
	if !control {
		pr.says = why
		why = "V does not check the program: " + generalize(why)
		for _, p := range asked {
			p.why = why
		}
		j.r.miss(why, j.c.rel(pr.file), "%d pairs, for %v %v", len(pr.pairs), pr.target, pr.flags)
		return
	}
	for n, p := range asked {
		a, b := bad[n][0], bad[n][1]
		switch no := func(s string) bool {
			return strings.Contains(s, "implement") || p.i.isSum() && strings.Contains(s, "cannot")
		}; {
		case p.says == accepts:
		case a == "" || b == "":
			p.says = accepts
			j.r.ok("implementation, V: "+map[bool]string{true: "accepted", false: "accepted in one way"}[a == b], 1)
			if a != b {
				j.r.miss(fmt.Sprintf("one way: value %q, mut %q", generalize(a), generalize(b)), j.place(p.t.at()), "%s as %s", p.t.o.Name, p.i.o.Name)
			}
		case no(a) || no(b):
			p.says, p.why = rejects, strings.TrimPrefix(p.why+"; "+cmp.Or(a, b), "; ")
		case p.says == notAsked:
			p.why = "V says something else: " + generalize(a)
			j.r.miss(p.why, j.place(p.t.at()), "%s as %s: %s", p.t.o.Name, p.i.o.Name, a)
		}
	}
}
