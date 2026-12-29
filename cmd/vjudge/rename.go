package main

import (
	"context"
	"fmt"
	"hash/fnv"
	"path/filepath"
	"regexp"
	"runtime"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
	"unicode"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// rename gives a name of its own to everything that the files declare and use, and asks
// for the references of all of it. Both have to say the same from every place. V then
// checks the programs with all the new names at once, in rename_v.go.
func init() {
	tracks["rename"] = func(c *corpus, r *report) error {
		c.level()
		r.live = true
		debug.SetGCPercent(300) // most of what there is stays
		debug.SetMemoryLimit(10 << 30)
		ide.Many = len(c.all) // everything is asked about many times
		j := &renames{c: c, r: r, s: cache.New(project.Detect(c.root)), roots: []string{c.root},
			all: map[point]*symbol{}, files: c.all, numbers: map[string]point{}, own: map[string]bool{}, foreign: map[string]bool{}, with: map[string]*symbol{}, began: time.Now()}
		for i, f := range c.all {
			j.numbers[f] = point(i)
		}
		for _, f := range c.files {
			j.own[f] = true
			j.foreign[f] = notV.MatchString(j.s.File(f).Text())
		}
		j.s.Index(j.roots, func() bool { return true })
		c.each(j.file)
		j.lap("asking the server")
		if err := j.buildVs(); err != nil {
			return err
		}
		if err := j.reason(); err != nil {
			return err
		}
		j.lap("the refusals")
		debug.SetGCPercent(25) // V needs the room from here on, a compiler for each processor
		debug.FreeOSMemory()
		if err := j.needed(); err != nil {
			return err
		}
		j.lap("the names that the compiler has")
		return j.compile()
	}
}

// point is where a name begins: the number of a file and the place in it. There are millions.
type point int64

func (p point) at() int { return int(int32(p)) }

// points are in order.
type points []point

func (l points) has(p point) bool {
	_, ok := slices.BinarySearch(l, p)
	return ok
}

// symbol is a declaration and what the server says about it.
type symbol struct {
	once   sync.Once
	at     point
	obj    *sema.Object
	own    bool   // it is declared in a file of this part
	name   string // the new one
	refs   points
	defs   points // those of refs that declare it, which other platforms do elsewhere
	edits  points
	doubts points // where the server tells to look
	why    error  // it cannot be renamed
	whole  bool   // a rename was asked for, and not only the references
	asked  atomic.Int32
	ready  atomic.Int32 // how many times it was asked whether it can be renamed
}

// member reports whether other declarations may have to change with it.
func (x *symbol) member() bool { return x.obj.Kind == sema.MethodObj || x.obj.Kind == sema.FieldObj }

type renames struct {
	c       *corpus
	r       *report
	s       *cache.Snapshot
	roots   []string
	own     map[string]bool // the files of this part
	foreign map[string]bool // those with code that is not V, where the server only tells to look
	mu      sync.Mutex
	all     map[point]*symbol
	files   []string // by number: those of the corpus and then the templates
	numbers map[string]point
	with    map[string]*symbol // one for each name that others have to go with

	began time.Time
}

// lap tells how long a part of the work took, and how much memory there is in use after it.
func (j *renames) lap(what string) {
	var m runtime.MemStats
	runtime.ReadMemStats(&m)
	fmt.Printf("  %8.1f s for %s, %d MB\n", time.Since(j.began).Seconds(), what, (m.Sys-m.HeapReleased)>>20)
	j.began = time.Now()
}

func (j *renames) point(path string, off int) point {
	j.mu.Lock()
	defer j.mu.Unlock()
	n, ok := j.numbers[path]
	if !ok {
		n = point(len(j.files))
		j.numbers[path] = n
		j.files = append(slices.Clip(j.files), path)
	}
	return n<<32 | point(off)
}

func (j *renames) points(list []ide.Location) (out points) {
	for _, l := range list {
		out = append(out, j.point(l.File.Path, l.Span.Pos()))
	}
	slices.Sort(out)
	return slices.Compact(out)
}

func (j *renames) path(p point) string {
	j.mu.Lock()
	defer j.mu.Unlock()
	return j.files[p>>32]
}

func (j *renames) place(p point) string {
	path := j.path(p)
	return place(j.c, path, j.s.File(path).Lines(), p.at())
}

// use returns what is named at a place, nil in code that is not for this platform.
func (j *renames) use(p point) *sema.Use { return j.s.Check(j.path(p)).UseAt(p.at()) }

// written returns the name at a place as it is written.
func (j *renames) written(p point) string {
	text := j.s.File(j.path(p)).Text()[p.at():]
	end := strings.IndexFunc(text[1:], func(c rune) bool { return c != '_' && !unicode.IsLetter(c) && !unicode.IsDigit(c) })
	if end < 0 {
		return text
	}
	return text[:end+1]
}

// declared returns what an object stands for, nil if the files do not declare it.
func (j *renames) declared(o *sema.Object) *symbol {
	if o == nil || o.Magic || o.Unit == nil || !project.Within(o.Unit.Path, j.c.root) {
		return nil
	}
	at := j.point(o.Unit.Path, o.Span.Pos())
	j.mu.Lock()
	x := j.all[at]
	if x == nil {
		x = &symbol{at: at, obj: o, own: j.own[o.Unit.Path]}
		j.all[at] = x
	}
	j.mu.Unlock()
	x.once.Do(func() { j.ask(x) })
	return x
}

// ask renames a declaration and looks for its references.
func (j *renames) ask(x *symbol) {
	ctx, path, off := context.Background(), x.obj.Unit.Path, x.at.at()
	x.name = j.newName(x.obj, path, off)
	var all, defs, edits []ide.Location
	for _, l := range ide.References(ctx, j.s, j.roots, path, off) {
		all = append(all, l.Location)
		if l.Def {
			defs = append(defs, l.Location)
		}
	}
	x.refs, x.defs = j.points(all), j.points(defs)
	fn, _ := x.obj.Node.(*syntax.FnDecl)
	// .x and T.x() in generic code can be it, and so can the field that embeds a type.
	generic := x.obj.Kind == sema.EnumValueObj || x.obj.Kind.IsType() || fn != nil && fn.Static != nil
	x.whole = x.own || x.member() || generic || j.platform(filepath.Base(path)) != "" || slices.ContainsFunc(x.refs, func(p point) bool { return j.foreign[j.path(p)] })
	if !x.whole {
		// Only its references change, which the part that declares it makes sure of.
		if _, _, x.why = ide.Renameable(context.Background(), j.s, j.roots, path, off); x.why == nil {
			x.edits = x.refs
		}
		return
	}
	done, err := ide.Rename(ctx, j.s, j.roots, path, off, x.name)
	if x.why = err; err != nil {
		return
	}
	for f, list := range done.Edits {
		for _, e := range list {
			edits = append(edits, ide.Location{File: f, Span: e.Span})
		}
	}
	x.edits, x.doubts = j.points(edits), j.points(done.Doubts)
}

var notV = regexp.MustCompile(`\$(tmpl|html|v?w?eb\.html)\(|\bsql\b|\basm\b`)

// newName makes a name that nothing else has, of the kind that V asks for.
func (j *renames) newName(o *sema.Object, path string, off int) string {
	h := fnv.New64a()
	fmt.Fprint(h, j.c.rel(path), off)
	id := strconv.FormatUint(h.Sum64()>>12, 36)
	switch {
	case o.Kind == sema.TypeParamObj:
		return j.letter(path, off)
	case o.Kind.IsType() || o.Kind == sema.VariantObj:
		return "Zq" + id
	case o.Kind == sema.FnObj && project.IsTest(filepath.Base(path)) && strings.HasPrefix(o.Name, "test_"):
		return "test_zq" + id
	}
	return "zq" + id
}

// letter returns a capital letter that the file does not use, not the same one for the
// type parameters that are near each other, nor for those of a type and of its methods.
func (j *renames) letter(path string, off int) string {
	src := j.s.File(path).Text()
	var free []string
	for c := 'A'; c <= 'Z'; c++ {
		if c != 'C' && !cache.Mentions(src, string(c)) { // V does not always take that one
			free = append(free, string(c))
		}
	}
	if len(free) < 2 {
		return "Z"
	}
	in := j.s.Check(path)
	ofType, from := true, 0
	for _, d := range in.Unit.File.Decls {
		if d.Pos() <= off && off < d.End() {
			from = d.Pos()
			syntax.Walk(d, func(n syntax.Node) bool {
				if fn, ok := n.(*syntax.FnDecl); ok && slices.ContainsFunc(fn.TypeParams, func(id *syntax.Ident) bool {
					return id.Pos() == off && (fn.Receiver == nil || !cache.Mentions(fn.Receiver.Text(src), id.Name))
				}) {
					ofType, from = false, 0
				}
				return ofType
			})
		}
	}
	if types := min(4, len(free)/2); ofType {
		free = free[:types]
	} else {
		free = free[types:]
	}
	n := 0
	for u := range in.All() {
		if at := u.Span.Pos(); u.Def && u.Obj != nil && u.Obj.Kind == sema.TypeParamObj && from <= at && at < off {
			n++
		}
	}
	return free[n%len(free)]
}

// file compares what the server says at each name of a file with what it says at the
// declaration.
func (j *renames) file(path string) {
	in := j.s.Check(path)
	if in == nil {
		j.r.skip("files that are in no module", 1)
		return
	}
	if dotted(j.c.rel(path)) {
		j.r.skip("files in hidden folders, where the server does not look for references", 1, j.c.rel(path))
		return
	}
	asked := map[*symbol]bool{}
	for u := range in.All() {
		at := j.point(path, u.Span.Pos())
		if u.Obj == nil {
			j.several(in, at)
			continue
		}
		x := j.declared(u.Obj)
		if x == nil {
			j.r.nothing("uses of what the code does not declare: names of the language and of modules", 1)
			continue
		}
		if j.use(x.at) == nil {
			j.r.skip("uses of what is declared in code for another platform", 1, j.place(at)+" "+x.obj.Name)
			continue
		}
		if x.refs.has(at) {
			j.r.tell("uses that are references of their declaration", 1)
		} else {
			j.r.bad("use that is not a reference", j.place(at), "`%s`, declared in %s", x.obj.Name, j.place(x.at))
		}
		// A name may stand for two things, such as the field and the type that it embeds.
		// What is asked there is about the first one.
		if first := in.UseAt(u.Span.Pos()); !u.Obj.Same(first.Obj) {
			j.r.tell("second meanings of a name, which nobody can ask about there", 1)
			continue
		}
		if u.Def && at == x.at {
			j.declaration(x)
		}
		// The answer depends on what is named, and its place only adds the file to those to
		// look at. For something that thousands of files name, some of them are enough.
		if !asked[x] && x.asked.Add(1) <= 8 {
			j.sameFrom(x, at)
		}
		asked[x] = true
	}
	ready := map[*symbol]bool{}
	for _, d := range in.Unit.File.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			if id, ok := n.(*syntax.Ident); ok && id.Name != "" {
				j.renameable(in, path, id.Pos(), ready)
			}
			return true
		})
	}
}

// dotted reports whether a file is in a folder such as .github.
func dotted(rel string) bool { return strings.HasPrefix(rel, ".") || strings.Contains(rel, "/.") }

// several checks a name that a branch for several types uses: it is a member of each of them.
func (j *renames) several(in *sema.Info, at point) {
	var all points
	shared := in.SharedAt(at.at())
	if len(shared) == 0 {
		j.r.skip("names whose meaning the server does not tell, which the judge of the symbols looks into", 1)
	}
	for _, o := range shared {
		x := j.declared(o)
		if x == nil || j.use(x.at) == nil {
			return
		}
		if !x.refs.has(at) {
			j.r.bad("use that is not a reference", j.place(at), "`%s`, declared in %s, in a branch for several types", x.obj.Name, j.place(x.at))
		}
		all = append(all, x.refs...)
	}
	if len(all) == 0 {
		return
	}
	slices.Sort(all)
	var list []ide.Location
	for _, l := range ide.References(context.Background(), j.s, j.roots, j.path(at), at.at()) {
		list = append(list, l.Location)
	}
	if got, want := j.points(list), slices.Compact(all); !slices.Equal(got, want) {
		j.r.bad("references of what a branch for several types uses", j.place(at), "%d, and %d from the declarations", len(got), len(want))
		return
	}
	j.r.tell("names that a branch for several types uses, with the references of all they mean", 1)
}

// sameFrom asks for the references from a use.
func (j *renames) sameFrom(x *symbol, at point) {
	var list []ide.Location
	for _, l := range ide.References(context.Background(), j.s, j.roots, j.path(at), at.at()) {
		list = append(list, l.Location)
	}
	if got := j.points(list); !slices.Equal(got, x.refs) {
		j.r.bad("references that depend on where they are asked", j.place(at), "`%s`: %d, and %d from %s", x.obj.Name, len(got), len(x.refs), j.place(x.at))
		return
	}
	j.r.tell("files that give the references of a declaration", 1)
}

// declaration checks what a rename changes against the references.
func (j *renames) declaration(x *symbol) {
	kind := kindNames[x.obj.Kind]
	if x.why != nil {
		// Nothing has the new name, so what is there cannot be a reason.
		if !j.refused(x.obj, x.at, x.why) {
			j.r.bad("a new name is refused for a "+kind, j.place(x.at), "`%s`: %v", x.obj.Name, x.why)
		}
		return
	}
	for _, p := range x.refs {
		if !x.edits.has(p) && sema.Plain(j.written(p)) == x.obj.Name {
			j.r.bad("reference that a rename forgets", j.place(p), "`%s`, declared in %s", x.obj.Name, j.place(x.at))
		}
	}
	for _, p := range x.edits {
		if x.refs.has(p) {
			continue
		}
		if u := j.use(p); u == nil || j.declared(u.Obj) == nil && len(j.s.Check(j.path(p)).SharedAt(p.at())) == 0 {
			j.r.bad("edit of something else", j.place(p), "`%s`, declared in %s", x.obj.Name, j.place(x.at))
		}
	}
	for _, p := range j.also(x) {
		// One that another part declares may not have asked for a rename.
		if other := j.declared(j.use(p).Obj); other.why != nil || other.whole && !slices.Equal(other.edits, x.edits) {
			j.r.bad("rename that depends on where it is asked", j.place(x.at), "`%s` with %s: %d and %d edits, %v", x.obj.Name, j.place(other.at), len(x.edits), len(other.edits), other.why)
			return
		}
	}
	j.r.tell("renamed "+kind+", in all its references", 1)
}

// also returns the other declarations that change with one, but for those that are not for
// this platform.
func (j *renames) also(x *symbol) (out points) {
	for _, p := range x.edits {
		if p == x.at || x.refs.has(p) && !x.defs.has(p) {
			continue
		}
		if u := j.use(p); u != nil && u.Def && j.declared(u.Obj) != nil {
			out = append(out, p)
		}
	}
	return out
}

// renameable checks that what is said before a rename is what the rename does. The answer
// depends on what is named and on the file, so it is asked once in each for a declaration,
// and for a member, which takes longer, in some files.
func (j *renames) renameable(in *sema.Info, path string, off int, ready map[*symbol]bool) {
	u, at := in.UseAt(off), j.point(path, off)
	if name := j.written(at); u == nil && name == "_" {
		j.r.nothing("_, which names nothing", 1)
	} else if u == nil && (basic.MatchString(name) || strings.HasPrefix(name, "@") && strings.ToUpper(name) == name) {
		j.r.nothing("names of the language, which nobody declares", 1)
	} else if u == nil && inHeader(in.Unit.File, off) {
		j.r.nothing("names of folders in `module` and `import`", 1)
	} else if u == nil {
		j.r.skip("names in code that the server does not analyze, as that for another platform", 1, j.place(at)+" "+name)
	}
	if u != nil && u.Obj != nil {
		if x := j.declared(u.Obj); x != nil {
			if ready[x] || x.member() && x.ready.Add(1) > 4 {
				j.r.tell("prepareRename of a declaration that was asked about before", 1)
				return
			}
			ready[x] = true
		}
	}
	sp, name, err := ide.Renameable(context.Background(), j.s, j.roots, path, off)
	if u == nil || u.Obj == nil {
		all := in.SharedAt(off) // it can be renamed if all that it means can
		can := len(all) > 0 && !slices.ContainsFunc(all, func(o *sema.Object) bool { x := j.declared(o); return x == nil || x.why != nil })
		if can != (err == nil) {
			j.r.bad("prepareRename of a name that is not known, or of several members", j.place(at), "%s %v", name, err)
		} else if can {
			j.r.tell("prepareRename that agrees with rename", 1)
		} else {
			j.r.tell("prepareRename of a name that is not known", 1)
		}
		return
	}
	x := j.declared(u.Obj)
	switch {
	case x == nil && err == nil:
		j.r.bad("name without a declaration that can be renamed", j.place(at), "%s", name)
	case x != nil && (err == nil) != (x.why == nil):
		j.r.bad("prepareRename that does not agree with rename", j.place(at), "`%s`: %v and %v", x.obj.Name, err, x.why)
	case err == nil && (name != x.obj.Name || sp != u.Span):
		j.r.bad("prepareRename of another name", j.place(at), "`%s` for `%s`", name, x.obj.Name)
	case x == nil && !j.refused(u.Obj, at, err):
		j.r.bad("name without a declaration that is not renamed", j.place(at), "`%s`: %v", u.Obj.Name, err)
	default:
		j.r.tell("prepareRename that agrees with rename", 1)
	}
}

// inHeader reports whether a place is in the line of a module or of an import.
func inHeader(f *syntax.File, off int) bool {
	return f.Module != nil && f.Module.Contains(off) || slices.ContainsFunc(f.Imports, func(d *syntax.ImportDecl) bool { return d.Contains(off) })
}

var kindNames = map[sema.Kind]string{
	sema.FnObj: "function", sema.MethodObj: "method", sema.StructObj: "struct", sema.InterfaceObj: "interface",
	sema.EnumObj: "enum", sema.SumObj: "sum type", sema.AliasObj: "alias", sema.ConstObj: "constant",
	sema.GlobalObj: "global", sema.VarObj: "variable", sema.ParamObj: "parameter", sema.FieldObj: "field",
	sema.EnumValueObj: "enum value", sema.VariantObj: "variant", sema.ModuleObj: "import",
	sema.TypeParamObj: "type parameter", sema.LabelObj: "label",
}
