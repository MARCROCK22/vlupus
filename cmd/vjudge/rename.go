package main

import (
	"cmp"
	"context"
	"fmt"
	"hash/fnv"
	"path/filepath"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"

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
		debug.SetGCPercent(300) // most of what there is stays
		j := &renames{c: c, r: r, s: cache.New(project.Detect(c.root)), roots: []string{c.root}, all: map[spot]*symbol{}}
		j.s.Index(j.roots, func() bool { return true })
		c.each(j.file)
		return j.compile()
	}
}

// spot is where a name begins.
type spot struct {
	path string
	at   int32
}

func (a spot) compare(b spot) int { return cmp.Or(strings.Compare(a.path, b.path), int(a.at-b.at)) }

// symbol is a declaration and what the server says about it.
type symbol struct {
	once   sync.Once
	at     spot
	obj    *sema.Object
	name   string         // the new one
	refs   map[spot]bool  // true for the declarations
	edits  map[spot]int32 // to where each goes
	doubts map[spot]int32
	why    error // it cannot be renamed
	asked  atomic.Int32
}

type renames struct {
	c     *corpus
	r     *report
	s     *cache.Snapshot
	roots []string
	mu    sync.Mutex
	all   map[spot]*symbol
}

func (j *renames) place(p spot) string {
	return place(j.c, p.path, j.s.File(p.path).Lines(), int(p.at))
}

// use returns what is named at a place.
func (j *renames) use(p spot) *sema.Use { return j.s.Check(p.path).UseAt(int(p.at)) }

// declared returns what an object stands for, nil if the files do not declare it.
func (j *renames) declared(o *sema.Object) *symbol {
	if o == nil || o.Magic || o.Unit == nil || !project.Within(o.Unit.Path, j.c.root) {
		return nil
	}
	at := spot{o.Unit.Path, o.Span.P}
	j.mu.Lock()
	x := j.all[at]
	if x == nil {
		x = &symbol{at: at, obj: o}
		j.all[at] = x
	}
	j.mu.Unlock()
	x.once.Do(func() { j.ask(x) })
	return x
}

// ask renames a declaration and looks for its references.
func (j *renames) ask(x *symbol) {
	ctx := context.Background()
	x.name = j.newName(x.obj, x.at)
	x.refs, x.edits, x.doubts = map[spot]bool{}, map[spot]int32{}, map[spot]int32{}
	for _, l := range ide.References(ctx, j.s, j.roots, x.at.path, int(x.at.at)) {
		x.refs[spot{l.File.Path, l.Span.P}] = l.Def
	}
	done, err := ide.Rename(ctx, j.s, j.roots, x.at.path, int(x.at.at), x.name)
	if x.why = err; err != nil {
		return
	}
	for f, list := range done.Edits {
		for _, e := range list {
			x.edits[spot{f.Path, e.Span.P}] = e.Span.E
		}
	}
	for _, l := range done.Doubts {
		x.doubts[spot{l.File.Path, l.Span.P}] = l.Span.E
	}
}

// newName makes a name that nothing else has, of the kind that V asks for.
func (j *renames) newName(o *sema.Object, at spot) string {
	h := fnv.New64a()
	fmt.Fprint(h, j.c.rel(at.path), at.at)
	id := strconv.FormatUint(h.Sum64()>>12, 36)
	switch {
	case o.Kind == sema.TypeParamObj:
		return j.letter(at)
	case o.Kind.IsType() || o.Kind == sema.VariantObj:
		return "Zq" + id
	case o.Kind == sema.FnObj && project.IsTest(filepath.Base(at.path)) && strings.HasPrefix(o.Name, "test_"):
		return "test_zq" + id
	}
	return "zq" + id
}

// letter returns a capital letter that the file does not use, not the same one for the
// type parameters that are near each other.
func (j *renames) letter(at spot) string {
	src := j.s.File(at.path).Text()
	var free []string
	for c := 'A'; c <= 'Z'; c++ {
		if !cache.Mentions(src, string(c)) {
			free = append(free, string(c))
		}
	}
	if len(free) == 0 {
		return "Z"
	}
	n := 0
	for u := range j.s.Check(at.path).All() {
		if u.Def && u.Obj != nil && u.Obj.Kind == sema.TypeParamObj && u.Span.P < at.at {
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
	asked := map[*symbol]bool{}
	for u := range in.All() {
		at := spot{path, u.Span.P}
		x := j.declared(u.Obj)
		if x == nil {
			continue
		}
		// A name may stand for two things, such as the field and the type that it embeds.
		// The questions are about the first one.
		if first := in.UseAt(int(at.at)); !u.Obj.Same(first.Obj) {
			j.r.skip("second meanings of a name", 1)
			continue
		}
		if u.Def && at == x.at {
			j.declaration(x)
		}
		if _, ok := x.refs[at]; ok {
			j.r.ok("uses that are references of their declaration", 1)
		} else {
			j.r.bad("use that is not a reference", j.place(at), "`%s`, declared in %s", x.obj.Name, j.place(x.at))
		}
		// The answer depends on what is named, and its place only adds the file to those to
		// look at. For something that thousands of files name, some of them are enough.
		if !asked[x] && x.asked.Add(1) <= 8 {
			j.sameFrom(x, at)
		}
		asked[x] = true
	}
	for _, d := range in.Unit.File.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			if id, ok := n.(*syntax.Ident); ok && id.Name != "" {
				j.renameable(in, spot{path, id.Span.P})
			}
			return true
		})
	}
}

// sameFrom asks for the references from a use.
func (j *renames) sameFrom(x *symbol, at spot) {
	list := ide.References(context.Background(), j.s, j.roots, at.path, int(at.at))
	for _, l := range list {
		if _, ok := x.refs[spot{l.File.Path, l.Span.P}]; !ok {
			j.r.bad("reference that only a use has", j.place(at), "`%s`, the one in %s", x.obj.Name, j.place(spot{l.File.Path, l.Span.P}))
			return
		}
	}
	if len(list) != len(x.refs) {
		j.r.bad("references that a use does not have", j.place(at), "`%s`: %d of %d", x.obj.Name, len(list), len(x.refs))
		return
	}
	j.r.ok("files that give the references of a declaration", 1)
}

// declaration checks what a rename changes against the references.
func (j *renames) declaration(x *symbol) {
	if x.why != nil {
		// Nothing has the new name, so what is there cannot be a reason.
		if i := slices.IndexFunc(reasons, func(why string) bool { return strings.Contains(x.why.Error(), why) }); i >= 0 {
			j.r.ok("refused "+kinds[x.obj.Kind]+": "+reasons[i], 1)
		} else {
			j.r.bad("a new name is refused for a "+kinds[x.obj.Kind], j.place(x.at), "`%s`: %v", x.obj.Name, x.why)
		}
		return
	}
	for p := range x.refs {
		if text := j.use(p); x.edits[p] == 0 && text != nil && sema.Plain(text.Span.Text(j.s.File(p.path).Text())) == x.obj.Name {
			j.r.bad("reference that a rename forgets", j.place(p), "`%s`, declared in %s", x.obj.Name, j.place(x.at))
		}
	}
	for _, p := range j.also(x) {
		other := j.declared(j.use(p).Obj)
		if other == nil {
			j.r.bad("edit of something else", j.place(p), "`%s`, declared in %s", x.obj.Name, j.place(x.at))
		} else if other.why != nil || len(other.edits) != len(x.edits) || other.edits[x.at] == 0 {
			j.r.bad("rename that depends on where it is asked", j.place(x.at), "`%s` with %s: %d and %d edits, %v", x.obj.Name, j.place(other.at), len(x.edits), len(other.edits), other.why)
			return
		}
	}
	j.r.ok("renamed "+kinds[x.obj.Kind], 1)
}

// also returns the other declarations that change with one, in order.
func (j *renames) also(x *symbol) (out []spot) {
	for p := range x.edits {
		def, known := x.refs[p]
		if !known {
			u := j.use(p)
			def = u != nil && u.Def
		}
		if def && p != x.at {
			out = append(out, p)
		}
	}
	slices.SortFunc(out, spot.compare)
	return out
}

// renameable checks that what is said before a rename is what the rename does.
func (j *renames) renameable(in *sema.Info, at spot) {
	sp, name, err := ide.Renameable(j.s, j.roots, at.path, int(at.at))
	u := in.UseAt(int(at.at))
	if u == nil || u.Obj == nil {
		if err == nil {
			j.r.bad("unknown name that can be renamed", j.place(at), "%s", name)
		} else {
			j.r.ok("prepareRename of a name that is not known", 1)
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
	default:
		j.r.ok("prepareRename that agrees with rename", 1)
	}
}

// reasons are those that can be true of any new name.
var reasons = []string{
	"has a meaning of its own", "is a name of C", "is a name of JS", "is provided by the language",
	"modules are named after their directory", "declared outside of this project",
}

var kinds = map[sema.Kind]string{
	sema.FnObj: "function", sema.MethodObj: "method", sema.StructObj: "struct", sema.InterfaceObj: "interface",
	sema.EnumObj: "enum", sema.SumObj: "sum type", sema.AliasObj: "alias", sema.ConstObj: "constant",
	sema.GlobalObj: "global", sema.VarObj: "variable", sema.ParamObj: "parameter", sema.FieldObj: "field",
	sema.EnumValueObj: "enum value", sema.VariantObj: "variant", sema.ModuleObj: "import", sema.TypeParamObj: "type parameter",
}
