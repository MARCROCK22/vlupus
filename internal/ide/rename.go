package ide

import (
	"context"
	"errors"
	"fmt"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"
	"unicode"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Renaming is the outcome of a rename.
type Renaming struct {
	Edits map[*cache.File][]Edit
	// Doubts are places with the old name whose meaning is not known. They are
	// left alone.
	Doubts []Location
	// Notes tell what the new name makes V do.
	Notes []string
}

// Renameable returns the name at off if it can be changed, or why it cannot. What would
// change with it is only looked at until ctx ends, for it can be all over the project. Without
// that the name is taken for one that can change: Rename is what refuses it then.
func Renameable(ctx context.Context, s *cache.Snapshot, roots []string, path string, off int) (syntax.Span, string, error) {
	s = s.Exact()
	at, objs, err := renameable(ctx, s, roots, path, off)
	if err == nil {
		err = (&renamer{ctx: ctx, s: s, roots: roots, path: path}).allowed(objs)
	}
	if err != nil {
		return syntax.Span{}, "", err
	}
	return at, objs[0].Name, nil
}

// allowed tells why the name of some objects has to stay because of what else would change
// with it, nil if nothing does or if there is no time to know.
func (r *renamer) allowed(objs []*sema.Object) error {
	for {
		if r.ctx.Err() != nil {
			return nil
		}
		all := family(r.ctx, r.s, r.roots, objs)
		if r.ctx.Err() != nil {
			return nil
		}
		if err := together(r.ctx, r.s, r.roots, r.path, all); err != nil || !isMember(all[0]) && all[0].Kind != sema.TypeParamObj {
			return err
		}
		var files []string
		for _, o := range all {
			files = append(files, candidates(r.ctx, r.s, r.roots, r.path, o, o.Name)...)
		}
		slices.Sort(files)
		files = slices.Compact(files)
		s := r.s
		if len(files) > Many {
			s = s.Aside()
		}
		refs, _ := uses(r.ctx, s, files, all, false)
		if objs = r.joined(all, files, refs); len(objs) == len(all) {
			return nil
		}
	}
}

func renameable(ctx context.Context, s *cache.Snapshot, roots []string, path string, off int) (syntax.Span, []*sema.Object, error) {
	v := open(s, path)
	if v == nil {
		return syntax.Span{}, nil, errors.New("this file is not part of a module")
	}
	objs := v.named(off)
	if len(objs) == 0 {
		return syntax.Span{}, nil, errors.New("there is no known name here")
	}
	for _, o := range objs {
		if err := stays(ctx, s, roots, path, o); err != nil {
			return syntax.Span{}, nil, err
		}
	}
	return v.in.UseAt(off).Span, objs, nil
}

// alias returns the import that gives a module another name, which is o, nil if none does.
func alias(o *sema.Object) *syntax.ImportDecl {
	if d, ok := o.Node.(*syntax.ImportDecl); ok && d.Alias != nil && d.Alias.Name != "_" {
		return d
	}
	return nil
}

func inside(roots []string, path string) bool {
	return slices.ContainsFunc(roots, func(r string) bool { return project.Within(path, r) })
}

// isMember reports whether o is only reached through a value or a type.
func isMember(o *sema.Object) bool {
	return o.Kind == sema.MethodObj || o.Kind == sema.FieldObj || o.Kind == sema.EnumValueObj
}

var identifier = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)

func checkName(o *sema.Object, name string) error {
	if !identifier.MatchString(name) {
		return fmt.Errorf("`%s` is not a valid name", name)
	}
	if slices.Contains(syntax.Keywords(), name) {
		return fmt.Errorf("`%s` is a word of the language", name)
	}
	upper := strings.ContainsFunc(name, unicode.IsUpper)
	if o.Kind == sema.TypeParamObj {
		if len(name) != 1 || !upper {
			return errors.New("the name of a type parameter is a capital letter")
		}
		if name == "C" {
			return errors.New("V does not always take `C` for a type parameter, since it is where the code in C is")
		}
		return nil
	}
	if o.Kind.IsType() || o.Kind == sema.VariantObj {
		if !unicode.IsUpper(rune(name[0])) {
			return errors.New("the name of a type starts with a capital letter")
		}
		if len(name) == 1 && (o.Kind == sema.EnumObj || o.Kind == sema.InterfaceObj || o.Kind == sema.SumObj) {
			return errors.New("V keeps single capital letters for generic types")
		}
	} else if name[0] == '_' && (name == "_" || o.Kind == sema.VarObj || o.Kind == sema.FnObj || isMember(o) && o.Kind != sema.EnumValueObj) {
		return errors.New("V does not let this name start with `_`")
	} else if upper && !strings.ContainsFunc(o.Name, unicode.IsUpper) {
		return errors.New("V asks for snake_case here")
	}
	if !isMember(o) && !o.Kind.IsType() && slices.Contains(sema.BasicNames(), name) {
		return fmt.Errorf("`%s` is a type of the language", name)
	}
	const test = "test_"
	if o.Kind == sema.FnObj && project.IsTest(filepath.Base(o.Unit.Path)) && strings.HasPrefix(o.Name, test) && !strings.HasPrefix(name, test) {
		return errors.New("V only runs the tests whose names start with `test_`")
	}
	return nil
}

// Rename changes the name at off in all the files under roots. A method that lets a
// type implement an interface changes there too, and in the other types that do.
// It fails if the program would not mean the same afterwards.
func Rename(ctx context.Context, s *cache.Snapshot, roots []string, path string, off int, name string) (*Renaming, error) {
	s = s.Exact()
	_, objs, err := renameable(ctx, s, roots, path, off)
	if err != nil {
		return nil, err
	}
	o := objs[0]
	if err := checkName(o, name); err != nil {
		return nil, err
	}
	if name == o.Name {
		return &Renaming{}, nil
	}
	r := renamer{ctx, s, roots, path, name}
	out, err := r.rename(objs)
	if err != nil {
		return nil, err
	}
	test := o.Kind == sema.FnObj && project.IsTest(filepath.Base(o.Unit.Path)) && strings.HasPrefix(name, "test_") && !strings.HasPrefix(o.Name, "test_")
	if test || special(s.World(s.Config.Target), o, name) {
		out.Notes = append(out.Notes, fmt.Sprintf("V gives `%s` a meaning of its own and may call it by itself.", name))
	}
	if sig := s.World(s.Config.Target).Signature(o); o.Kind == sema.MethodObj && sig != nil && sema.GivesPage(sig.Ret) && !routed(o) {
		out.Notes = append(out.Notes, fmt.Sprintf("veb takes the address of this page from its name: `%s` is now `%s`.", address(o.Name), address(name)))
	}
	return out, nil
}

// address returns where veb puts the page of a method that does not say it.
func address(method string) string {
	if method == "index" {
		return "/"
	}
	return "/" + method
}

// routed reports whether an attribute of the method o says the address of its page: @['/users'].
func routed(o *sema.Object) bool {
	return slices.ContainsFunc(o.Attrs(), func(a *syntax.Attr) bool {
		text := a.Text(o.Unit.File.Src)
		return strings.Contains(text, "'/") || strings.Contains(text, `"/`)
	})
}

type renamer struct {
	ctx   context.Context
	s     *cache.Snapshot
	roots []string
	path  string
	name  string // the new one
}

// rename gives the objects and their family, which share their name, the new one.
func (r *renamer) rename(objs []*sema.Object) (*Renaming, error) {
	asked := r
	all := family(r.ctx, r.s, r.roots, objs)
	old := all[0].Name
	v := open(r.s, r.path)
	var files, affected, asC []string
	if err := together(r.ctx, r.s, r.roots, r.path, all); err != nil {
		return nil, err
	}
	for _, o := range all {
		in := v
		if isLocal(o) && o.Unit.Path != r.path {
			in = open(r.s, o.Unit.Path)
		}
		if err := in.conflict(o, r.name); err != nil {
			return nil, err
		}
		asC = append(asC, inC(r.s, o)...)
		for _, path := range candidates(r.ctx, r.s, r.roots, r.path, o, old, "tmpl", "html") {
			if f := r.s.File(path); f != nil && (mentions(f.Text(), old) || hasTemplate(f.Text())) {
				files = append(files, path)
			}
		}
		affected = append(affected, candidates(r.ctx, r.s, r.roots, r.path, o, old, r.name)...)
	}
	if len(asC) > 0 { // which any file can use
		files = append(files, r.s.Naming(r.ctx, r.roots, nil, asC...)...)
	}
	slices.Sort(files)
	files = slices.Compact(files)
	slices.Sort(affected)
	if len(affected) > Many {
		r = &renamer{r.ctx, r.s.Aside(), r.roots, r.path, r.name}
	}
	refs, doubts := uses(r.ctx, r.s, files, all, true, asC...)
	if more := asked.joined(all, files, refs); len(more) > len(all) {
		return asked.rename(more)
	}
	out := &Renaming{Edits: map[*cache.File][]Edit{}, Doubts: doubts}
	for _, ref := range refs {
		if text := ref.Span.Text(ref.File.Text()); sema.Plain(text) == old {
			out.Edits[ref.File] = append(out.Edits[ref.File], Edit{ref.Span, r.name})
		}
	}
	after, shifts := apply(r.s, out.Edits)
	var within syntax.Span // of a local, whose name nobody has out of its function
	if o := all[0]; len(all) == 1 && isLocal(o) && o.Kind != sema.ModuleObj && o.Unit.Path == r.path {
		within = v.function(o.Span.Pos())
		if slices.ContainsFunc(refs, func(x Reference) bool { return x.File.Path != r.path || !within.Contains(x.Span.Pos()) }) {
			within = syntax.Span{} // a call says which parameter an argument is for
		}
	}
	if err := r.verify(old, slices.Compact(affected), after, shifts, within, doubts); err != nil {
		return nil, err
	}
	if o := all[0]; isMember(o) || static(o) || o.Kind == sema.StructObj { // which is also a field where it is embedded
		out.Doubts = append(out.Doubts, r.inGenerics(all, files)...)
	}
	if o := all[0]; o.Kind == sema.MethodObj || o.Kind == sema.FieldObj {
		out.Notes = append(r.columns(all), r.implements(all, after, shifts)...)
	} else if o.Kind == sema.StructObj || o.Kind == sema.AliasObj {
		out.Notes = r.tableNames(all)
	}
	return out, r.ctx.Err()
}

// joined returns some objects with what else has to go on having their name because of how
// some files use them.
func (r *renamer) joined(all []*sema.Object, files []string, refs []Reference) []*sema.Object {
	more := slices.Clone(all)
	add := func(o *sema.Object) {
		if !slices.ContainsFunc(more, o.Same) {
			more = append(more, o)
		}
	}
	for _, ref := range refs {
		if ref.shared { // it has to go on being what each of the types has
			in, off := r.s.Look(ref.File.Path, ref.Span.Pos())
			for _, o := range in.SharedAt(off) {
				add(o)
			}
		}
	}
	if k := all[0].Kind; k == sema.FieldObj || k == sema.TypeParamObj {
		r.ties(all, files, add)
	}
	return more
}

// ties calls add with what V takes for some others by their name, which are fields or type
// parameters, in the files that have it and in those that may take it without saying so.
func (r *renamer) ties(all []*sema.Object, files []string, add func(*sema.Object)) {
	files = slices.Clone(files)
	for _, o := range all {
		word := cache.Spread
		if o.Kind == sema.TypeParamObj {
			if o = sumOf(r.s, o); o == nil {
				continue
			}
			word = o.Name
		}
		files = append(files, containing(r.ctx, r.s, r.roots, related(r.s, r.roots, o), word)...)
	}
	slices.Sort(files)
	for _, t := range tied(r.ctx, r.s, slices.Compact(files), all[0].Name) {
		if slices.ContainsFunc(all, t[0].Same) || slices.ContainsFunc(all, t[1].Same) {
			add(t[0])
			add(t[1])
		}
	}
}

// sumOf returns the sum type that declares a type parameter, nil if something else does.
func sumOf(s *cache.Snapshot, o *sema.Object) (sum *sema.Object) {
	_, p, _ := s.PackageOf(o.Unit.Path)
	if p == nil {
		return nil
	}
	p.Types(func(t *sema.Object) {
		if t.Kind == sema.SumObj && t.Unit.Path == o.Unit.Path && t.Node.Pos() <= o.Span.Pos() && o.Span.Pos() < t.Node.End() {
			sum = t
		}
	})
	return sum
}

// function returns where the function that has a place is, nothing if there is none.
func (v *view) function(off int) syntax.Span {
	for _, d := range v.in.Unit.File.Decls {
		if fn, ok := d.(*syntax.FnDecl); ok && fn.Span.Contains(off) {
			return fn.Span
		}
	}
	return syntax.Span{}
}

// inGenerics lists the places x.name in the generic functions of the programs that have
// some members, when it is not known what they mean. x can be of any type there, and the
// module of the function knows nothing of it. The files that were looked at are left out.
func (r *renamer) inGenerics(all []*sema.Object, seen []string) (out []Location) {
	name := all[0].Name
	generic := func(f *cache.File, d syntax.Stmt) bool {
		fn, ok := d.(*syntax.FnDecl)
		return ok && (len(fn.TypeParams) > 0 || genericReceiver(fn)) && strings.Contains(f.Text()[d.Pos():d.End()], "."+name)
	}
	var files []string
	for _, path := range r.s.Naming(r.ctx, r.roots, nil, name) {
		f := r.s.File(path)
		if _, ok := slices.BinarySearch(seen, path); ok || f == nil || !strings.Contains(f.Text(), "."+name) {
			continue
		}
		if slices.ContainsFunc(f.Unit().File.Decls, func(d syntax.Stmt) bool { return generic(f, d) }) {
			files = append(files, path)
		}
	}
	if len(files) == 0 {
		return nil
	}
	var near []string
	done := map[string]bool{}
	for _, o := range all {
		if !done[o.Pkg.Key] {
			done[o.Pkg.Key] = true
			near = append(near, related(r.s, r.roots, o)...)
		}
	}
	for _, path := range files {
		in := r.s.Check(path)
		if in == nil || !slices.Contains(near, path) {
			continue
		}
		for _, d := range in.Unit.File.Decls {
			if generic(r.s.File(path), d) {
				out = append(out, unknown(in, r.s.File(path), d, all, nil)...)
			}
		}
	}
	return out
}

// genericReceiver reports whether fn is a method of a type such as List[T].
func genericReceiver(fn *syntax.FnDecl) bool {
	if fn.Receiver == nil {
		return false
	}
	t := fn.Receiver.Type
	for {
		p, ok := t.(*syntax.PrefixType)
		if !ok {
			_, ok = t.(*syntax.Index)
			return ok
		}
		t = p.X
	}
}

// conflict reports what already has the new name where o is declared.
func (v *view) conflict(o *sema.Object, name string) error {
	taken := fmt.Errorf("`%s` already exists", name)
	switch o.Kind {
	case sema.ModuleObj:
		if path := alias(o).Path; sema.Plain(path[len(path)-1].Name) == name {
			return fmt.Errorf("the module is already called `%s`: take away the `as` instead", name)
		}
		for u := range v.in.All() {
			if u.Def && u.Obj != nil && u.Obj.Name == name && !isMember(u.Obj) && u.Obj.Kind != sema.LabelObj {
				return taken
			}
		}
	case sema.LabelObj:
		var fn syntax.Span // that the label is in
		for _, d := range v.in.Unit.File.Decls {
			if d.Pos() <= o.Span.Pos() && o.Span.End() <= d.End() {
				fn = syntax.Span{P: int32(d.Pos()), E: int32(d.End())}
			}
		}
		for u := range v.in.All() {
			if u.Def && u.Obj != nil && u.Obj.Kind == sema.LabelObj && u.Obj.Name == name && fn.Contains(u.Span.Pos()) {
				return taken
			}
		}
		return nil
	}
	if !isMember(o) && o.Of() == "" && !o.Kind.IsType() && slices.ContainsFunc(o.Unit.Imports, func(im sema.Import) bool { return im.Name == name }) {
		return fmt.Errorf("`%s` is a module that %s imports", name, filepath.Base(o.Unit.Path))
	}
	if mod, _, joined := strings.Cut(name, "__"); joined && (mod == "builtin" || slices.ContainsFunc(o.Unit.Imports, func(im sema.Import) bool {
		return im.Name == mod || im.Path[strings.LastIndexByte(im.Path, '.')+1:] == mod
	})) {
		return fmt.Errorf("V keeps the names that start with `%s__` for the module `%s`", mod, mod)
	}
	if name == o.Unit.Module && (o.Kind == sema.ConstObj && o.Of() == "" || isLocal(o)) {
		return fmt.Errorf("`%s` is the name of the module", name)
	}
	switch {
	case o.Kind == sema.TypeParamObj:
		if v.in.Pkg.Lookup(name) != nil || slices.Contains(v.in.TypeParamsAt(o.Span.Pos()), name) {
			return taken
		}
		return nil
	case isLocal(o):
		if x := v.in.Pkg.Lookup(name); v.in.Clashes(o, name) || x != nil && x.Kind == sema.ConstObj {
			return taken
		}
		return nil
	case o.Owner != nil || o.Kind == sema.MethodObj || o.Of() != "":
		t := v.in.World.OwnerOf(o)
		if t == nil {
			return nil
		}
		if o.Of() != "" {
			if sema.OfEveryType(name) {
				return fmt.Errorf("`%s` is what V tells of every type", name)
			}
			for _, m := range append(v.in.World.Members(o.Pkg, o.Unit, t), v.in.World.Statics(o.Pkg, o.Unit, t)...) {
				if m.Name == name && m.Obj != nil && m.Obj.Kind != sema.FieldObj {
					return taken
				}
			}
			return nil
		}
		for _, m := range append(v.in.World.Members(o.Pkg, o.Unit, t), v.in.World.Statics(o.Pkg, o.Unit, t)...) {
			if m.Name == name && m.Obj != nil && (m.Obj.Kind == sema.MethodObj) == (o.Kind == sema.MethodObj) {
				return taken
			}
		}
		return nil
	}
	if x := o.Pkg.Lookup(name); x != nil && (x.Kind == sema.ConstObj) == (o.Kind == sema.ConstObj) ||
		o.Kind != sema.ConstObj && o.Pkg.Function(name) != nil {
		return taken
	}
	if x := v.in.World.Builtin.Lookup(name); x != nil && o.Pkg.Dir != v.in.World.Builtin.Dir && (x.Kind == o.Kind || x.Kind.IsType() && o.Kind.IsType()) {
		return fmt.Errorf("`%s` is provided by the language", name)
	}
	return nil
}

// shift tells where the text of a file is after some edits.
type shift []struct{ end, by int32 }

// shifts has those of all the files, by path.
type shifts map[string]shift

func (s shift) of(p int32) int32 {
	if i := sort.Search(len(s), func(i int) bool { return s[i].end > p }); i > 0 {
		return p + s[i-1].by
	}
	return p
}

// back is the opposite of of. It is false for what the edits brought.
func (s shift) back(p int32) (int32, bool) {
	i := sort.Search(len(s), func(i int) bool { return s[i].end+s[i].by > p })
	if i > 0 {
		p -= s[i-1].by
	}
	return p, i == len(s) || p <= s[i].end
}

// declared is a place, that of a declaration for one.
type declared struct {
	path string
	at   int32
}

// of returns where o is declared after the edits.
func (s shifts) of(o *sema.Object) declared {
	return declared{o.Unit.Path, s[o.Unit.Path].of(o.Span.P)}
}

// order puts edits in order and returns how they move the code.
func order(edits map[*cache.File][]Edit) shifts {
	all := shifts{}
	for f, list := range edits {
		slices.SortFunc(list, func(a, b Edit) int { return int(a.Span.P - b.Span.P) })
		list = slices.Compact(list)
		edits[f] = list
		var sh shift
		by := int32(0)
		for _, e := range list {
			by += int32(len(e.New)) - (e.Span.E - e.Span.P)
			sh = append(sh, struct{ end, by int32 }{e.Span.E, by})
		}
		all[f.Path] = sh
	}
	return all
}

// apply returns the program with the edits made. It also puts them in order.
func apply(s *cache.Snapshot, edits map[*cache.File][]Edit) (*cache.Snapshot, shifts) {
	all := order(edits)
	contents := map[string]string{}
	for f, list := range edits {
		var b strings.Builder
		at := int32(0)
		for _, e := range list {
			b.WriteString(f.Text()[at:e.Span.P])
			b.WriteString(e.New)
			at = e.Span.E
		}
		b.WriteString(f.Text()[at:])
		contents[f.Path] = b.String()
	}
	return s.WithEdits(contents), all
}

// retouch is apply for a few edits. Only the functions that they are inside of are
// analyzed again, if they are inside of functions.
func retouch(s *cache.Snapshot, edits map[*cache.File][]Edit) (*cache.Snapshot, shifts) {
	all := order(edits)
	for f, list := range edits {
		now := f
		for _, e := range slices.Backward(list) {
			now = now.Edited(e.Span.Pos(), e.Span.End(), e.New)
		}
		s = s.WithEdited(now, f.Version)
	}
	return s, all
}

// implements tells which types the new name makes implement an interface.
func (r *renamer) implements(renamed []*sema.Object, after *cache.Snapshot, moved shifts) (notes []string) {
	var files []string
	seen := map[string]bool{}
	for _, o := range renamed {
		if !seen[o.Pkg.Key] {
			seen[o.Pkg.Key] = true
			files = append(files, related(r.s, r.roots, o)...)
		}
	}
	slices.Sort(files)
	files = slices.Compact(files)
	if len(containing(r.ctx, r.s, r.roots, files, r.name)) == 0 && !slices.ContainsFunc(foreignTypes(r.ctx, r.s, r.roots, files), func(i typeIn) bool { return i.isInterface() && i.member(r.name) != nil }) {
		return nil // nothing had that name: the renamed ones go on as they were among them
	}
	type pair struct{ iface, impl declared }
	known := map[pair]bool{}
	for _, l := range links(r.ctx, r.s, r.roots, files, renamed[0].Name) {
		known[pair{moved.of(l.iface), moved.of(l.impl)}] = true
	}
	ours := map[declared]bool{}
	for _, o := range renamed {
		ours[moved.of(o)] = true
	}
	for _, l := range links(r.ctx, after, r.roots, files, r.name) {
		p := pair{shifts{}.of(l.iface), shifts{}.of(l.impl)}
		if (ours[p.iface] || ours[p.impl]) && !known[p] {
			owner := after.World(after.Config.Target).OwnerOf(l.impl)
			if n, ok := owner.(*sema.Named); ok {
				if note := fmt.Sprintf("With this name `%s` implements `%s`.", n.Name, ownerName(l.iface)); !slices.Contains(notes, note) {
					notes = append(notes, note)
				}
			}
		}
	}
	return notes
}

// verify looks at the program after the edits. Every name must go on standing for the
// same declaration, and there must not be new errors. It is what notices that a field
// would hide that of an embedded struct, or a variable a constant.
// Only a part of the code can change if within is not empty. The doubts are places that
// may need the new name too, so there can be errors without it.
func (r *renamer) verify(old string, files []string, after *cache.Snapshot, moved shifts, within syntax.Span, doubts []Location) error {
	doubtful := map[declared]bool{}
	for _, l := range doubts {
		doubtful[declared{l.File.Path, moved[l.File.Path].of(l.Span.P)}] = true
	}
	same := func(a, b *sema.Object) bool {
		if a.Kind != b.Kind || (a.Unit == nil) != (b.Unit == nil) {
			return false
		}
		if a.Unit == nil || a.Magic || b.Magic {
			return a.Name == b.Name && a.Import == b.Import
		}
		return moved.of(a) == declared{b.Unit.Path, b.Span.P}
	}
	found := make([]error, len(files))
	words := []string{old, r.name}
	cache.Parallel(len(files), func(i int) {
		if r.ctx.Err() != nil {
			return
		}
		path := files[i]
		f, sh := r.s.File(path), moved[path]
		if f == nil {
			return
		}
		soft := len(f.SyntaxErrors()) == 0
		before, known := r.s.About(path, words, soft, within)
		now, wrong := after.About(path, words, soft, syntax.Span{P: sh.of(within.P), E: sh.of(within.E)})
		names := map[int32][]*sema.Use{}
		for k := range now {
			if u := &now[k]; u.Obj != nil {
				names[u.Span.P] = append(names[u.Span.P], u)
			}
		}
		for k := range before {
			if u := &before[k]; u.Obj != nil && !slices.ContainsFunc(names[sh.of(u.Span.P)], func(n *sema.Use) bool { return u.Part == n.Part && same(u.Obj, n.Obj) }) {
				found[i] = fmt.Errorf("with the name `%s`, `%s` would no longer mean the same in %s", r.name, u.Span.Text(f.Text()), where(f, u.Span))
				return
			}
		}
		type problem struct {
			at   int32
			code string
		}
		already := map[problem]bool{}
		for _, d := range known {
			already[problem{sh.of(d.Span.P), d.Code}] = true
		}
		for _, d := range wrong {
			if d.Severity == sema.Error && !already[problem{d.Span.P, d.Code}] && !doubtful[declared{path, d.Span.P}] {
				line, _ := after.File(path).Lines().Position(d.Span.Pos())
				found[i] = fmt.Errorf("with the name `%s` there would be an error in %s:%d: %s", r.name, filepath.Base(path), line+1, d.Msg)
				return
			}
		}
	})
	for _, err := range found {
		if err != nil {
			return err
		}
	}
	return nil
}

func where(f *cache.File, sp syntax.Span) string {
	line, _ := f.Lines().Position(sp.Pos())
	return fmt.Sprintf("%s:%d", filepath.Base(f.Path), line+1)
}
