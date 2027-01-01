package main

import (
	"cmp"
	"maps"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// symbols-uses checks the color of each name, the others that are highlighted with it and
// the type shown next to each variable against the declaration and the type that V gives.
func init() {
	tracks["symbols-uses"] = func(c *corpus, r *report) error {
		mine, known := map[string]bool{}, map[string]bool{}
		for _, p := range c.files {
			mine[c.rel(p)] = true
		}
		for _, p := range c.all {
			known[c.rel(p)] = true
		}
		all, err := answers(func(path string) bool { return mine[path] })
		if err != nil {
			return err
		}
		j := &uses{c: c, r: r, files: map[string]*listed{}, kinds: map[string]map[int]string{}, tests: map[string][]string{}, asked: map[string]map[int]*claim{}, snap: cache.New(project.Detect("", c.root))}
		if err := j.list(slices.Collect(maps.Keys(mine))); err != nil {
			return err
		}
		for p := range mine {
			f, said := j.files[filepath.Join(c.root, p)], map[int]bool{}
			for _, a := range all[p] {
				said[a.off] = true
			}
			for _, n := range f.names {
				if !said[n.from] {
					all[p] = append(all[p], answer{off: n.from, name: f.text(n.span)})
				}
			}
			slices.SortFunc(all[p], func(a, b answer) int { return a.off - b.off })
		}
		claims := j.claims(all)
		of := map[string][]*claim{}
		for _, d := range claims {
			of[d.f.path] = append(of[d.f.path], d)
		}
		paths := map[string]bool{} // those that declare what they use
		for _, list := range all {
			for _, a := range list {
				if known[a.def] {
					paths[a.def] = true
				}
			}
		}
		for _, d := range claims {
			if d.decl != nil {
				paths[c.rel(d.decl.path)] = true
			}
		}
		if err := j.list(slices.Collect(maps.Keys(paths))); err != nil {
			return err
		}
		flags, err := flagsOf()
		if err != nil {
			return err
		}
		if err := j.settleAll(claims); err != nil {
			return err
		}
		if j.lists, err = listsOf(c, r, j.snap); err != nil {
			return err
		}
		c.each(func(path string) { // V says nothing, but it lists all that is declared
			var n *namesOf
			for _, d := range of[path] {
				if d.why == "" && !d.lost {
					if n == nil {
						n = j.lists.names(path, all[c.rel(path)])
					}
					d.listed(n)
				}
			}
		})
		for _, d := range claims {
			if d.why != "" {
				d.a.def, d.a.at = d.to.path, d.to.off
				if kinds := j.kinds[d.a.def]; d.decl != nil && kinds[d.a.at] == "" {
					kinds[d.a.at] = unlisted[d.decl.kind]
				}
				r.ok("declarations that V shows in another way: "+d.why, 1)
			}
			if j.asked[d.f.path] == nil {
				j.asked[d.f.path] = map[int]*claim{}
			}
			j.asked[d.f.path][d.a.off] = d
		}
		if j.s, err = newSession(c.root, map[string]any{"inlayHints": true}); err != nil {
			return err
		}
		c.each(func(path string) {
			if list, ok := all[c.rel(path)]; ok {
				j := *j
				j.apart = others(flags[c.rel(path)], j.snap.Config.Target.For(filepath.Base(path)))
				j.file(j.files[path], list)
			} else {
				r.skip("in a file whose syntax V does not accept", len(j.files[path].names))
			}
		})
		return nil
	}
}

// unlisted has the kinds of what V does not list: the named variants of a sum type, the fields of
// a struct without a name and the type parameters of a function without one.
var unlisted = map[sema.Kind]string{sema.VariantObj: "value", sema.FieldObj: "field", sema.TypeParamObj: "param"}

type uses struct {
	judge
	lists *lists
	s     *session
	snap  *cache.Snapshot
	kinds map[string]map[int]string // what each file declares, by where it is
	tests map[string][]string       // those that use each function, by its file and name
	asked map[string]map[int]*claim // by file and place
}

// list asks V for the names and declarations of some more files.
func (j *uses) list(paths []string) error {
	var more []string
	for _, p := range paths {
		if p = filepath.Join(j.c.root, p); j.files[p] == nil {
			more = append(more, p)
		}
	}
	files, err := listing(more)
	if err != nil {
		return err
	}
	names, err := listing(more, "names")
	if err != nil {
		return err
	}
	for p, f := range files {
		f.names = names[p].names
		j.files[p], j.kinds[j.c.rel(p)] = f, f.declared()
	}
	return nil
}

// declares is what names of the same thing have in common.
type declares struct {
	path string
	at   int
	name string // as `a` and `b` in list.sort(a < b) come from the same place
}

func (j *uses) file(f *listed, list []answer) {
	path := j.c.rel(f.path)
	painted := j.painted(j.s, f)
	tree := syntax.Parse(f.src)
	same := map[declares][]int{}
	of := map[int]declares{} // of each name
	hovers := map[int]string{}
	right := 0
	for i, a := range list {
		hovers[a.off] = a.hover
		at := f.position(a.off)
		if a.def == "" {
			j.alone(f, tree, a, painted)
			continue
		}
		if _, ok := painted[at]; !ok && (a.name == "map" || slices.Contains(sema.BasicNames(), a.name)) {
			j.r.nothing("without a color: types of the language", 1)
			continue
		}
		d := declares{a.def, a.at, strings.TrimPrefix(a.name, "@")}
		want, mods := "", 0
		from := j.files[filepath.Join(j.c.root, a.def)]
		kind := j.kind(f, tree, a)
		named := kind != "" && strings.TrimPrefix(from.text(from.one(a.at)), "@") == strings.TrimPrefix(a.name, "@")
		next := i+1 < len(list) && list[i+1].def == a.def && list[i+1].at == a.at && list[i+1].name != a.name && f.src[a.off+len(a.name):list[i+1].off] == "." // V tells of the member that follows
		if im, ok := j.module(f, a, next); ok {
			want, d.path, d.at = "namespace", path, im
			if im == a.off {
				mods = declaration
			}
		} else if next {
			if a.name == "C" || a.name == "JS" {
				j.r.nothing("without a color: C and JS before a name", 1)
				continue
			}
			want, d.name = "namespace", ""
		} else if l := ide.Definition(j.snap, f.path, a.off); len(l) == 0 || j.c.rel(l[0].File.Path) != a.def || l[0].Span.Pos() != a.at {
			if _, ok := painted[at]; !ok && a.name == "_" {
				j.r.nothing("without a color: _, which names nothing", 1)
			} else {
				j.r.skip("declared in another place for V: names tells who is right", 1)
			}
			continue
		} else if named {
			want, mods = colorOf[kind], modsOf(kind, a, path)
		} else if slices.Contains([]string{"it", "a", "b", "err", "index"}, a.name) {
			want = "variable"
		} else {
			j.bad("uses: leads to what has another name in "+within(tree, a.off), j.at(f, at), "%s: %s:%d", a.name, a.def, a.at)
			continue
		}
		if d.name != "" {
			same[d] = append(same[d], a.off)
			of[a.off] = d
		}
		if x, ok := painted[at]; j.tinted(f, tree, a, x, ok, want, mods) {
			right++
		}
	}
	j.r.ok("semanticTokens: names as what V says that they are", right)
	j.highlights(f, tree, same, of)
	j.hints(f, hovers)
}

// module returns where a file imports the module that a name stands for, if V shows that it is
// that one: it finds there what follows the name, or what else the file uses from it.
func (j *uses) module(f *listed, a answer, next bool) (int, bool) {
	u := j.snap.Check(f.path).UseAt(a.off)
	if u == nil || u.Obj == nil || u.Obj.Kind != sema.ModuleObj {
		return 0, false
	}
	d := j.declaring(f.path, a.off)
	if d == nil || d.path != f.path {
		return 0, false
	}
	asked := j.asked[f.path][a.off]
	return d.at, next && filepath.Join(j.c.root, filepath.Dir(a.def)) == d.dir || asked != nil && asked.why != "" ||
		d.at == a.off && a.at == a.off && a.def == j.c.rel(f.path)
}

// kind tells what declares a name of a file.
func (j *uses) kind(f *listed, tree *syntax.File, a answer) string {
	if d := j.asked[f.path][a.off]; d != nil && d.decl != nil && d.decl.isType() {
		path := tree.PathTo(a.off) // it can be the field of what embeds the type
		switch x := path[len(path)-2].(type) {
		case *syntax.Arg:
			if x.Name != nil && x.Name.Pos() == a.off {
				return "embed"
			}
		case *syntax.Selector:
			id, ok := x.X.(*syntax.Ident)
			if !ok {
				return "embed"
			}
			if u := j.snap.Check(f.path).UseAt(id.Pos()); x.Sel.Pos() == a.off && u != nil && u.Obj != nil && u.Obj.Kind != sema.ModuleObj {
				return "embed"
			}
		}
	}
	return j.kinds[a.def][a.at]
}

// modsOf returns the modifiers of a name that something of that kind declares.
func modsOf(kind string, a answer, path string) int {
	mods := modifiers(kind) &^ declaration
	if a.def == path && a.at == a.off {
		mods |= declaration
	}
	if inLibrary(a.def) && !local(kind) {
		mods |= library
	}
	return mods
}

// tinted reports whether a name has the color of what declares it.
func (j *uses) tinted(f *listed, tree *syntax.File, a answer, x color, ok bool, want string, mods int) bool {
	where := j.at(f, f.position(a.off))
	switch {
	case !ok:
		j.bad("colors: none for a "+want+" in "+within(tree, a.off), where, "%s", a.name)
	case ide.TokenTypes[x.kind] != want:
		j.bad("colors: "+ide.TokenTypes[x.kind]+" for a "+want+" in "+within(tree, a.off), where, "%s: %s:%d", a.name, a.def, a.at)
	case x.mods != mods:
		j.bad("colors: other modifiers for a "+want, where, "%s: %b, not %b", a.name, x.mods, mods)
	default:
		return true
	}
	return false
}

// alone judges a name that nothing declares for V, or something that it does not show.
func (j *uses) alone(f *listed, tree *syntax.File, a answer, painted map[lsp.Position]color) {
	at, around, path := f.position(a.off), within(tree, a.off), tree.PathTo(a.off)
	x, ok := painted[at]
	in := j.snap.Check(f.path)
	u, several := in.UseAt(a.off), in.SharedAt(a.off)
	unknown := len(several) == 0 && (u == nil || u.Obj == nil)
	d := j.asked[f.path][a.off]
	why := f.plain(span{a.off, a.off + len(a.name)}, around)
	switch {
	case len(several) > 0 && d != nil && d.said != "":
		where, kind, of := j.at(f, at), several[0].Kind, owning(d.of())
		if !oneWord.MatchString(of) {
			j.r.skip("a member of several types, and V does not say of which", 1)
		} else if !slices.ContainsFunc(several, func(o *sema.Object) bool { return owner(o) == of }) && !branched(f, path, of) { // or what one embeds has it
			j.bad("uses: a member of several types, and not of the one that V says", where, "%s: %s", a.name, d.said)
		} else if want := map[sema.Kind]string{sema.FieldObj: "property", sema.MethodObj: "method"}[kind]; !ok || ide.TokenTypes[x.kind] != want {
			j.bad("colors: none for a "+want+" of several types", where, "%s", a.name)
		} else {
			j.r.ok("semanticTokens: a member that several types have, and the one that V says is one of them", 1)
		}
	case unknown && !ok && why != "" && len(ide.Highlight(j.snap, f.path, a.off)) == 0:
		j.r.nothing("without a color: "+why, 1)
	case unknown && ok && ide.TokenTypes[x.kind] == "variable":
		if inCondition(path) {
			j.r.ok("semanticTokens: names in the condition of a $if, which nothing declares", 1)
		} else {
			j.bad("colors: a word of $if in "+around, j.at(f, at), "%s", a.name)
		}
	case unknown && ok && x.mods == library && ide.TokenTypes[x.kind] == "type" && sema.IsBasic(a.name):
		j.r.ok("semanticTokens: integers such as u24, which have their name from how many bits they have", 1)
	case unknown && ok && x.mods == library && d != nil && (d.said != "" || d.none != ""):
		if called := strings.HasPrefix(f.src[a.off+len(a.name):], "("); called != (ide.TokenTypes[x.kind] == "method") {
			j.bad("colors: "+ide.TokenTypes[x.kind]+" that is called or not", j.at(f, at), "%s", a.name)
		} else {
			j.r.ok("semanticTokens: members that the language gives, which V takes and does not declare", 1)
		}
	case unknown && d != nil && d.lost:
		j.r.ok("semanticTokens: names that nothing declares, as V says", 1)
	case unknown && !ok && d != nil && d.none != "" && d.said == "":
		j.r.nothing("without a color, and V says nothing of it: "+strings.TrimPrefix(d.none, "neither says anything: "), 1)
	case unknown && !ok && unread(around):
		j.r.skip("names of V in assembly, which vlupus does not read", 1)
	case unknown && d != nil && d.said != "":
		j.bad("colors: none for what V finds: "+j.before(f, a.off)+" in "+unseen(path), j.at(f, at), "%s: %s", a.name, d.said)
	case unknown:
		j.r.skip("neither V nor vlupus finds it: "+unseen(path), 1)
	case d == nil && strings.HasPrefix(around, "Ident in Param in FnType") && ok && ide.TokenTypes[x.kind] == "parameter" && x.mods == declaration:
		j.r.ok("semanticTokens: the parameters of a type of function, which nothing can use", 1)
	case d == nil:
		j.r.skip("V does not look at it: "+around, 1)
	default:
		if d.decl != nil { // at least it has the color of what declares it for vlupus
			a.def, a.at = j.c.rel(d.decl.path), d.decl.at
			if kind := cmp.Or(j.kind(f, tree, a), unlisted[d.decl.kind]); kind != "" && !j.tinted(f, tree, a, x, ok, colorOf[kind], modsOf(kind, a, j.c.rel(f.path))) {
				return
			}
		}
		j.r.skip("V does not look at it: "+unseen(path), 1)
	}
}

var oneWord = regexp.MustCompile(`^\w+$`)

// branched reports whether a path is in a branch of a match for a type, among others.
func branched(f *listed, path []syntax.Node, of string) bool {
	return slices.ContainsFunc(path, func(n syntax.Node) bool {
		b, ok := n.(*syntax.MatchBranch)
		return ok && regexp.MustCompile(`\b`+of+`\b`).MatchString(f.src[b.Pos():b.Body.Pos()])
	})
}

// before tells what vlupus knows of the value that the name at off is a member of.
func (j *uses) before(f *listed, off int) string {
	in, path := j.snap.Check(f.path), j.snap.File(f.path).Unit().File.PathTo(off)
	if len(path) < 2 {
		return "no code"
	}
	sel, ok := path[len(path)-2].(*syntax.Selector)
	if !ok || sel.Sel.Pos() != off {
		return "a name"
	}
	if u := in.UseAt(sel.X.Pos()); u != nil && u.Obj != nil && u.Obj.Kind == sema.ModuleObj && u.Span.End() == sel.X.End() {
		return "a name of a module"
	}
	t := in.TypeOf(sel.X)
	if t == nil {
		return "a member of a value without a type"
	}
	for _, p := range in.TypeParamsAt(off) {
		if regexp.MustCompile(`\b` + p + `\b`).MatchString(sema.Format(t, in.Pkg)) {
			return "a member of a value whose type depends on a parameter"
		}
	}
	return "a member"
}

// inCondition reports whether a path ends in the condition of a $if.
func inCondition(path []syntax.Node) bool {
	for i, n := range path {
		if f, ok := n.(*syntax.If); ok && f.Comptime && i+2 < len(path) {
			if b, ok := path[i+1].(*syntax.IfBranch); ok && path[i+2] != syntax.Node(b.Body) {
				return true
			}
		}
	}
	return false
}

// unseen tells the kind of code that a path ends in, by what makes V not look at it.
func unseen(path []syntax.Node) string {
	why := "other code"
	for i, n := range path {
		switch n := n.(type) {
		case *syntax.FnDecl:
			if len(n.TypeParams) > 0 || n.Receiver != nil && indexed(n.Receiver.Type) {
				why = "generic code"
			}
		case *syntax.If:
			if n.Comptime {
				why = "a branch of $if"
			}
		case *syntax.MatchBranch:
			if i+1 < len(path) && path[i+1] != syntax.Node(n.Body) {
				return "a value of a match"
			}
		}
	}
	return why
}

func indexed(t syntax.Expr) bool {
	switch t := t.(type) {
	case *syntax.PrefixType:
		return indexed(t.X)
	case *syntax.Index:
		return true
	}
	return false
}

// highlights asks for the others at each name.
func (j *uses) highlights(f *listed, tree *syntax.File, same map[declares][]int, of map[int]declares) {
	path := j.c.rel(f.path)
	right, others, more := 0, 0, map[int]bool{}
	for d, want := range same {
		if j.kinds[path][d.at] != "" && d.path == path && !slices.Contains(want, d.at) {
			want = append(want, d.at)
			slices.Sort(want)
		}
		for _, off := range want {
			got := map[int]bool{}
			for _, r := range ide.Highlight(j.snap, f.path, off) {
				got[r.Span.Pos()] = r.Def
			}
			where := j.at(f, f.position(off))
			ok := true
			for _, w := range want {
				def, found := got[w]
				delete(got, w)
				if ok = ok && found; !found {
					j.bad("highlights: none for one in "+within(tree, w), where, "%s: %d", d.name, w)
				} else if def != (d.path == path && d.at == w) {
					group := "highlights: declares it or not"
					if j.embeds(d) {
						group = "highlights: a struct and what embeds it"
					}
					j.bad(group, where, "%s: %d", d.name, w)
				}
			}
			for g := range got {
				if x, known := of[g]; known && j.replaces(d, x) {
					others++
				} else if known {
					ok = false
					group := "highlights: one of something else in " + within(tree, g)
					if x.name == d.name && (j.embeds(d) || j.embeds(x)) {
						group = "highlights: a struct and what embeds it"
					}
					j.bad(group, where, "%s: %d is of %s:%d", d.name, g, x.path, x.at)
				} else {
					more[g] = true
				}
			}
			if ok {
				right++
			}
		}
	}
	j.r.ok("documentHighlight: names", right)
	j.r.ok("documentHighlight: with the declaration that another platform or flag has in the place of one", others)
	j.highlighted(f, same)
	for g := range more {
		if u := j.snap.Check(f.path).UseAt(g); u != nil && u.Obj != nil && u.Obj.Kind == sema.ModuleObj {
			j.r.skip("highlighted with the import of a module, and V does not find what follows it", 1)
		} else {
			j.r.skip("highlighted with names that V knows, and it does not show what declares it: "+unseen(tree.PathTo(g)), 1)
		}
	}
}

// replaces reports whether two declarations of a module are of the same thing, as those of
// the branches of a $if.
func (j *uses) replaces(a, b declares) bool {
	find := func(d declares) *decl {
		f := j.files[filepath.Join(j.c.root, d.path)]
		if i := slices.IndexFunc(f.decls, func(x *decl) bool { return x.name.from == d.at }); i >= 0 {
			return f.decls[i]
		}
		return nil
	}
	x, y := find(a), find(b)
	return x != nil && y != nil && a.name == b.name && x.kind == y.kind && x.typ == y.typ && filepath.Dir(a.path) == filepath.Dir(b.path)
}

func (j *uses) embeds(d declares) bool { return j.kinds[d.path][d.at] == "embed" }

// highlighted asks the server about the name that a file uses most, for the places that it
// counts as the protocol does.
func (j *uses) highlighted(f *listed, same map[declares][]int) {
	off, most := 0, 0
	for _, list := range same {
		if len(list) > most || len(list) == most && list[0] < off {
			off, most = list[0], len(list)
		}
	}
	if most == 0 {
		return
	}
	var want, got []lsp.Range
	for _, r := range ide.Highlight(j.snap, f.path, off) {
		want = append(want, f.rangeOf(span{r.Span.Pos(), r.Span.End()}))
	}
	var list []lsp.DocumentHighlight
	at := f.position(off)
	err := j.s.ask("textDocument/documentHighlight", lsp.TextDocumentPositionParams{TextDocument: lsp.TextDocumentIdentifier{URI: uriOf(f.path)}, Position: at}, &list)
	for _, h := range list {
		got = append(got, h.Range)
	}
	if err != nil || !slices.Equal(got, want) {
		j.bad("highlights: the server tells other places", j.at(f, at), "%v: %v, not %v", err, got, want)
	} else {
		j.r.tell("documentHighlight: files asked to the server", 1)
	}
}

var (
	lengths = regexp.MustCompile(`\[[^\[\]]+\]`)
	ranged  = regexp.MustCompile(`^ in [^\n{]*[^.]\.\.[^.]`)
	inner   = regexp.MustCompile(`@local@\w+`)
	named   = regexp.MustCompile(`([(,] ?(?:mut )?)(\w+) ([\w\[&?!(.])`)
	module  = regexp.MustCompile(`\b[a-z_]\w*\.`)
	unnamed = regexp.MustCompile(`\b(\w+\.)*Anon(Struct|Union)_\w+`)
	simpler = strings.NewReplacer("fn(", "fn (", "!void", "!", "?void", "?", "mut ?&", "mut ?", "byteptr", "&u8", "charptr", "&char", "chan mut ", "chan &")
)

// plainType writes a type without what V and vlupus only write in another way: the names of
// the parameters of a function, what returns nothing, where a local type is, and one that has
// no name.
func plainType(t string) string {
	t = unnamed.ReplaceAllStringFunc(t, func(s string) string {
		if strings.Contains(s, "AnonUnion_") {
			return "union"
		}
		return "struct"
	})
	t = named.ReplaceAllStringFunc(simpler.Replace(inner.ReplaceAllString(t, "")), func(s string) string {
		m := named.FindStringSubmatch(s)
		if m[2] == "mut" || m[2] == "chan" || m[2] == "thread" || m[2] == "fn" {
			return s
		}
		return m[1] + m[3]
	})
	return strings.ReplaceAll(t, "mut &", "mut ") // V says it either way
}

// stands reports whether a type is an alias of the other one.
func (j *uses) stands(alias, other string) bool {
	alias = module.ReplaceAllString(alias, "")
	for _, f := range j.files {
		for _, d := range f.decls {
			if d.kind == "type" && f.text(d.name) == alias {
				_, is, _ := strings.Cut(f.text(d.at), "=")
				if module.ReplaceAllString(strings.TrimSpace(is), "") == module.ReplaceAllString(other, "") {
					return true
				}
			}
		}
	}
	return false
}

// long reports whether vlupus knows that a variable has the type that V says, and does not
// show it for its length.
func (j *uses) long(f *listed, n name, own *regexp.Regexp, want string) bool {
	h := ide.Hover(j.snap, f.path, n.from)
	if h == nil {
		return false
	}
	_, t, _ := strings.Cut(h.Code, f.text(n.span)+" ")
	return len(t) > 60 && plainType(own.ReplaceAllString(t, "")) == want
}

// hints compares the types next to the variables, which V shows as in a hover.
func (j *uses) hints(f *listed, hovers map[int]string) {
	path := j.c.rel(f.path)
	var hints []lsp.InlayHint
	end := f.position(len(f.src))
	if err := j.s.ask("textDocument/inlayHint", lsp.InlayHintParams{TextDocument: lsp.TextDocumentIdentifier{URI: uriOf(f.path)}, Range: lsp.Range{End: end}}, &hints); err != nil {
		j.bad("hints: fails", path, "%v", err)
		return
	}
	got := map[lsp.Position]string{}
	for _, h := range hints {
		got[h.Position] = h.Label
	}
	own := regexp.MustCompile(`\b(main|` + regexp.QuoteMeta(f.module) + `)\.`)
	tree := syntax.Parse(f.src)
	right := 0
	for _, n := range f.names {
		if n.kind != "variable" {
			continue
		}
		where, at := j.at(f, f.position(n.from)), f.position(n.to)
		ours := got[at]
		delete(got, at)
		text, _, _ := strings.Cut(hovers[n.from], "\n")
		want, ok := strings.CutPrefix(text, f.text(n.span)+" ")
		want = plainType(own.ReplaceAllString(want, "")) // as code of the module writes it
		group, plain := "hints: another type", plainType(own.ReplaceAllString(ours, ""))
		switch {
		case !ok, want == "void", strings.Contains(want, "unknown"):
			if ours == "" {
				j.r.skip("neither V nor vlupus tells the type of the variable", 1)
			} else if h := ide.Hover(j.snap, f.path, n.from); h != nil && strings.HasSuffix(h.Code, " "+ours) {
				j.r.skip("V does not tell the type of the variable: it is that of its hover, which types judges", 1)
			} else {
				j.bad("hints: another type than in the hover", where, "%s %s", f.text(n.span), ours)
			}
			continue
		case plain == want:
			right++
			continue
		case ours == "" && j.long(f, n, own, want):
			j.r.ok("inlayHint: types of more than 60 letters, known and not shown", 1)
			continue
		case ours == "":
			group = "hints: none in " + within(tree, n.from)
		case lengths.ReplaceAllString(plain, "[N]") == lengths.ReplaceAllString(want, "[N]"):
			group = "hints: a length"
		case j.stands(ours, want):
			group = "hints: what an alias stands for"
		case want == "&?"+plain:
			group = "hints: the option that a guard opens"
		case want == "int" && ranged.MatchString(f.src[n.to:]):
			group = "hints: a range"
		}
		j.bad(group, where, "%s %s, not %s", f.text(n.span), ours, want)
	}
	for at, text := range got {
		j.bad("hints: not next to a variable", j.at(f, at), "%s", text)
	}
	j.r.ok("inlayHint: variables", right)
}
