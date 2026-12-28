package main

import (
	"cmp"
	"fmt"
	"maps"
	"os"
	"regexp"
	"runtime/debug"
	"slices"
	"strings"
	"sync"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// complete asks what can be written at every name that is not a new one, as an editor
// does while somebody types it: before its first letter if it follows a dot, after that
// letter, both without the rest of the name, and with all of it there. The name must be
// offered each time, as what it is.
func init() {
	tracks["complete"] = func(c *corpus, r *report) error {
		debug.SetGCPercent(400)
		debug.SetMemoryLimit(11 << 30)
		base := cache.New(project.Detect(c.root))
		// Big files take most of the time: each part has some pieces of them.
		pieces := map[string][]bool{}
		for _, p := range c.all {
			size := int64(0)
			if i, err := os.Stat(p); err == nil {
				size = i.Size()
			}
			mine := make([]bool, size/32000+1)
			for i := range mine {
				if (c.hash(p)+uint32(i))%c.parts == c.part {
					mine[i] = true
					pieces[p] = mine
				}
			}
		}
		// Those that take longer go first, not to wait for one of them at the end.
		files := slices.SortedFunc(maps.Keys(pieces), func(a, b string) int {
			return cmp.Or(len(pieces[b])-len(pieces[a]), strings.Compare(a, b))
		})
		c.over(files, func(path string) {
			src, err := os.ReadFile(path)
			if err != nil {
				r.bad("unreadable", c.rel(path), "%v", err)
				return
			}
			(&typist{c: c, r: r, path: path, s: base.WithOpen(path, string(src), 1)}).file(pieces[path])
		})
		return nil
	}
}

// typist writes again each name of a file.
type typist struct {
	c    *corpus
	r    *report
	path string
	s    *cache.Snapshot
	in   *sema.Info

	mu    sync.Mutex
	right map[string]int
	skip  map[string]int
}

// name is one that is used in a file, and what it is part of.
type name struct {
	*syntax.Ident
	in syntax.Node
}

// file writes the names of some pieces of the file.
func (t *typist) file(pieces []bool) {
	t.right, t.skip = map[string]int{}, map[string]int{}
	t.in = t.s.Check(t.path)
	if t.in == nil {
		t.r.bad("no analysis", t.c.rel(t.path), "")
		return
	}
	var all, names []name
	for _, d := range t.in.Unit.File.Decls {
		t.names(d, nil, &all)
	}
	if !pieces[0] {
		clear(t.skip) // another part counts them
	}
	for i, mine := range pieces {
		if mine {
			names = append(names, all[i*len(all)/len(pieces):(i+1)*len(all)/len(pieces)]...)
		}
	}
	t.in.Diags() // all of the file is checked, once
	const some = 64
	cache.Parallel((len(names)+some-1)/some, func(i int) {
		right, skip := map[string]int{}, map[string]int{}
		for _, n := range names[i*some : min(len(names), (i+1)*some)] {
			t.judge(n, right, skip)
		}
		t.mu.Lock()
		defer t.mu.Unlock()
		for k, n := range right {
			t.right[k] += n
		}
		for k, n := range skip {
			t.skip[k] += n
		}
	})
	for k, n := range t.right {
		t.r.ok(k, n)
	}
	for k, n := range t.skip {
		t.r.skip(k, n)
	}
}

var (
	word  = regexp.MustCompile(`[A-Za-z_]\w*`)
	words = regexp.MustCompile("'[^']*'|\"[^\"]*\"|\\w+") // or texts, or numbers
)

// names lists the names under n that somebody has to choose, and counts the others.
func (t *typist) names(n, parent syntax.Node, out *[]name) {
	src := t.in.Unit.File.Src
	switch n := n.(type) {
	case *syntax.Ident:
		switch {
		case n.Name == "" || !word.MatchString(n.Name):
		case n.Name == "_":
			t.skip["the name of nothing: _"]++
		case isNew(n, parent):
			t.skip["the name of something new"]++
		default:
			*out = append(*out, name{n, parent})
		}
		return
	case *syntax.FnLit:
		for _, b := range n.Captures {
			*out = append(*out, name{b.Name, b})
		}
		syntax.Children(n, func(x syntax.Node) {
			if b, ok := x.(*syntax.Binding); !ok || !slices.Contains(n.Captures, b) {
				t.names(x, n, out)
			}
		})
		return
	case *syntax.Sql:
		for _, at := range words.FindAllStringIndex(n.Body.Text(src), -1) {
			sp := syntax.Span{P: n.Body.P + int32(at[0]), E: n.Body.P + int32(at[1])}
			if text := sp.Text(src); word.FindString(text) == text {
				*out = append(*out, name{&syntax.Ident{Span: sp, Name: text}, n})
			}
		}
	case *syntax.Asm:
		t.skip["words of assembly"] += len(word.FindAllString(n.Text(src), -1))
	case *syntax.Attr:
		if len(n.Uses) == 0 {
			t.skip["words of attributes"] += len(word.FindAllString(n.Text(src), -1))
		}
	}
	syntax.Children(n, func(x syntax.Node) { t.names(x, n, out) })
}

// isNew reports whether id is the name of what in declares.
func isNew(id *syntax.Ident, in syntax.Node) bool {
	switch p := in.(type) {
	case *syntax.Binding, *syntax.LabelStmt, *syntax.ModuleDecl, *syntax.EnumField:
		return true
	case *syntax.For:
		return p.Label == id
	case *syntax.ForIn:
		return p.Label == id
	case *syntax.Param:
		return p.Name == id
	case *syntax.Field:
		return p.Name == id
	case *syntax.ConstSpec:
		return p.Name == id
	case *syntax.GlobalSpec:
		return p.Name == id
	case *syntax.ImportDecl:
		return p.Alias == id
	case *syntax.EnumDecl:
		return p.Name == id
	case *syntax.StructDecl:
		return p.Name == id || slices.Contains(p.TypeParams, id)
	case *syntax.InterfaceDecl:
		return p.Name == id || slices.Contains(p.TypeParams, id)
	case *syntax.TypeDecl:
		return p.Name == id || slices.Contains(p.TypeParams, id)
	case *syntax.FnDecl:
		return p.Name == id || slices.Contains(p.TypeParams, id)
	case *syntax.FnLit:
		return slices.Contains(p.TypeParams, id)
	}
	return false
}

// judge types n again.
func (t *typist) judge(n name, right, skip map[string]int) {
	src := t.in.Unit.File.Src
	what := strings.TrimPrefix(fmt.Sprintf("%T", n.in), "*syntax.")
	where := place(t.c, t.path, t.s.File(t.path).Lines(), n.Pos())
	defer func() {
		if e := recover(); e != nil {
			t.r.bad("panic", where, "%v", e)
		}
	}()
	label := sema.Plain(n.Name)
	first := 1
	if label[0] == '@' {
		label = label[1:] // @FILE
	}
	first += len(n.Name) - len(label)
	least := first
	if n.Pos() > 0 && src[n.Pos()-1] == '.' {
		least = 0
	}
	u := t.in.UseAt(n.Pos())
	if u != nil && u.Span != n.Span {
		u = nil
	}
	if u != nil && u.Obj != nil {
		what += " " + kinds[u.Obj.Kind].name
	}
	const all = "all of the name"
	for at := least; ; at++ {
		stage := all
		switch {
		case at == len(n.Name):
		case at == 0:
			stage = "nothing yet"
		case at == first:
			stage = "a letter"
		case at < first:
			continue
		default:
			stage = "more letters"
		}
		list := t.ask(n, at)
		var found []*ide.Item
		if list != nil {
			for _, it := range list.Items {
				if it.Label == label {
					found = append(found, it.Item)
				}
			}
		}
		if len(found) == 0 {
			if list != nil && list.Partial && stage != all {
				right["there are more, typed: "+stage]++
				continue
			}
			if why := t.undeclared(n, u); why != "" {
				skip[why]++
			} else {
				t.r.bad("missing, typed: "+stage+": "+what, where, "%s", around(src, n.Span))
			}
		} else {
			right["offered, typed: "+stage]++
			if u == nil || u.Obj == nil {
				skip["kind and detail of a name without a declaration"]++
			} else {
				t.compare(n, u, found, stage, what, where, right)
			}
		}
		if stage == all {
			return
		}
		if at >= first {
			at = len(n.Name) - 1 // all that is left is the whole name
		}
	}
}

// undeclared tells why nobody can know the name n, if it is so.
func (t *typist) undeclared(n name, u *sema.Use) string {
	if u != nil && u.Obj != nil {
		return ""
	}
	switch p := n.in.(type) {
	case *syntax.Postfix:
		if p.Op == syntax.Question {
			return "a flag that who builds makes up: $if x ?"
		}
	case *syntax.Selector:
		if x, ok := p.X.(*syntax.Ident); ok && p.Sel == n.Ident && (x.Name == "C" || x.Name == "JS") {
			return "a name of C or JavaScript that no file declares"
		}
		if p.Sel == n.Ident && t.generic(p.X) {
			return "a member of a value whose type is a parameter: T"
		}
	}
	if t.elsewhere(sema.Plain(n.Name)) {
		return "a name that only other platforms or flags have"
	}
	return ""
}

// generic reports whether x is, or comes from, a value of a type that only each use of the
// function tells.
func (t *typist) generic(x syntax.Expr) bool {
	for x != nil {
		if _, ok := sema.Strip(t.in.TypeOf(x)).(*sema.TypeParam); ok {
			return true
		}
		switch y := x.(type) {
		case *syntax.Selector:
			x = y.X
		case *syntax.Call:
			x = y.Fn
		case *syntax.Index:
			x = y.X
		case *syntax.Paren:
			x = y.X
		case *syntax.OrExpr:
			x = y.X
		case *syntax.Postfix:
			x = y.X
		default:
			return false
		}
	}
	return false
}

// elsewhere reports whether the modules that the file sees declare a name, but only in
// files that V does not build here.
func (t *typist) elsewhere(name string) bool {
	w := t.in.World
	seen := []*sema.Package{t.in.Pkg, w.Builtin, w.Package(t.in.Pkg.Dir)}
	hidden := []*sema.Package{w.Hidden(t.in.Pkg.Dir), w.Hidden(w.Builtin.Dir)}
	for _, im := range t.in.Unit.Imports {
		dir := w.Resolve(t.in.Unit, im.Path)
		seen, hidden = append(seen, w.Package(dir)), append(hidden, w.Hidden(dir))
	}
	has := func(p *sema.Package) bool { return p != nil && t.namesOf(p)[name] }
	return !slices.ContainsFunc(seen, has) && slices.ContainsFunc(hidden, has)
}

func (t *typist) namesOf(p *sema.Package) map[string]bool {
	if names, ok := t.c.names.Load(p); ok {
		return names.(map[string]bool)
	}
	names := map[string]bool{}
	for _, u := range p.Units {
		for _, name := range declared(u.File) {
			names[name[strings.LastIndexByte(name, '.')+1:]] = true
		}
	}
	t.c.names.Store(p, names)
	return names
}

// ask completes n when the first letters of it are typed.
func (t *typist) ask(n name, letters int) *ide.Completion {
	off := n.Pos() + letters
	if off == n.End() {
		return ide.Complete(t.s, t.path, off)
	}
	return ide.Complete(t.s.WithEdited(t.s.File(t.path).Edited(off, n.End(), ""), 2), t.path, off)
}

// kinds has how each thing is offered.
var kinds = map[sema.Kind]struct {
	name   string
	item   ide.ItemKind
	detail string // "" for its type
}{
	sema.FnObj: {"function", ide.KindFunction, ""}, sema.MethodObj: {"method", ide.KindMethod, ""},
	sema.StructObj: {"struct", ide.KindStruct, "struct"}, sema.InterfaceObj: {"interface", ide.KindInterface, "interface"},
	sema.EnumObj: {"enum", ide.KindEnum, "enum"}, sema.SumObj: {"sum type", ide.KindType, "type"}, sema.AliasObj: {"alias", ide.KindType, "type"},
	sema.ConstObj: {"constant", ide.KindConstant, ""}, sema.GlobalObj: {"global", ide.KindVariable, ""}, sema.VarObj: {"variable", ide.KindVariable, ""},
	sema.ParamObj: {"parameter", ide.KindVariable, ""}, sema.FieldObj: {"field", ide.KindField, ""}, sema.EnumValueObj: {"enum value", ide.KindEnumMember, "-"},
	sema.VariantObj: {"variant", ide.KindEnumMember, "-"}, sema.ModuleObj: {"module", ide.KindModule, "module"}, sema.TypeParamObj: {"type parameter", ide.KindType, "type parameter"},
}

// compare checks that one of the items says what the name is, with its documentation.
func (t *typist) compare(n name, u *sema.Use, found []*ide.Item, stage, what, where string, right map[string]int) {
	k := kinds[u.Obj.Kind]
	details := []string{k.detail}
	format := func(typ sema.Type) string { return sema.Format(sema.Settled(typ), t.in.Pkg.Key) }
	switch k.detail {
	case "": // both what is declared and what it is known to be here are true
		details = []string{format(t.in.World.TypeOf(u.Obj))}
		if u.Type != nil {
			details = append(details, format(u.Type))
		}
	case "-":
		details = []string{""}
	case "module": // with the path to import, if there is one
		for _, it := range found {
			if _, path, _ := strings.Cut(it.Detail, " "); strings.HasSuffix(u.Obj.Import, strings.ReplaceAll(path, ".", "/")) {
				details = append(details, it.Detail)
			}
		}
	}
	if i := slices.IndexFunc(found, func(it *ide.Item) bool { return it.Kind == ide.KindField }); i >= 0 && u.Obj.Kind.IsType() {
		k.item = ide.KindField // an embedded struct
		details = []string{found[i].Detail}
		if typ, _, _ := strings.Cut(found[i].Detail, "["); strings.TrimLeft(typ[strings.LastIndexByte(typ, '.')+1:], "&") != u.Obj.Name {
			details = []string{u.Obj.Name}
		}
	}
	i := slices.IndexFunc(found, func(it *ide.Item) bool { return it.Kind == k.item })
	if i < 0 {
		t.r.bad("kind: "+what, where, "typed: %s, it is %d %s, not %d: %s", stage, found[0].Kind, found[0].Detail, k.item, around(t.in.Unit.File.Src, n.Span))
		return
	}
	if !slices.ContainsFunc(found, func(it *ide.Item) bool { return it.Kind == k.item && slices.Contains(details, it.Detail) }) {
		t.r.bad("detail: "+what, where, "typed: %s, it is %q, not %q: %s", stage, found[i].Detail, details, around(t.in.Unit.File.Src, n.Span))
		return
	}
	right["kind and detail"]++
	if stage != "all of the name" || u.Obj.Unit == nil || k.item == ide.KindVariable || k.item == ide.KindModule || k.detail == "type parameter" {
		return
	}
	doc := docAbove(u.Obj)
	if !slices.ContainsFunc(found, func(it *ide.Item) bool { return doc == "" || strings.Join(strings.Fields(it.Doc()), " ") == doc }) {
		t.r.bad("documentation: "+what, where, "it is %q, not %q", found[i].Doc(), doc)
		return
	}
	if doc == "" {
		right["nothing is written above the declaration"]++
	} else {
		right["documentation"]++
	}
}

// docAbove reads the lines of comments above a declaration, without the breaks.
func docAbove(o *sema.Object) string {
	lines := strings.Split(o.Unit.File.Src[:o.Span.P], "\n")
	var doc []string
	for i := len(lines) - 2; i >= 0; i-- {
		line := strings.TrimSpace(lines[i])
		if text, ok := strings.CutPrefix(line, "//"); ok {
			doc = append(doc, strings.Join(strings.Fields(text), " "))
		} else if len(doc) > 0 || !strings.HasPrefix(line, "@[") {
			break
		}
	}
	slices.Reverse(doc)
	return strings.Join(strings.Fields(strings.Join(doc, " ")), " ")
}

// around shows the line of a name, which has marks.
func around(src string, sp syntax.Span) string {
	from := strings.LastIndexByte(src[:sp.P], '\n') + 1
	to := len(src)
	if i := strings.IndexByte(src[sp.E:], '\n'); i >= 0 {
		to = sp.End() + i
	}
	from, to = max(from, sp.Pos()-80), min(to, sp.End()+60)
	return strings.TrimSpace(src[from:sp.P] + "«" + sp.Text(src) + "»" + src[sp.E:to])
}
