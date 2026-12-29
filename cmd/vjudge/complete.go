package main

import (
	"cmp"
	"fmt"
	"maps"
	"os"
	"path/filepath"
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
			(&retyper{c: c, r: r, path: path, base: base, s: base.WithOpen(path, string(src), 1)}).file(pieces[path])
		})
		return nil
	}
}

// retyper writes again each name of a file.
type retyper struct {
	c    *corpus
	r    *report
	path string
	base *cache.Snapshot // without the file
	s    *cache.Snapshot
	in   *sema.Info

	mu    sync.Mutex
	right map[string]int
	skip  map[string]int
	news  map[string]bool // what the file declares, in any place
}

// usedName is one that is used in a file, and what it is part of.
type usedName struct {
	*syntax.Ident
	in syntax.Node
}

// file writes the names of some pieces of the file.
func (t *retyper) file(pieces []bool) {
	t.right, t.skip, t.news = map[string]int{}, map[string]int{}, map[string]bool{}
	t.in = t.s.Check(t.path)
	if t.in == nil {
		t.r.bad("no analysis", t.c.rel(t.path), "")
		return
	}
	var all, names []usedName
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
	aWord = regexp.MustCompile(`[A-Za-z_]\w*`)
	words = regexp.MustCompile("'[^']*'|\"[^\"]*\"|\\w+") // or texts, or numbers

	operand        = regexp.MustCompile(`\(([a-z_]\w*)\)`)
	attributeWords = regexp.MustCompile(words.String() + `|[;\[]`)
)

// names lists the names under n that somebody has to choose, and counts the others.
func (t *retyper) names(n, parent syntax.Node, out *[]usedName) {
	src := t.in.Unit.File.Src
	switch n := n.(type) {
	case *syntax.Ident:
		switch {
		case n.Name == "" || !aWord.MatchString(n.Name):
		case n.Name == "_":
			t.skip["the name of nothing: _"]++
		case isNew(n, parent) || t.declares(n, parent):
			t.skip["the name of something new"]++
			t.news[sema.Plain(n.Name)] = true
		default:
			*out = append(*out, usedName{n, parent})
		}
		return
	case *syntax.FnLit:
		for _, b := range n.Captures {
			*out = append(*out, usedName{b.Name, b})
		}
		syntax.Children(n, func(x syntax.Node) {
			if b, ok := x.(*syntax.Binding); !ok || !slices.Contains(n.Captures, b) {
				t.names(x, n, out)
			}
		})
		return
	case *syntax.Sql: // the words of SQL, which are not in the tree
		known := map[int]bool{}
		syntax.Walk(n, func(x syntax.Node) bool {
			if id, ok := x.(*syntax.Ident); ok {
				known[id.Pos()] = true
			}
			return true
		})
		for _, at := range words.FindAllStringIndex(n.Body.Text(src), -1) {
			sp := syntax.Span{P: n.Body.P + int32(at[0]), E: n.Body.P + int32(at[1])}
			if text := sp.Text(src); aWord.FindString(text) == text && !known[sp.Pos()] {
				*out = append(*out, usedName{&syntax.Ident{Span: sp, Name: text}, n})
			}
		}
	case *syntax.Asm:
		text := n.Text(src)
		t.skip["a word of assembly"] += len(aWord.FindAllString(text, -1))
		for _, at := range operand.FindAllStringSubmatchIndex(text, -1) {
			if at[0] > strings.IndexByte(text, ';') { // after the instructions
				t.skip["a word of assembly"]--
				sp := syntax.Span{P: n.P + int32(at[2]), E: n.P + int32(at[3])}
				*out = append(*out, usedName{&syntax.Ident{Span: sp, Name: sp.Text(src)}, n})
			}
		}
	case *syntax.Attr:
		t.attribute(n, out)
	}
	syntax.Children(n, func(x syntax.Node) { t.names(x, n, out) })
}

// attribute lists the names in @[...] that V knows: those of the attributes and, after an
// if, those of the flags. The structs that declare others are nodes.
func (t *retyper) attribute(n *syntax.Attr, out *[]usedName) {
	src := t.in.Unit.File.Src
	first, cond := true, false // at the beginning of one, in the condition of one
	for _, at := range attributeWords.FindAllStringIndex(n.Text(src), -1) {
		sp := syntax.Span{P: n.P + int32(at[0]), E: n.P + int32(at[1])}
		if slices.ContainsFunc(n.Uses, func(x *syntax.StructLit) bool { return x.Pos() <= sp.Pos() && sp.End() <= x.End() }) {
			continue
		}
		text := sp.Text(src)
		switch {
		case text == ";" || text == "[":
			first, cond = true, false
			continue
		case aWord.FindString(text) != text || text == "true" || text == "false":
		case first && t.c.attributes()[text], cond && !strings.HasPrefix(strings.TrimSpace(src[sp.E:]), "?"):
			*out = append(*out, usedName{&syntax.Ident{Span: sp, Name: text}, n})
		case first:
			t.skip["an attribute that V does not know"]++
		case cond:
			t.skip["a flag that who builds makes up: $if x ?"]++
		default:
			t.skip["a word in the value of an attribute"]++
		}
		first, cond = false, cond || first && text == "if"
	}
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

// declares reports whether id, which could be the name of something that is there, declares it:
// a named variant and what a pattern takes from it, or a field of a struct without a name.
func (t *retyper) declares(id *syntax.Ident, in syntax.Node) bool {
	switch in.(type) {
	case *syntax.TypeDecl, *syntax.Call, *syntax.Arg:
		u := t.in.UseAt(id.Pos())
		return u != nil && u.Obj != nil && u.Obj.Unit == t.in.Unit && u.Obj.Span == id.Span
	}
	return false
}

// judge types n again.
func (t *retyper) judge(n usedName, right, skip map[string]int) {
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
	if strings.HasSuffix(src[:n.Pos()], ".") && !strings.HasSuffix(src[:n.Pos()], "..") {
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
		if stage != all && t.c.hash(where)%againOf == 0 {
			if a, b := asText(list), asText(t.askAgain(n, at)); a == b {
				right["the same as with the file read again"]++
			} else {
				i := 0
				for i < min(len(a), len(b)) && a[i] == b[i] {
					i++
				}
				t.r.bad("another list with the file read again", where, "typed: %s, %.80q is not %.80q: %s", stage, a[i:], b[i:], lineAround(src, n.Span))
			}
		}
		var found []*ide.Item
		if list != nil {
			for _, it := range list.Items {
				if it.Label == label {
					found = append(found, it.Item)
				}
			}
		}
		if u != nil && u.Obj != nil && u.Obj.Lang != "" && u.Obj.Kind == sema.FnObj && !slices.ContainsFunc(found, func(it *ide.Item) bool { return it.Kind == ide.KindFunction }) {
			found = nil // C has a struct stat and a function stat
		}
		if len(found) == 0 {
			if list != nil && list.Partial && stage != all {
				skip["the list was cut before it, typed: "+stage]++
				continue
			}
			if why := cmp.Or(t.undeclared(n, u), t.refused(where)); why != "" {
				skip[why]++
			} else {
				t.r.bad("missing, typed: "+stage+": "+what, where, "%s", lineAround(src, n.Span))
			}
		} else {
			right["offered, typed: "+stage]++
			if u == nil || u.Obj == nil {
				if kind, detail := t.given(n); kind == 0 {
					skip["kind and detail of a name without a declaration"]++
				} else if slices.ContainsFunc(found, func(it *ide.Item) bool { return it.Kind == kind && it.Detail == detail }) {
					right["kind and detail of what V gives"]++
				} else {
					t.r.bad("kind: "+what, where, "typed: %s, it is %d %q, not %d %q: %s", stage, found[0].Kind, found[0].Detail, kind, detail, lineAround(src, n.Span))
				}
			} else {
				t.compare(n, u, found, stage, what, where, right, skip)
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

// againOf is one of how many names are asked for again without the way of the server.
const againOf = 1000

var basicNames = sema.BasicNames()

// given tells how a name that V has without a declaration is offered, 0 if it is another.
func (t *retyper) given(n usedName) (kind ide.ItemKind, detail string) {
	switch p := n.in.(type) {
	case *syntax.Attr:
		if t.c.attributes()[n.Name] {
			return ide.KindKeyword, "attribute"
		}
		return ide.KindKeyword, "flag"
	case *syntax.Branch:
		return ide.KindKeyword, "label"
	case *syntax.ImportDecl:
		return ide.KindModule, "module"
	case *syntax.ComptimeType:
		return ide.KindKeyword, "type"
	case *syntax.ComptimeCall:
		if p.Name == n.Ident {
			if len(p.Args) == 0 && n.Name != "dbg" && strings.IndexAny(t.in.Unit.File.Src[n.End():], "(.") != 0 { // $int
				return ide.KindKeyword, "type"
			}
			return ide.KindKeyword, ""
		}
	case *syntax.Selector:
		if p.Sel == n.Ident {
			return 0, ""
		}
	case *syntax.Arg:
		if p.Name == n.Ident {
			return 0, ""
		}
	case *syntax.EnumVal, *syntax.Sql, *syntax.Asm:
		return 0, ""
	}
	switch {
	case n.Name == "C" || n.Name == "JS":
		return ide.KindModule, "module"
	case slices.Contains(t.in.TypeParamsAt(n.Pos()), n.Name):
		return ide.KindType, "type parameter"
	case slices.Contains(basicNames, n.Name):
		return ide.KindType, "type"
	}
	return 0, ""
}

// undeclared tells why nobody can know the name n, if it is so: V does not know it either,
// or that is what happens to the value that has it.
func (t *retyper) undeclared(n usedName, u *sema.Use) string {
	if p, ok := n.in.(*syntax.ImportDecl); ok {
		for _, im := range t.in.Unit.Imports {
			if im.Decl == p && t.in.World.Package(t.in.World.Resolve(t.in.Unit, im.Path)) == nil && !t.beside(im.Path) {
				return notThere
			}
		}
	}
	if u != nil && u.Obj != nil {
		if u.Obj.Unsure {
			return t.unbuilt(n.Pos())
		}
		return ""
	}
	var of syntax.Expr // what should have it
	switch p := n.in.(type) {
	case *syntax.Postfix:
		if p.Op == syntax.Question {
			return "a flag that who builds makes up: $if x ?"
		}
	case *syntax.Selector:
		if p.Sel == n.Ident {
			return cmp.Or(t.lost(p, 0), t.elsewhere(p.X, n.Name), t.unbuilt(n.Pos()))
		}
	case *syntax.EnumVal:
		return cmp.Or(t.lostValue(n), t.unbuilt(n.Pos()))
	case *syntax.Attr:
		return ""
	case *syntax.Binary:
		if p.X == n.Ident && slices.ContainsFunc(t.in.Unit.File.PathTo(n.Pos()), func(x syntax.Node) bool { m, ok := x.(*syntax.MapLit); return ok && m.Orm }) {
			return "the column of a table that is not said there: { name == x }"
		}
	case *syntax.Arg:
		if p.Name != n.Ident {
			break
		}
		for _, above := range slices.Backward(t.in.Unit.File.PathTo(n.Pos())) {
			switch x := above.(type) {
			case *syntax.StructLit:
				of = x.Type
			case *syntax.Call:
				of = x.Fn
				if u := t.in.UseAt(x.Fn.End() - 1); u != nil && u.Obj != nil && u.Obj.Kind == sema.FnObj && slices.ContainsFunc(t.in.World.Signature(u.Obj).Params, func(p sema.Param) bool {
					_, ok := sema.Strip(p.Type).(*sema.TypeParam)
					return ok
				}) {
					return ofParam
				}
			default:
				continue
			}
			return cmp.Or(t.lost(of, 0), t.elsewhere(of, n.Name), t.unbuilt(n.Pos()))
		}
	}
	return cmp.Or(t.lost(n.Ident, 0), t.unbuilt(n.Pos()))
}

// beside reports whether a file next to this one says that it is of the module.
func (t *retyper) beside(module string) bool {
	files, _ := filepath.Glob(filepath.Join(filepath.Dir(t.path), "*.v"))
	return slices.ContainsFunc(files, func(p string) bool {
		src, _ := os.ReadFile(p)
		return regexp.MustCompile(`(?m)^module ` + regexp.QuoteMeta(module) + `$`).Match(src)
	})
}

// refused tells if V refuses the line of a place, in the answers that its own tests have.
func (t *retyper) refused(where string) string {
	line := "\n" + where[:strings.LastIndexByte(where, ':')+1]
	for p := t.path; strings.Contains(p, "/checker/tests/"); p = filepath.Dir(p) {
		if out, err := os.ReadFile(strings.TrimSuffix(p, ".v") + ".out"); err == nil {
			if _, after, ok := strings.Cut("\n"+string(out), line); ok && regexp.MustCompile(`^\d+: error: `).MatchString(after) {
				return "V says that something is wrong in the line, in a test of its errors"
			}
		}
	}
	return ""
}

// lostValue is lost for what says which enum the value n is of: what it is compared with, or
// what takes it.
func (t *retyper) lostValue(n usedName) (why string) {
	for _, x := range slices.Backward(t.in.Unit.File.PathTo(n.Pos())) {
		switch x := x.(type) {
		case *syntax.Binary:
			why = cmp.Or(t.lost(x.X, 0), t.lost(x.Y, 0))
		case *syntax.Call:
			why = t.lost(x.Fn, 0)
		case *syntax.StructLit:
			why = t.lost(x.Type, 0)
		case *syntax.Match:
			why = t.lost(x.Subject, 0)
		case *syntax.AssignStmt:
			why = t.lost(x.Lhs[0], 0)
		case *syntax.FnDecl:
			return ""
		}
		if why != "" {
			return why
		}
	}
	return ""
}

// otherBuiltins are folders with a builtin for programs of other kinds.
var otherBuiltins = regexp.MustCompile(`^vlib/builtin/(js|wasm|\w+_bare)/`)

// unbuilt tells if V leaves out the code at off when it builds for this platform without
// flags. Then it says nothing about what is there.
func (t *retyper) unbuilt(off int) string {
	if otherBuiltins.MatchString(t.c.rel(t.path)) || t.leaves(off, t.s.Config.Target.Usual()) {
		return "a name that is not known in code that V leaves out here: for other platforms or flags"
	}
	return ""
}

// leaves is unbuilt for any platform, with the flags that the code may need if it is not a usual one.
func (t *retyper) leaves(off int, target project.Target) bool {
	file := strings.Replace(filepath.Base(t.path), "_test.", ".", 1)
	if filepath.Ext(file) == ".v" && len(target.Sources([]string{file})) == 0 {
		return true
	}
	path := t.in.Unit.File.PathTo(off)
	for i, n := range path {
		b, ok := n.(*syntax.IfBranch)
		if !ok || !path[i-1].(*syntax.If).Comptime || off < b.Body.Pos() {
			continue
		}
		for _, x := range path[i-1].(*syntax.If).Branches {
			is := project.Yes
			if x.Cond != nil {
				is = condition(x.Cond, target)
			}
			if is == project.Yes && x != b || is == project.No && x == b {
				return true
			}
			if x == b {
				break
			}
		}
	}
	return false
}

// instead reports whether x is what a platform that builds the code at off, unlike the one
// here, has in the place of o.
func (t *retyper) instead(x, o *sema.Object, off int) bool {
	if x == nil || x.Unit == nil || x.Same(o) || x.Name != o.Name || x.Kind != o.Kind || !t.leaves(off, t.s.Config.Target) {
		return false
	}
	for other := range t.s.Config.Target.Others() {
		if other.Fits(filepath.Base(x.Unit.Path)) && !t.leaves(off, other) && (x.Unit.Path != t.path || !t.leaves(x.Span.Pos(), other)) {
			return true
		}
	}
	return false
}

// condition answers the condition of a $if.
func condition(x syntax.Expr, t project.Target) project.Truth {
	not := map[project.Truth]project.Truth{project.Yes: project.No, project.No: project.Yes}
	switch x := x.(type) {
	case *syntax.Ident:
		return t.Flag(x.Name)
	case *syntax.Postfix:
		if id, ok := x.X.(*syntax.Ident); ok {
			return t.Defined(id.Name)
		}
	case *syntax.Paren:
		return condition(x.X, t)
	case *syntax.Unary:
		if is, ok := not[condition(x.X, t)]; ok && x.Op == syntax.Not {
			return is
		}
	case *syntax.Binary:
		a, b := condition(x.X, t), condition(x.Y, t)
		switch {
		case x.Op == syntax.AndAnd && (a == project.No || b == project.No):
			return project.No
		case x.Op == syntax.OrOr && (a == project.Yes || b == project.Yes):
			return project.Yes
		case a == b && (x.Op == syntax.AndAnd || x.Op == syntax.OrOr):
			return a
		}
	}
	return project.Maybe
}

// elsewhere tells if x has name only in files that V does not build.
func (t *retyper) elsewhere(x syntax.Expr, name string) string {
	typ := t.in.TypeOf(x)
	if is, ok := sema.AsType(typ); ok {
		typ = is
	}
	n, ok := sema.Strip(typ).(*sema.Named)
	if !ok {
		return ""
	}
	member := n.Name + "." + sema.Plain(name)
	if hidden, seen := t.in.World.Hidden(n.Pkg), t.in.World.Package(n.Pkg); hidden != nil && t.namesOf(hidden)[member] && (seen == nil || !t.namesOf(seen)[member]) {
		return onlyOthers
	}
	return ""
}

const (
	ofParam = "what a value has whose type is a parameter: T"
	byFlags = "what each flag declares in another way"
	several = "the type of a value that is one of several, which V does not write"
)
const chosen = "a value that $for or $if choose: x.$(name)"
const notThere = "a module that is not there"

const onlyOthers = "a name that only other platforms or flags have"

// lost follows x to the name that nobody knows and tells what is the matter with it.
func (t *retyper) lost(x syntax.Expr, steps int) string {
	if x == nil || steps > 50 {
		return ""
	}
	typ := t.in.TypeOf(x)
	if is, ok := sema.AsType(typ); ok {
		typ = is
	}
	typ = sema.Strip(typ)
	if list, ok := typ.(*sema.Array); ok { // []string has join
		typ = list.Elem
	}
	if _, ok := typ.(*sema.TypeParam); ok {
		return ofParam
	}
	steps++
	switch x := x.(type) {
	case *syntax.Ident:
		u := t.in.UseAt(x.Pos())
		if u == nil || u.Obj == nil {
			return t.absent(sema.Plain(x.Name))
		}
		if u.Obj.Unsure {
			return byFlags
		}
		if len(t.in.Variants(x)) > 1 || typ == nil && (u.Obj.Kind == sema.VarObj || u.Obj.Kind == sema.ParamObj) && t.in.World.TypeOf(u.Obj) != nil {
			return several // x is A || x is B
		}
		if u.Obj.Magic { // it, in the arguments of a method
			for _, n := range slices.Backward(t.in.Unit.File.PathTo(x.Pos())) {
				if call, ok := n.(*syntax.Call); ok && call.Fn.End() < x.Pos() {
					if sel, ok := call.Fn.(*syntax.Selector); ok {
						if why := t.lost(sel.X, steps); why != "" {
							return why
						}
					}
				}
			}
		}
		if in := u.Obj.Unit; in != nil && in != t.in.Unit && (u.Obj.Kind == sema.ConstObj || u.Obj.Kind == sema.FnObj) {
			if other := t.s.Check(in.Path); other != nil {
				return (&retyper{c: t.c, r: t.r, path: in.Path, s: t.s, in: other}).made(u.Obj, steps)
			}
		}
		return t.made(u.Obj, steps)
	case *syntax.Selector:
		if of, ok := x.X.(*syntax.Ident); ok && (of.Name == "C" || of.Name == "JS") {
			if u := t.in.UseAt(x.Sel.Pos()); u == nil || u.Obj == nil {
				return "a name of C or JavaScript that no file declares"
			}
			return ""
		}
		if of, ok := x.X.(*syntax.Ident); ok {
			if u := t.in.UseAt(of.Pos()); u != nil && u.Obj != nil && u.Obj.Kind == sema.ModuleObj {
				if t.in.World.Package(u.Obj.Import) == nil {
					return notThere
				}
				return t.missing(sema.Plain(x.Sel.Name), nil, u.Obj.Import)
			}
		}
		return cmp.Or(t.lost(x.X, steps), t.elsewhere(x.X, x.Sel.Name))
	case *syntax.ComptimeSelector:
		return chosen
	case *syntax.ComptimeCall:
		if (x.Name.Name == "zero" || x.Name.Name == "new") && len(x.Args) > 0 {
			return t.lost(x.Args[0], steps)
		}
	case *syntax.Builtin:
		if x.Kind == syntax.KwDump && len(x.Args) == 1 {
			return t.lost(x.Args[0], steps)
		}
		if x.Kind == syntax.KwTypeOf {
			return "typeof(x) alone, whose type V does not say"
		}
	case *syntax.If:
		for _, b := range x.Branches {
			if why := t.ending(b.Body, steps); why != "" {
				return why
			}
		}
	case *syntax.Match:
		for _, b := range x.Branches {
			if why := t.ending(b.Body, steps); why != "" {
				return why
			}
		}
	case *syntax.Call:
		if why := t.lost(x.Fn, steps); why != "" {
			return why
		}
		if u := t.in.UseAt(x.Fn.End() - 1); u != nil && u.Obj != nil && len(u.Obj.TypeParams()) > 0 {
			for _, a := range x.Args { // they tell what a generic function returns
				if why := t.lost(a.X, steps); why != "" {
					return why
				}
			}
		}
	case *syntax.FnType:
		return t.lost(x.Ret, steps)
	case *syntax.Binary:
		return cmp.Or(t.lost(x.X, steps), t.lost(x.Y, steps))
	case *syntax.MutExpr:
		return t.lost(x.X, steps)
	case *syntax.Unsafe:
		return t.ending(x.Body, steps)
	case *syntax.Index:
		return t.lost(x.X, steps)
	case *syntax.Paren:
		return t.lost(x.X, steps)
	case *syntax.OrExpr:
		return t.lost(x.X, steps)
	case *syntax.Postfix:
		return t.lost(x.X, steps)
	case *syntax.Unary:
		return t.lost(x.X, steps)
	case *syntax.PrefixType:
		return t.lost(x.X, steps)
	case *syntax.ArrayType:
		return t.lost(x.Elem, steps)
	case *syntax.StructLit:
		return t.lost(x.Type, steps)
	}
	return ""
}

// made is lost for what the variable or the constant o of the file was made with.
func (t *retyper) made(o *sema.Object, steps int) string {
	for _, n := range slices.Backward(t.in.Unit.File.PathTo(o.Span.Pos())) {
		switch d := n.(type) {
		case *syntax.DefineStmt:
			for k, v := range d.Vars {
				if v.Name != nil && v.Name.Span == o.Span {
					return t.lost(d.Rhs[min(k, len(d.Rhs)-1)], steps)
				}
			}
			return ""
		case *syntax.Guard:
			return t.lost(d.X, steps)
		case *syntax.ForIn:
			if d.Comptime {
				return chosen
			}
			return t.lost(d.X, steps)
		case *syntax.Param:
			return t.lost(d.Type, steps)
		case *syntax.ConstSpec:
			return t.lost(d.Value, steps)
		case *syntax.FnDecl:
			if o.Kind == sema.FnObj {
				return t.lost(d.Ret, steps)
			}
		}
	}
	return ""
}

// ending is lost for the value that a block gives.
func (t *retyper) ending(b *syntax.Block, steps int) string {
	if b == nil || len(b.Stmts) == 0 {
		return ""
	}
	switch s := b.Stmts[len(b.Stmts)-1].(type) {
	case *syntax.ExprStmt:
		return t.lost(s.X, steps)
	case *syntax.Return:
		for _, x := range s.Results {
			if why := t.lost(x, steps); s.Bare() && why != "" {
				return why
			}
		}
	}
	return ""
}

// absent tells why nothing that the file sees has a name for V here.
func (t *retyper) absent(name string) string {
	if t.news[name] || implied[name] {
		return ""
	}
	dirs := []string{t.in.Pkg.Dir, t.in.World.Builtin.Dir}
	for _, im := range t.in.Unit.Imports {
		dirs = append(dirs, t.in.World.Resolve(t.in.Unit, im.Path))
	}
	return t.missing(name, t.in.Pkg, dirs...)
}

// missing tells why own and the modules in dirs do not have a name for V here: only files that
// it does not build declare it, or none.
func (t *retyper) missing(name string, own *sema.Package, dirs ...string) string {
	seen, hidden := []*sema.Package{own}, []*sema.Package{}
	for _, dir := range dirs {
		seen, hidden = append(seen, t.in.World.Package(dir)), append(hidden, t.in.World.Hidden(dir))
	}
	has := func(p *sema.Package) bool { return p != nil && t.namesOf(p)[name] }
	switch {
	case slices.ContainsFunc(seen, has):
		return ""
	case slices.ContainsFunc(hidden, has):
		return onlyOthers
	}
	return "a name that nothing declares, in code that V does not build"
}

// implied are the names that V gives without a declaration.
var implied = map[string]bool{"it": true, "a": true, "b": true, "err": true, "index": true, "init": true, "len": true, "cap": true}

func (t *retyper) namesOf(p *sema.Package) map[string]bool {
	if names, ok := t.c.names.Load(p); ok {
		return names.(map[string]bool)
	}
	names := map[string]bool{} // name, Type.name
	for _, u := range p.Units {
		for _, name := range topNames(u.File) {
			of, name := name[:strings.LastIndexByte(name, '.')+1], name[strings.LastIndexByte(name, '.')+1:]
			of, _, _ = strings.Cut(strings.TrimLeft(of, "&"), "[")
			names[name], names[strings.TrimSuffix(of, ".")+"."+name] = true, true
		}
		for _, d := range u.File.Decls {
			syntax.Walk(d, func(n syntax.Node) bool {
				if s, ok := n.(*syntax.StructDecl); ok && s.Name != nil {
					for _, f := range s.Fields {
						if f.Name != nil {
							names[sema.Plain(s.Name.Name)+"."+sema.Plain(f.Name.Name)] = true
						}
					}
				}
				_, body := n.(*syntax.FnDecl)
				return !body
			})
		}
	}
	t.c.names.Store(p, names)
	return names
}

// ask completes n when the first letters of it are typed.
func (t *retyper) ask(n usedName, letters int) *ide.Completion {
	off := n.Pos() + letters
	if off == n.End() {
		return ide.Complete(t.s, t.path, off)
	}
	return ide.Complete(t.s.WithEdited(t.s.File(t.path).Edited(off, n.End(), ""), 2), t.path, off)
}

// askAgain is ask without what is known of the file before the edit.
func (t *retyper) askAgain(n usedName, letters int) *ide.Completion {
	src, off := t.in.Unit.File.Src, n.Pos()+letters
	return ide.Complete(t.base.WithOpen(t.path, src[:off]+src[n.End():], 2), t.path, off)
}

// asText writes a list, to compare it.
func asText(list *ide.Completion) string {
	if list == nil {
		return ""
	}
	var b strings.Builder
	fmt.Fprintln(&b, list.Partial, list.Bare, list.Replace)
	for _, it := range list.Items {
		fmt.Fprintln(&b, it.Label, it.Kind, it.Detail, it.Insert, it.Snippet, it.Edits)
	}
	return b.String()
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
	sema.LabelObj: {"label", ide.KindKeyword, "label"},
}

// canBe reports whether a value of type whole, which is an option, a sum type or an interface,
// can be known to have the type typ.
func (t *retyper) canBe(whole, typ sema.Type, depth int) bool {
	name := func(typ sema.Type) string { return strings.TrimLeft(sema.Format(typ, t.in.Pkg), "&") }
	if o, ok := whole.(*sema.Option); ok && says(name(typ), name(o.Elem)) {
		return true
	}
	under := func(typ sema.Type) sema.Type { return sema.Strip(t.in.World.Under(t.in.Pkg, sema.Strip(typ))) }
	is, of := t.in.World.DeclOf(t.in.Pkg, typ), t.in.World.DeclOf(t.in.Pkg, under(whole))
	switch {
	case of == nil || depth == 5:
		return false
	case of.Kind == sema.InterfaceObj: // none is an error, and so is all that embeds Error
		return is == nil || of.Name == "IError" || t.in.World.Implements(t.in.Pkg, is, of)
	}
	return of.Kind == sema.SumObj && slices.ContainsFunc(t.in.World.Variants(of), func(v sema.Type) bool {
		return says(name(typ), name(v)) || says(name(under(typ)), name(under(v))) || t.canBe(v, typ, depth+1)
	})
}

// compare checks that one of the items says what the name is, with its documentation.
func (t *retyper) compare(n usedName, u *sema.Use, found []*ide.Item, stage, what, where string, right, skip map[string]int) {
	k, obj := kinds[u.Obj.Kind], u.Obj
	if i := slices.IndexFunc(found, func(it *ide.Item) bool { return t.instead(it.Object(), obj, n.Pos()) }); i >= 0 {
		right["the declaration that the platform of the code has, and not the one here"]++
		obj = found[i].Object()
	}
	details := []string{k.detail}
	format := func(typ sema.Type) string { return sema.Format(sema.Settled(typ), t.in.Pkg) }
	switch k.detail {
	case "": // both what is declared and what it is known to be here are true
		details = []string{format(t.in.World.TypeOf(obj))}
		if u.Type != nil {
			details = append(details, format(u.Type))
		}
		if sc := t.in.ScopeAt(n.Pos()); sc != nil { // a smart cast holds even where V looks at all of the value
			sc.Visible(n.Pos(), func(o *sema.Object, typ sema.Type) bool {
				if o == u.Obj && t.canBe(t.in.World.TypeOf(o), typ, 0) {
					details = append(details, format(typ))
				}
				return true
			})
		}
	case "-":
		details = []string{""}
	case "module": // with the path to import, if there is one
		for _, im := range t.in.Unit.Imports {
			if im.Name == u.Obj.Name {
				details = append(details, "module "+im.Path)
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
		t.r.bad("kind: "+what, where, "typed: %s, it is %d %s, not %d: %s", stage, found[0].Kind, found[0].Detail, k.item, lineAround(t.in.Unit.File.Src, n.Span))
		return
	}
	if !slices.ContainsFunc(found, func(it *ide.Item) bool {
		return it.Kind == k.item && slices.ContainsFunc(details, func(d string) bool { return says(it.Detail, d) || says(d, it.Detail) })
	}) {
		if !slices.ContainsFunc(details, func(d string) bool { return d != format(nil) }) {
			why := cmp.Or(t.lost(n.Ident, 0), t.unbuilt(n.Pos()))
			if why == "" && len(t.in.Variants(n.Ident)) > 1 {
				why = several
			}
			if why != "" {
				skip[why]++
				return
			}
		}
		if d := u.Obj.Node; stage != "all of the name" && u.Obj.Unit == t.in.Unit && d != nil && d.Pos() <= n.Pos() && n.Pos() < d.End() {
			skip["what has the name inside of its own declaration, which is half written"]++
			return
		}
		t.r.bad("detail: "+what, where, "typed: %s, it is %q, not %q: %s", stage, found[i].Detail, details, lineAround(t.in.Unit.File.Src, n.Span))
		return
	}
	right["kind and detail"]++
	if stage != "all of the name" || u.Obj.Unit == nil || k.item == ide.KindVariable || k.item == ide.KindModule || k.detail == "type parameter" {
		return
	}
	plain := func(doc string) string { return strings.Join(strings.Fields(fence.ReplaceAllString(doc, " ")), " ") }
	doc := plain(docAbove(obj))
	if !slices.ContainsFunc(found, func(it *ide.Item) bool { return doc == "" || plain(it.Doc()) == doc }) {
		t.r.bad("documentation: "+what, where, "it is %q, not %q", found[i].Doc(), doc)
		return
	}
	if doc == "" {
		right["nothing is written above the declaration"]++
	} else {
		right["documentation"]++
	}
}

// says reports whether a detail is the wanted one, or that with types in the place of its
// parameters: []int for []T.
func says(detail, want string) bool {
	if detail == want || detail == "" || !typeLetter.MatchString(want) {
		return detail == want
	}
	return regexp.MustCompile("^" + typeLetter.ReplaceAllString(regexp.QuoteMeta(want), ".+") + "$").MatchString(detail)
}

// fence is what vlupus writes around an example, and some comments too.
var fence = regexp.MustCompile("```(v\\b)?")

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

// lineAround shows the line of a name, which has marks.
func lineAround(src string, sp syntax.Span) string {
	from := strings.LastIndexByte(src[:sp.P], '\n') + 1
	to := len(src)
	if i := strings.IndexByte(src[sp.E:], '\n'); i >= 0 {
		to = sp.End() + i
	}
	from, to = max(from, sp.Pos()-80), min(to, sp.End()+60)
	return strings.TrimSpace(src[from:sp.P] + "«" + sp.Text(src) + "»" + src[sp.E:to])
}
