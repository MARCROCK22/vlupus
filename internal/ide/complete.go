package ide

import (
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"
	"sync/atomic"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// ItemKind is the kind of a completion, with the numbers of the protocol.
type ItemKind int

const (
	KindMethod     ItemKind = 2
	KindFunction   ItemKind = 3
	KindField      ItemKind = 5
	KindVariable   ItemKind = 6
	KindInterface  ItemKind = 8
	KindModule     ItemKind = 9
	KindEnum       ItemKind = 13
	KindKeyword    ItemKind = 14
	KindEnumMember ItemKind = 20
	KindConstant   ItemKind = 21
	KindStruct     ItemKind = 22
	KindType       ItemKind = 25
)

// Item is one completion. Answers share items, which never change.
type Item struct {
	Label  string
	Kind   ItemKind
	Detail string
	Insert string // what to insert instead of Label
	// Snippet is what to insert in an editor that supports them. Only calls have one.
	Snippet string
	// Encoded is where who sends the item can keep the form in which it is sent.
	Encoded atomic.Value
	obj     *sema.Object
}

// Doc returns the documentation of what the item stands for.
func (it *Item) Doc() string { return docOf(it.obj) }

// Choice is an item of an answer.
type Choice struct {
	*Item
	Edits []Edit // changes elsewhere in the file, such as an import
}

// Completion is the answer to what can be written at a place.
type Completion struct {
	Items   []Choice
	Replace syntax.Span // what is typed already
	Partial bool        // there are more items than these
	Bare    bool        // calls are only names here: their parentheses are written, or there is no call
}

// maxItems limits an answer: nobody reads further, and typing asks again.
const maxItems = 120

type completer struct {
	*view
	maker
	query
	src        string
	start, off int // of what is typed
	path       []syntax.Node
	sources    []source
	loose      []loose
	bare       bool
}

var (
	importLine = regexp.MustCompile(`^\s*import\s+([\w.]*)$`)
	importSyms = regexp.MustCompile(`^\s*import\s+([\w.]+)(?:\s+as\s+\w+)?\s*\{([^}]*)$`)
)

// importing tells whether a line, up to the cursor, is that of an import: the path that
// it has so far, and whether what comes next are the symbols to import.
func importing(line string) (path string, symbols, ok bool) {
	if !strings.HasPrefix(strings.TrimLeft(line, " \t\r\f"), "import") {
		return "", false, false
	}
	if m := importLine.FindStringSubmatch(line); m != nil {
		return m[1], false, true
	}
	if m := importSyms.FindStringSubmatch(line); m != nil {
		return m[1], true, true
	}
	return "", false, false
}

// Complete lists what can be written at off.
func Complete(s *cache.Snapshot, path string, off int) *Completion {
	v, off := near(s, path, off)
	if v == nil {
		return nil
	}
	c := gather(v, off)
	if c == nil {
		return nil
	}
	out := collect(&c.query, c.sources, c.loose)
	out.Replace, out.Bare = c.here(syntax.Span{P: int32(c.start), E: int32(c.off)}), c.bare
	return out
}

// gather finds out what kind of name is being written at off, and where to take it from.
func gather(v *view, off int) *completer {
	src := v.in.Unit.File.Src
	off = min(off, len(src))
	start := off
	for start > 0 && isWord(src[start-1]) {
		start--
	}
	c := &completer{
		view: v, maker: maker{v.in.World, v.in.Pkg.Key}, query: newQuery(src[start:off]), src: src, start: start, off: off,
		bare: off < len(src) && src[off] == '(',
	}
	if c.prefix != "" && c.prefix[0] >= '0' && c.prefix[0] <= '9' || c.inComment() {
		return nil
	}
	c.path = v.in.Unit.File.PathTo(off)
	if n := len(c.path); n > 0 {
		if _, inText := c.path[n-1].(*syntax.StringLit); inText {
			return nil
		}
		if l, ok := c.path[n-1].(*syntax.Lit); ok && l.Kind == syntax.Rune {
			return nil
		}
	}
	line := src[strings.LastIndexByte(src[:off], '\n')+1 : off]
	before := byte(0)
	if start > 0 {
		before = src[start-1]
	}
	module, symbols, isImport := importing(line)
	switch {
	case isImport && symbols:
		c.importSymbols(module)
	case isImport:
		c.imports(module)
	case before == '.':
		if start > 1 && src[start-2] == '.' { // a range or ...spread
			c.general()
			break
		}
		c.member(start)
		if len(c.path) > 1 && c.inAttribute(start) {
			c.restrict(func(o *sema.Object) bool { return o != nil && o.HasAttr("attribute") })
		}
	case before == '@':
		if start == 1 || src[start-2] == '\n' { // a function that is apart begins a line
			return nil
		}
		c.offer(pseudo, 0, nil)
	case before == '$' || before == '#':
		return nil
	default:
		if !c.attribute(start) && !c.naming(start) && !c.literalField(start) {
			c.general()
		}
	}
	return c
}

var pseudo = fixed(KindConstant, "string", "FILE", "LINE", "FILE_LINE", "COLUMN", "FN", "METHOD", "MOD", "STRUCT", "LOCATION", "VEXE", "VEXEROOT", "VHASH", "VMODROOT", "VMOD_FILE", "DIR")

func (c *completer) inComment() bool {
	list := c.in.Unit.File.Comments()
	i := sort.Search(len(list), func(i int) bool { return int(list[i].Pos) >= c.off }) - 1
	if i < 0 || c.off > int(list[i].End) {
		return false
	}
	return c.off < int(list[i].End) || strings.HasPrefix(c.src[list[i].Pos:], "//")
}

// offer adds what a shelf has, or what keep chooses of it.
func (c *completer) offer(s *shelf, rank int, keep func(*sema.Object) bool, edits ...Edit) {
	c.sources = append(c.sources, source{s, rank, keep, edits})
}

// add offers one item, which belongs to this place.
func (c *completer) add(it *Item, rank int, edits ...Edit) {
	if score, ok := c.fits(it.Label, strings.ToLower(it.Label)); ok {
		c.loose = append(c.loose, loose{Choice{it, edits}, rank, score})
	}
}

// local offers o, which has type t here.
func (c *completer) local(o *sema.Object, t sema.Type, rank int) {
	if _, ok := c.fits(o.Name, strings.ToLower(o.Name)); ok { // types take long to write
		c.add(c.object(o, t), rank)
	}
}

// restrict leaves out what keep does not want.
func (c *completer) restrict(keep func(*sema.Object) bool) {
	for i := range c.sources {
		s := &c.sources[i]
		if other := s.keep; other != nil {
			s.keep = func(o *sema.Object) bool { return other(o) && keep(o) }
		} else {
			s.keep = keep
		}
	}
	c.loose = slices.DeleteFunc(c.loose, func(l loose) bool { return !keep(l.obj) })
}

// object makes the item of o, which has type t.
func (m maker) object(o *sema.Object, t sema.Type) *Item {
	it := &Item{Label: o.Name, obj: o}
	switch o.Kind {
	case sema.FnObj, sema.MethodObj:
		it.Kind = KindFunction
		if o.Kind == sema.MethodObj {
			it.Kind = KindMethod
		}
		if t == nil {
			t = m.world.TypeOf(o)
		}
	case sema.StructObj:
		it.Kind, it.Detail = KindStruct, "struct"
	case sema.InterfaceObj:
		it.Kind, it.Detail = KindInterface, "interface"
	case sema.EnumObj:
		it.Kind, it.Detail = KindEnum, "enum"
	case sema.SumObj, sema.AliasObj:
		it.Kind, it.Detail = KindType, "type"
	case sema.ConstObj:
		it.Kind = KindConstant
		if t == nil {
			t = m.world.TypeOf(o)
		}
	case sema.EnumValueObj, sema.VariantObj:
		it.Kind = KindEnumMember
		t = nil
	case sema.FieldObj:
		it.Kind = KindField
	case sema.ModuleObj:
		it.Kind, it.Detail = KindModule, "module"
	case sema.TypeParamObj:
		it.Kind = KindType
	default:
		it.Kind = KindVariable
		if t == nil && o.Kind == sema.GlobalObj {
			t = m.world.TypeOf(o)
		}
	}
	m.typed(it, t)
	return it
}

// member makes the item of a field or method.
func (m maker) member(x *sema.Member) *Item {
	if x.Obj != nil && x.Obj.Name == x.Name && !x.Obj.Kind.IsType() {
		return m.object(x.Obj, x.Type)
	}
	it := &Item{Label: x.Name, Kind: KindField, obj: x.Obj} // or an embedded struct
	if x.Obj == nil && x.Method {
		it.Kind = KindMethod
	}
	m.typed(it, x.Type)
	return it
}

// typed fills in the type of an item, and the parentheses of a call.
func (m maker) typed(it *Item, t sema.Type) {
	if t == nil {
		return
	}
	it.Detail = sema.Format(sema.Settled(t), m.from)
	f, ok := t.(*sema.Fn)
	if !ok || f == nil || it.Kind != KindFunction && it.Kind != KindMethod {
		return
	}
	it.Insert, it.Snippet = it.Label+"()", it.Label+"()"
	if len(f.Params) > 0 {
		it.Insert, it.Snippet = it.Label, it.Label+"($1)$0"
	}
}

// after offers the members of t, or what follows its name.
func (c *completer) after(t sema.Type, static bool) {
	ms := c.members(c.in.Pkg, c.in.Unit, t, static)
	c.offer(ms.declared, 0, nil)
	c.offer(ms.provided, 1, nil)
}

// foreign reports whether o belongs to another module.
func (c *completer) foreign(o *sema.Object) bool {
	return o.Pkg != nil && !c.in.Pkg.SameModule(o.Pkg)
}

// member completes what follows a dot at start-1.
func (c *completer) member(start int) {
	for _, n := range slices.Backward(c.in.Unit.File.PathTo(start - 1)) {
		switch n := n.(type) {
		case *syntax.Selector:
			if n.Sel.Pos() == start {
				c.membersOf(n.X)
				return
			}
		case *syntax.EnumVal:
			if n.Name.Pos() == start {
				if t := c.in.TypeOf(n); t != nil {
					c.enum(t)
				}
				return
			}
		case *syntax.Range: // a..b, where the name after a. is not written yet
			if n.Lo != nil && n.Lo.End() == start-1 {
				c.membersOf(n.Lo)
				return
			}
		}
	}
}

func (c *completer) enum(t sema.Type) {
	o := c.in.World.DeclOf(c.in.Pkg, t)
	if o == nil || o.Kind != sema.EnumObj {
		return
	}
	ms := c.members(c.in.Pkg, c.in.Unit, sema.Strip(t), true)
	c.offer(ms.declared, 0, func(o *sema.Object) bool { return o.Kind == sema.EnumValueObj })
}

func (c *completer) membersOf(x syntax.Expr) {
	id, isName := x.(*syntax.Ident)
	if isName {
		if id.Name == "C" {
			c.offer(c.cNames(c.in.Pkg), 0, nil)
			return
		}
		if u := c.in.UseAt(id.Pos()); u != nil && u.Obj != nil && u.Obj.Kind == sema.ModuleObj && u.Span == id.Span {
			c.module(u.Obj.Import)
			return
		}
	}
	t := c.in.TypeOf(x)
	if key, ok := sema.AsModule(t); ok {
		c.module(key)
		return
	}
	if typ, ok := sema.AsType(t); ok {
		c.after(typ, true)
		return
	}
	if t == nil && isName && c.in.UseAt(id.Pos()) == nil {
		c.unimported(id.Name)
		return
	}
	c.after(t, false)
}

func public(o *sema.Object) bool { return o.Pub }

// module lists the public names of a package. edits go with each of them.
func (c *completer) module(key string, edits ...Edit) {
	if p := c.in.World.Package(key); p == nil {
		return
	} else if c.in.Pkg.SameModule(p) {
		c.offer(c.names(p), 0, nil, edits...)
	} else {
		c.offer(c.names(p), 0, public, edits...)
	}
}

// unimported lists what the modules called name offer, importing them on the way.
func (c *completer) unimported(name string) {
	for _, m := range c.s.Modules(filepath.Dir(c.file.Path)) {
		if m.Path == name || strings.HasSuffix(m.Path, "."+name) {
			c.module(m.Dir, importEdit(c.in.Unit.Whole().File, m.Path))
		}
	}
}

// imports completes the path of an import.
func (c *completer) imports(typed string) {
	parent := ""
	if i := strings.LastIndexByte(typed, '.'); i >= 0 {
		parent = typed[:i+1]
	}
	for _, m := range c.s.Modules(filepath.Dir(c.file.Path)) {
		rest, ok := strings.CutPrefix(m.Path, parent)
		if !ok || m.Dir == c.in.Pkg.Dir {
			continue
		}
		name, _, deeper := strings.Cut(rest, ".")
		if deeper && parent == "" && c.prefix != "" { // offer net.http for htt
			c.add(&Item{Label: rest, Kind: KindModule, Detail: "module"}, 1)
		}
		c.add(&Item{Label: name, Kind: KindModule, Detail: "module"}, 0)
	}
}

func (c *completer) importSymbols(path string) {
	if p := c.in.World.Package(c.in.World.Resolve(c.in.Unit, path)); p != nil {
		c.offer(c.names(p), 0, public)
	}
	c.bare = true
}

// knownAttrs are the attributes of V that people write by hand.
var knownAttrs = fixed(KindKeyword, "attribute",
	"_allow_multiple_values", "aligned", "attribute", "autostr", "callconv", "default", "delete", "deprecated", "deprecated_after",
	"direct_array_access", "export", "flag", "generated", "get", "has_globals", "head", "heap", "immutable", "inline", "json", "json_null",
	"live", "manualfree", "markused", "minify", "must_use", "nocopy", "noinit", "noinline", "noreturn", "omitempty", "packed", "params",
	"patch", "post", "primary", "put", "raw", "required", "skip", "soa", "sql", "str", "table", "translated", "trusted", "typedef",
	"unique", "unsafe",
)

// inAttribute reports whether the name at start is that of an attribute, or
// something else inside @[...] that has no completions.
func (c *completer) inAttribute(start int) bool {
	for _, n := range slices.Backward(c.path) {
		switch n := n.(type) {
		case *syntax.Ident, *syntax.Selector:
		case *syntax.StructLit:
			if n.Type == nil || n.Type.End() < start {
				return false
			}
		case *syntax.Attr:
			return true
		default:
			return false
		}
	}
	return false
}

// attribute completes the name of an attribute: those of V, and the structs that
// declare others.
func (c *completer) attribute(start int) bool {
	if !c.inAttribute(start) {
		return false
	}
	before := strings.TrimRight(c.src[:start], " \t")
	if before == "" || !strings.HasSuffix(before, "[") && !strings.HasSuffix(before, ";") {
		return true
	}
	declared := func(p *sema.Package, local bool) (any bool) {
		p.Names(func(o *sema.Object) {
			if o.Kind == sema.StructObj && o.HasAttr("attribute") && (local || o.Pub) {
				any = true
				if local {
					c.local(o, nil, 0)
				}
			}
		})
		return any
	}
	declared(c.in.Pkg, true)
	for _, im := range c.in.Unit.Imports {
		if p := c.in.World.Package(c.in.World.Resolve(c.in.Unit, im.Path)); p != nil && declared(p, false) {
			c.add(&Item{Label: im.Name, Kind: KindModule, Detail: "module " + im.Path}, 1)
		}
	}
	c.offer(knownAttrs, 2, nil)
	return true
}

// naming reports whether a new name is being written, which cannot be guessed.
func (c *completer) naming(start int) bool {
	n := len(c.path)
	if n < 2 {
		return false
	}
	id, ok := c.path[n-1].(*syntax.Ident)
	if !ok || id.Pos() != start {
		return false
	}
	switch p := c.path[n-2].(type) {
	case *syntax.Binding:
		return true
	case *syntax.Param:
		return p.Name == id && p.Type != nil
	case *syntax.Field:
		return p.Name == id
	case *syntax.FnDecl:
		return p.Name == id
	case *syntax.StructDecl:
		return p.Name == id
	case *syntax.EnumDecl:
		return p.Name == id
	case *syntax.InterfaceDecl:
		return p.Name == id
	case *syntax.TypeDecl:
		return p.Name == id
	case *syntax.ConstSpec:
		return p.Name == id
	case *syntax.EnumField, *syntax.ModuleDecl:
		return true
	}
	return false
}

// literalField completes the name of a field in Foo{ ... } or in the options of a
// call. It reports whether nothing else can come here.
func (c *completer) literalField(start int) bool {
	for _, n := range slices.Backward(c.path) {
		switch n := n.(type) {
		case *syntax.Ident, *syntax.BadExpr:
			continue
		case *syntax.Arg:
			if n.Name != nil && !(n.Name.Pos() <= start && c.off <= n.Name.End()) || n.X != nil && n.Name == nil && n.X.Pos() != start {
				return false // writing the value
			}
		case *syntax.StructLit:
			if c.off <= int(n.LBrace) || int(n.LBrace) >= len(c.src) || !c.atEntry(start) {
				return false
			}
			if open, end := c.src[n.LBrace], c.src[n.End()-1]; open != '{' && open != '(' || (end == '}' || end == ')') && c.off >= n.End() {
				return false
			}
			t := c.in.TypeOf(n)
			if t == nil {
				t, _ = sema.AsType(c.in.TypeOf(n.Type))
			}
			fields := c.in.World.Fields(c.in.Pkg, t)
			c.fieldNames(fields, n.Fields, start)
			return len(fields) > 0
		case *syntax.Call:
			if !c.atEntry(start) {
				return false
			}
			ci := c.in.CallAt(c.off)
			if ci == nil || ci.Call != n {
				return false
			}
			c.fieldNames(c.in.World.Fields(c.in.Pkg, c.in.World.OptionsOf(c.in.Pkg, ci.Fn)), n.Args, start)
			return false
		default:
			return false
		}
	}
	return false
}

// atEntry reports whether start is where an entry of a list begins.
func (c *completer) atEntry(start int) bool {
	i := start
	nl := false
	for i > 0 && (c.src[i-1] == ' ' || c.src[i-1] == '\t' || c.src[i-1] == '\r' || c.src[i-1] == '\n') {
		nl = nl || c.src[i-1] == '\n'
		i--
	}
	return nl || i > 0 && (c.src[i-1] == '{' || c.src[i-1] == ',' || c.src[i-1] == '(')
}

func (c *completer) fieldNames(fields []sema.Member, given []*syntax.Arg, start int) {
	have := map[string]bool{}
	for _, a := range given {
		if a.Name != nil && a.Name.Pos() != start {
			have[sema.Plain(a.Name.Name)] = true
		}
	}
	for _, m := range fields {
		if have[m.Name] || m.Obj == nil || !m.Obj.Pub && c.foreign(m.Obj) {
			continue
		}
		it := &Item{Label: m.Name, Kind: KindField, obj: m.Obj}
		c.typed(it, m.Type)
		if c.off == len(c.src) || c.src[c.off] != ':' {
			it.Insert = m.Name + ": "
		}
		c.add(it, 0)
	}
}

var (
	topKeywords = fixed(KindKeyword, "", "fn", "pub", "struct", "enum", "interface", "type", "const", "import", "module", "__global", "union")
	bodyWords   = fixed(KindKeyword, "", "mut", "if", "else", "for", "in", "match", "return", "or", "defer", "unsafe", "lock", "rlock", "select", "spawn", "go",
		"break", "continue", "goto", "assert", "is", "as", "none", "true", "false", "sizeof", "typeof", "isreftype", "dump", "shared", "static", "fn", "struct", "asm", "nil")
	basicTypes = fixed(KindType, "type", sema.BasicNames()...)
)

// general lists every name in scope.
func (c *completer) general() {
	in := c.in
	body := c.inBody()
	if !body && !c.insideDecl() {
		c.offer(topKeywords, 5, nil)
		if !in.Unit.Program && !strings.HasSuffix(in.Unit.Path, ".vsh") {
			return
		}
	}
	types := c.typePosition()
	if !types {
		if sc := in.ScopeAt(c.off); sc != nil {
			sc.Visible(c.off, func(o *sema.Object, t sema.Type) { c.local(o, t, 0) })
		}
	}
	for _, name := range in.TypeParamsAt(c.off) {
		c.add(&Item{Label: name, Kind: KindType, Detail: "type parameter"}, 0)
	}
	pick := func(all bool) func(*sema.Object) bool {
		return func(o *sema.Object) bool {
			return (all || o.Pub) && (!types || o.Kind.IsType()) && !(o.Kind == sema.FnObj && (o.Name == "main" || o.Name == "init"))
		}
	}
	c.offer(c.names(in.Pkg), 1, pick(true))
	for _, im := range in.Unit.Imports {
		c.add(&Item{Label: im.Name, Kind: KindModule, Detail: "module " + im.Path}, 2)
		if len(im.Decl.Syms) > 0 {
			if p := in.World.Package(in.World.Resolve(in.Unit, im.Path)); p != nil {
				for _, s := range im.Decl.Syms {
					if o := p.Lookup(sema.Plain(s.Name)); o != nil && pick(false)(o) {
						c.local(o, nil, 1)
					}
				}
			}
		}
	}
	c.offer(c.names(in.World.Builtin), 3, pick(false))
	c.offer(basicTypes, 4, nil)
	if body && !types {
		c.offer(bodyWords, 5, nil)
	}
	if len(c.prefix) >= 2 {
		for _, m := range c.s.ModulesNamed(filepath.Dir(c.file.Path), c.prefix) {
			name := m.Name()
			if m.Dir == in.Pkg.Dir || slices.ContainsFunc(in.Unit.Imports, func(im sema.Import) bool { return im.Name == name }) {
				continue
			}
			depth := strings.Count(m.Path, ".")
			c.add(&Item{Label: name, Kind: KindModule, Detail: "import " + m.Path}, 6+depth, importEdit(in.Unit.Whole().File, m.Path))
		}
	}
}

// inBody reports whether the place is inside the body of a function.
func (c *completer) inBody() bool {
	return slices.ContainsFunc(c.path, func(n syntax.Node) bool {
		b, ok := n.(*syntax.Block)
		return ok && int(b.P) < c.off && (b.RBrace < 0 || c.off <= int(b.RBrace))
	})
}

// insideDecl reports whether the place belongs to a declaration.
func (c *completer) insideDecl() bool {
	if len(c.path) == 0 {
		return false
	}
	switch d := c.path[0].(type) {
	case *syntax.BadStmt, *syntax.ExprStmt:
		return false
	case *syntax.ConstDecl, *syntax.GlobalDecl:
		return len(c.path) > 2
	default:
		return d.Pos() < c.off-len(c.prefix)
	}
}

// typePosition reports whether only a type can come here.
func (c *completer) typePosition() bool {
	for i := len(c.path) - 1; i > 0; i-- {
		child := c.path[i]
		switch p := c.path[i-1].(type) {
		case *syntax.Field:
			return p.Type == child
		case *syntax.Param:
			return p.Type == child
		case *syntax.FnDecl:
			return p.Ret == child
		case *syntax.FnLit:
			return p.Ret == child
		case *syntax.TypeDecl:
			return p.Name != child
		case *syntax.GlobalSpec:
			return p.Type == child
		case *syntax.StructDecl:
			return p.Name != child
		case *syntax.AsExpr:
			return p.Type == child
		case *syntax.ArrayType:
			return p.Elem == child
		case *syntax.MapType, *syntax.PrefixType, *syntax.ChanType:
			return true
		case *syntax.Binary:
			return (p.Op == syntax.KwIs || p.Op == syntax.NotIs) && p.Y == child
		case *syntax.Block:
			return false
		}
	}
	return false
}
