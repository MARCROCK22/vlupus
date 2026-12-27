package ide

import (
	"cmp"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"vpls/internal/cache"
	"vpls/internal/sema"
	"vpls/internal/syntax"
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

// Item is one completion.
type Item struct {
	Label  string
	Kind   ItemKind
	Detail string
	Insert string // what to insert instead of Label
	// Snippet is what to insert in an editor that supports them.
	Snippet string
	Edits   []Edit // changes elsewhere in the file, such as an import
	rank    int
	score   int
	obj     *sema.Object
}

// Doc returns the documentation of what the item stands for.
func (it *Item) Doc() string { return docOf(it.obj) }

// Completion is the answer to what can be written at a place.
type Completion struct {
	Items   []Item
	Replace syntax.Span // what is typed already
	Partial bool        // there are more items than these
}

// maxItems limits an answer: nobody reads further, and typing asks again.
const maxItems = 120

type completer struct {
	*view
	src    string
	off    int
	prefix string
	path   []syntax.Node
	items  []Item
	seen   map[string]bool
}

var (
	importLine = regexp.MustCompile(`^\s*import\s+([\w.]*)$`)
	importSyms = regexp.MustCompile(`^\s*import\s+([\w.]+)(?:\s+as\s+\w+)?\s*\{([^}]*)$`)
)

// Complete lists what can be written at off.
func Complete(s *cache.Snapshot, path string, off int) *Completion {
	v := open(s, path)
	if v == nil {
		return nil
	}
	src := v.file.Src
	off = min(off, len(src))
	start := off
	for start > 0 && isWord(src[start-1]) {
		start--
	}
	c := &completer{view: v, src: src, off: off, prefix: src[start:off], seen: map[string]bool{}}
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
	switch {
	case importLine.MatchString(line):
		c.imports(importLine.FindStringSubmatch(line)[1])
	case importSyms.MatchString(line):
		c.importSymbols(importSyms.FindStringSubmatch(line)[1])
	case before == '.':
		if start > 1 && src[start-2] == '.' { // a range or ...spread
			c.general()
			break
		}
		c.member(start)
		if len(c.path) > 1 && c.inAttribute(start) {
			c.items = slices.DeleteFunc(c.items, func(it Item) bool { return it.obj == nil || !it.obj.HasAttr("attribute") })
		}
	case before == '@':
		if start > 1 && src[start-2] == '\n' {
			return nil
		}
		for _, name := range pseudo {
			c.add(Item{Label: name, Kind: KindConstant, Detail: "string"})
		}
	case before == '$' || before == '#':
		return nil
	default:
		if !c.attribute(start) && !c.naming(start) && !c.literalField(start) {
			c.general()
		}
	}
	slices.SortStableFunc(c.items, func(a, b Item) int {
		return cmp.Or(a.score-b.score, a.rank-b.rank, strings.Compare(a.Label, b.Label))
	})
	out := &Completion{Items: c.items, Replace: syntax.Span{P: int32(start), E: int32(off)}}
	if len(out.Items) > maxItems {
		out.Items, out.Partial = out.Items[:maxItems], true
	}
	return out
}

var pseudo = []string{"FILE", "LINE", "FILE_LINE", "COLUMN", "FN", "METHOD", "MOD", "STRUCT", "LOCATION", "VEXE", "VEXEROOT", "VHASH", "VMODROOT", "VMOD_FILE", "DIR"}

func (c *completer) inComment() bool {
	for _, cm := range c.in.Unit.File.Comments {
		if int(cm.Pos) < c.off && c.off <= int(cm.End) {
			return c.off < int(cm.End) || strings.HasPrefix(c.src[cm.Pos:], "//")
		}
	}
	return false
}

// match scores how well name fits what was typed, lower being better.
func match(typed, name string) (score int, ok bool) {
	if strings.HasPrefix(name, typed) {
		return 0, true
	}
	t, n := strings.ToLower(typed), strings.ToLower(name)
	switch {
	case strings.HasPrefix(n, t):
		return 1, true
	case strings.Contains(n, "_"+t):
		return 2, true
	case len(t) > 1 && strings.Contains(n, t):
		return 3, true
	case t[0] != n[0]:
		return 0, false
	}
	i := 0
	for j := 0; j < len(n) && i < len(t); j++ {
		if n[j] == t[i] {
			i++
		}
	}
	return 4, i == len(t)
}

func (c *completer) add(it Item) {
	if it.Label == "" || c.seen[it.Label+it.Detail] {
		return
	}
	score, ok := match(c.prefix, it.Label)
	if !ok {
		return
	}
	it.score = score
	c.seen[it.Label+it.Detail] = true
	c.items = append(c.items, it)
}

// object adds a completion for o, which has type t here.
func (c *completer) object(o *sema.Object, t sema.Type, rank int) {
	it := Item{Label: o.Name, rank: rank, obj: o}
	switch o.Kind {
	case sema.FnObj, sema.MethodObj:
		it.Kind = KindFunction
		if o.Kind == sema.MethodObj {
			it.Kind = KindMethod
		}
		if t == nil {
			t = c.in.World.TypeOf(o)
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
			t = c.in.World.TypeOf(o)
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
			t = c.in.World.TypeOf(o)
		}
	}
	c.typed(&it, t)
	c.add(it)
}

// typed fills in the type of a completion, and the parentheses of a call.
func (c *completer) typed(it *Item, t sema.Type) {
	if t == nil {
		return
	}
	it.Detail = c.fmt(sema.Settled(t))
	f, ok := t.(*sema.Fn)
	if !ok || f == nil || it.Kind != KindFunction && it.Kind != KindMethod {
		return
	}
	if c.off < len(c.src) && c.src[c.off] == '(' {
		return
	}
	it.Insert, it.Snippet = it.Label+"()", it.Label+"()"
	if len(f.Params) > 0 {
		it.Insert, it.Snippet = it.Label, it.Label+"($1)$0"
	}
}

func (c *completer) members(ms []sema.Member, rank int) {
	for _, m := range ms {
		if m.Obj != nil {
			if !m.Obj.Pub && c.foreign(m.Obj) && (m.Obj.Owner == nil || m.Obj.Owner.Kind != sema.InterfaceObj) {
				continue
			}
			o := m.Obj
			if o.Name != m.Name || o.Kind.IsType() { // an embedded struct
				it := Item{Label: m.Name, Kind: KindField, rank: rank, obj: o}
				c.typed(&it, m.Type)
				c.add(it)
				continue
			}
			c.object(o, m.Type, rank)
			continue
		}
		it := Item{Label: m.Name, Kind: KindField, rank: rank + 1}
		if m.Method {
			it.Kind = KindMethod
		}
		c.typed(&it, m.Type)
		c.add(it)
	}
}

// foreign reports whether o belongs to another module.
func (c *completer) foreign(o *sema.Object) bool {
	return o.Pkg != nil && !c.in.Pkg.SameModule(o.Pkg)
}

// member completes what follows a dot at start-1.
func (c *completer) member(start int) {
	for i := len(c.path) - 1; i >= 0; i-- {
		switch n := c.path[i].(type) {
		case *syntax.Selector:
			if n.Sel != nil && n.Sel.Pos() == start {
				c.membersOf(n.X)
				return
			}
		case *syntax.EnumVal:
			if n.Name != nil && n.Name.Pos() == start {
				if t := c.in.TypeOf(n); t != nil {
					c.enum(t)
				}
				return
			}
		case *syntax.Block:
			return
		}
	}
}

func (c *completer) enum(t sema.Type) {
	o := c.in.World.DeclOf(c.in.Pkg, t)
	if o == nil || o.Kind != sema.EnumObj {
		return
	}
	for _, m := range c.in.World.Statics(c.in.Pkg, c.in.Unit, sema.Strip(t)) {
		if m.Obj != nil && m.Obj.Kind == sema.EnumValueObj {
			c.object(m.Obj, nil, 0)
		}
	}
}

func (c *completer) membersOf(x syntax.Expr) {
	id, isName := x.(*syntax.Ident)
	if isName {
		if id.Name == "C" {
			c.in.Pkg.CNames(func(o *sema.Object) { c.object(o, nil, 0) })
			return
		}
		if u := c.in.UseAt(id.Pos()); u != nil && u.Obj != nil && u.Obj.Kind == sema.ModuleObj && u.Span == id.Span {
			c.module(u.Obj.Import, nil)
			return
		}
	}
	t := c.in.TypeOf(x)
	if key, ok := sema.AsModule(t); ok {
		c.module(key, nil)
		return
	}
	if typ, ok := sema.AsType(t); ok {
		c.members(c.in.World.Statics(c.in.Pkg, c.in.Unit, typ), 0)
		return
	}
	if t == nil && isName && c.in.UseAt(id.Pos()) == nil {
		c.unimported(id.Name)
		return
	}
	c.members(c.in.World.Members(c.in.Pkg, c.in.Unit, t), 0)
}

// module lists the public names of a package. edits go with each of them.
func (c *completer) module(key string, edits []Edit) {
	p := c.in.World.Package(key)
	if p == nil {
		return
	}
	p.Names(func(o *sema.Object) {
		if o.Pub || c.in.Pkg.SameModule(p) {
			n := len(c.items)
			c.object(o, nil, 0)
			if len(c.items) > n {
				c.items[n].Edits = edits
			}
		}
	})
}

// unimported lists what the modules called name offer, importing them on the way.
func (c *completer) unimported(name string) {
	for _, m := range c.s.Modules(filepath.Dir(c.file.Path)) {
		if m.Path == name || strings.HasSuffix(m.Path, "."+name) {
			c.module(m.Dir, []Edit{c.importEdit(m.Path)})
		}
	}
}

// importEdit adds an import below the others.
func (c *completer) importEdit(path string) Edit {
	f := c.in.Unit.File
	at, text := 0, "import "+path+"\n"
	if n := len(f.Imports); n > 0 {
		at = lineAfter(c.src, f.Imports[n-1].End())
	} else if f.Module != nil {
		at = lineAfter(c.src, f.Module.End())
		text = "\n" + text
	} else {
		text += "\n"
	}
	if at == len(c.src) && at > 0 && c.src[at-1] != '\n' {
		text = "\n" + text
	}
	return Edit{syntax.Span{P: int32(at), E: int32(at)}, text}
}

func lineAfter(src string, off int) int {
	if i := strings.IndexByte(src[off:], '\n'); i >= 0 {
		return off + i + 1
	}
	return len(src)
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
			c.add(Item{Label: rest, Kind: KindModule, Detail: "module", rank: 1})
		}
		c.add(Item{Label: name, Kind: KindModule, Detail: "module"})
	}
}

func (c *completer) importSymbols(path string) {
	if p := c.in.World.Package(c.in.World.Resolve(c.in.Unit, path)); p != nil {
		p.Names(func(o *sema.Object) {
			if o.Pub {
				c.object(o, nil, 0)
			}
		})
		for i := range c.items {
			c.items[i].Insert, c.items[i].Snippet = "", ""
		}
	}
}

// knownAttrs are the attributes of V that people write by hand.
var knownAttrs = []string{
	"_allow_multiple_values", "aligned", "attribute", "autostr", "callconv", "default", "delete", "deprecated", "deprecated_after",
	"direct_array_access", "export", "flag", "generated", "get", "has_globals", "head", "heap", "immutable", "inline", "json", "json_null",
	"live", "manualfree", "markused", "minify", "must_use", "nocopy", "noinit", "noinline", "noreturn", "omitempty", "packed", "params",
	"patch", "post", "primary", "put", "raw", "required", "skip", "soa", "sql", "str", "table", "translated", "trusted", "typedef",
	"unique", "unsafe",
}

// inAttribute reports whether the name at start is that of an attribute, or
// something else inside @[...] that has no completions.
func (c *completer) inAttribute(start int) bool {
	for i := len(c.path) - 1; i >= 0; i-- {
		switch n := c.path[i].(type) {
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
					c.object(o, nil, 0)
				}
			}
		})
		return any
	}
	declared(c.in.Pkg, true)
	for _, im := range c.in.Unit.Imports {
		if p := c.in.World.Package(c.in.World.Resolve(c.in.Unit, im.Path)); p != nil && declared(p, false) {
			c.add(Item{Label: im.Name, Kind: KindModule, Detail: "module " + im.Path, rank: 1})
		}
	}
	for _, name := range knownAttrs {
		c.add(Item{Label: name, Kind: KindKeyword, Detail: "attribute", rank: 2})
	}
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
	for i := len(c.path) - 1; i >= 0; i-- {
		switch n := c.path[i].(type) {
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
			ci := c.in.CallAt(c.off)
			if ci == nil || ci.Call != n || !c.atEntry(start) {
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
		it := Item{Label: m.Name, Kind: KindField, Insert: m.Name + ": ", obj: m.Obj}
		c.typed(&it, m.Type)
		it.Insert = m.Name + ": "
		if c.off < len(c.src) && c.src[c.off] == ':' {
			it.Insert = ""
		}
		c.add(it)
	}
}

var (
	topKeywords = []string{"fn", "pub", "struct", "enum", "interface", "type", "const", "import", "module", "__global", "union"}
	bodyWords   = []string{"mut", "if", "else", "for", "in", "match", "return", "or", "defer", "unsafe", "lock", "rlock", "select", "spawn", "go",
		"break", "continue", "goto", "assert", "is", "as", "none", "true", "false", "sizeof", "typeof", "isreftype", "dump", "shared", "static", "fn", "struct", "asm", "nil"}
)

// general lists every name in scope.
func (c *completer) general() {
	in := c.in
	body := in.InFunction(c.off)
	if !body && !c.insideDecl() {
		for _, k := range topKeywords {
			c.add(Item{Label: k, Kind: KindKeyword, rank: 5})
		}
		if !in.Unit.Program && !strings.HasSuffix(in.Unit.Path, ".vsh") {
			return
		}
	}
	types := c.typePosition()
	if !types {
		if sc := in.ScopeAt(c.off); sc != nil {
			sc.Visible(c.off, func(o *sema.Object, t sema.Type) { c.object(o, t, 0) })
		}
	}
	for _, name := range in.TypeParamsAt(c.off) {
		c.add(Item{Label: name, Kind: KindType, Detail: "type parameter"})
	}
	pick := func(rank int, all bool) func(*sema.Object) {
		return func(o *sema.Object) {
			if (all || o.Pub) && (!types || o.Kind.IsType()) && !(o.Kind == sema.FnObj && (o.Name == "main" || o.Name == "init")) {
				c.object(o, nil, rank)
			}
		}
	}
	in.Pkg.Names(pick(1, true))
	imported := map[string]bool{}
	for _, im := range in.Unit.Imports {
		imported[im.Name] = true
		c.add(Item{Label: im.Name, Kind: KindModule, Detail: "module " + im.Path, rank: 2})
		if len(im.Decl.Syms) > 0 {
			if p := in.World.Package(in.World.Resolve(in.Unit, im.Path)); p != nil {
				for _, s := range im.Decl.Syms {
					if o := p.Lookup(sema.Plain(s.Name)); o != nil {
						pick(1, false)(o)
					}
				}
			}
		}
	}
	in.World.Builtin.Names(pick(3, false))
	for _, name := range sema.BasicNames() {
		c.add(Item{Label: name, Kind: KindType, Detail: "type", rank: 4})
	}
	if body && !types {
		for _, k := range bodyWords {
			c.add(Item{Label: k, Kind: KindKeyword, rank: 5})
		}
	}
	if len(c.prefix) >= 2 {
		for _, m := range c.s.Modules(filepath.Dir(c.file.Path)) {
			name := m.Path[strings.LastIndexByte(m.Path, '.')+1:]
			if !imported[name] && m.Dir != in.Pkg.Dir && strings.HasPrefix(name, c.prefix) {
				depth := strings.Count(m.Path, ".")
				c.add(Item{Label: name, Kind: KindModule, Detail: "import " + m.Path, rank: 6 + depth, Edits: []Edit{c.importEdit(m.Path)}})
			}
		}
	}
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

// SortText orders items the way they are listed.
func (c *Completion) SortText(i int) string {
	s := strconv.Itoa(i)
	return "0000"[min(4, len(s)):] + s
}
