package ide

import (
	"cmp"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"
	"sync/atomic"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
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
	KindSnippet    ItemKind = 15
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
	call    *sema.Fn // what the snippet calls, if it takes something
	by      *maker
}

// Call returns the snippet of a call with a place for each argument, which tells its name and
// its type. It is the usual one for what is no call, or takes nothing.
func (it *Item) Call() string {
	before, ok := strings.CutSuffix(it.Snippet, "($1)$0")
	if it.call == nil || !ok {
		return it.Snippet
	}
	f, d := it.call.Shown(), &draft{}
	d.snippet.WriteString(before)
	d.snippet.WriteString("(")
	n := len(f.Params)
	if o := it.by.world.DeclOf(it.by.from, f.Params[n-1].Type); o != nil && o.HasAttr("params") { // it can be left out
		n--
	}
	for i := range n {
		if i > 0 {
			d.add(", ")
		}
		change := f.Params[i].Prefix()
		d.add(change)
		d.stop(strings.TrimPrefix(f.ParamString(i, it.by.from), change))
	}
	d.add(")")
	return d.snippet.String() + "$0"
}

// Doc returns the documentation of what the item stands for.
func (it *Item) Doc() string { return docOf(it.obj) }

// Object returns what the item stands for, nil if nothing declares it.
func (it *Item) Object() *sema.Object { return it.obj }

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
	fit     [2]uint64   // a bit for each item that gives what is expected at the place
}

// Fits reports whether an item gives what is expected at the place.
func (c *Completion) Fits(i int) bool { return c.fit[i/64]>>(i%64)&1 != 0 }

// maxItems limits an answer: nobody reads further, and typing asks again.
const maxItems = 120

type completer struct {
	*view
	*maker
	query
	src        string
	start, off int // of what is typed
	path       []syntax.Node
	sources    []source
	loose      []loose
	bare       bool
	owner      syntax.Expr // the value whose members are offered
	owns       sema.Type   // its type
	hope       hope
	late       []syntax.Span // where the variables are that get their value from the place
	infers     bool          // V finds out types from the options that are being written
	begins     bool          // a statement begins with what is typed
	matches    int           // how many more variables a match can be offered for
	quoted     bool          // after an @
	// written has the members with the types to show, if they are others than those that are known.
	written []sema.Member
	// dormant returns, for code of another platform or flag than the ones here, the declaration
	// that it has of what one declares, nil if none. It is nil in any other code.
	dormant func(*sema.Object) *sema.Object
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
	v, off := look(s, path, off)
	if v == nil {
		return nil
	}
	v.in = v.in.Near(told(v.in.Unit.File.Src, off))
	c := gather(v, off)
	if c == nil {
		return nil
	}
	out := collect(&c.query, c.sources, c.loose)
	out.Replace, out.Bare = c.here(syntax.Span{P: int32(c.start), E: int32(c.off)}), c.bare
	return out
}

// told returns where the code is that says what the name at off can be: before it, if it is an @
// or a word of the language after a dot, which begin something else.
func told(src string, off int) int {
	if off == 0 || off > len(src) {
		return off
	}
	if src[off-1] == '@' {
		return off - 1
	}
	end := off
	if src[end-1] == '!' {
		end--
	}
	start := end
	for start > 0 && isWord(src[start-1]) {
		start--
	}
	if start > 0 && src[start-1] == '.' && syntax.Reserved(src[start:end]) {
		return start
	}
	return off
}

// gather finds out what kind of name is being written at off, and where to take it from.
func gather(v *view, off int) *completer {
	src := v.in.Unit.File.Src
	off = min(off, len(src))
	start := off
	if off > 0 && src[off-1] == '!' { // items.for!
		start--
	}
	for start > 0 && isWord(src[start-1]) {
		start--
	}
	if start < off && src[off-1] == '!' && (start == off-1 || start == 0 || src[start-1] != '.') {
		start = off
	}
	c := &completer{
		view: v, maker: &maker{v.in.World, v.in.Pkg}, query: newQuery(src[start:off]), src: src, start: start, off: off,
		bare: off < len(src) && src[off] == '(', sources: make([]source, 0, 8), loose: make([]loose, 0, 8), // enough for most
	}
	if c.prefix != "" && c.prefix[0] >= '0' && c.prefix[0] <= '9' || c.inComment() {
		return nil
	}
	c.path = v.in.Unit.File.PathTo(off)
	c.dormant = v.in.Dormant(c.path, off)
	if n := len(c.path); n > 0 {
		if _, inText := c.path[n-1].(*syntax.StringLit); inText {
			return nil
		}
		if l, ok := c.path[n-1].(*syntax.Lit); ok && l.Kind == syntax.Rune {
			return nil
		}
	}
	line := src[strings.LastIndexByte(src[:off], '\n')+1 : off]
	// A word of the language is a name when it has an @ before it.
	from := start
	c.quoted = start > 0 && src[start-1] == '@'
	if c.quoted {
		if from--; from == 0 || src[from-1] == '\n' { // a function that is apart begins a line
			return nil
		}
	}
	before := byte(0)
	if from > 0 {
		before = src[from-1]
	}
	module, symbols, isImport := importing(line)
	if len(c.path) > 0 {
		switch d := c.path[0].(type) {
		case *syntax.FnDecl, *syntax.StructDecl: // a field can have that name
			isImport = isImport && d.Pos() >= start-len(line)
		}
	}
	if len(c.path) > 0 && !isImport {
		if d, ok := c.path[0].(*syntax.ImportDecl); ok { // one that takes several lines
			before := src[d.Pos():start]
			symbols = strings.LastIndexByte(before, '{') > strings.LastIndexByte(before, '}')
			module, isImport = importPath(d), symbols
		}
	}
	switch {
	case isImport && symbols:
		c.importSymbols(module)
	case isImport:
		c.imports(module)
	case before == '.':
		if from > 1 && src[from-2] == '.' { // a range or ...spread
			c.general()
			break
		}
		var path []syntax.Node // to the dot
		if s := c.selected(); s != nil && s.Sel.Pos() == from {
			path = c.path[:len(c.path)-1]
		} else {
			path = c.in.Unit.File.PathTo(from - 1)
		}
		c.member(from, path)
		c.memberFits()
		if c.sql() == nil { // which has no statements of V
			c.postfix(from, path)
		}
		if len(c.path) > 1 && c.inAttribute(from) {
			c.restrict(func(o *sema.Object) bool { return o != nil && o.HasAttr("attribute") })
		}
	case before == '$':
		if from > 1 && src[from-2] == '.' { // x.$name
			c.locals(false)
			c.offer(comptimeCalled, 1, nil)
			break
		}
		c.offer(comptimeWords, 0, nil)
		if c.typePosition() || c.compiled() {
			c.offer(comptimeTypes, 0, nil)
		}
	case before == '#':
		return nil
	default:
		if s := c.selected(); s != nil { // the dot is in another line
			c.membersOf(s.X)
			break
		}
		if !c.attribute(from) && !c.naming(from) && !c.offsetField(from) && !c.literalField(from) {
			c.general()
			if s := c.sql(); s != nil {
				c.sqlNames(s)
			} else {
				c.stored()
			}
		}
	}
	if c.dormant != nil {
		c.restrict(func(o *sema.Object) bool { return o == nil || c.dormant(o) != nil })
		for i := range c.sources {
			c.sources[i].swap = c.there
		}
		for i := range c.loose {
			c.loose[i].Item = c.there(c.loose[i].Item)
		}
	}
	if c.written != nil && c.dormant == nil {
		for i := range c.sources {
			c.sources[i].swap = c.asWritten
		}
		for i := range c.loose {
			c.loose[i].Item = c.asWritten(c.loose[i].Item)
		}
	}
	if c.quoted {
		c.unescape()
		c.offer(pseudo, 0, nil)
	}
	return c
}

var (
	pseudo = fixed(KindConstant, "string", "BACKEND", "BUILD_DATE", "BUILD_TIME", "BUILD_TIMESTAMP", "CCOMPILER", "COLUMN", "DIR", "FILE",
		"FILE_LINE", "FN", "LINE", "LOCATION", "METHOD", "MOD", "OS", "PLATFORM", "STRUCT", "VCURRENTHASH", "VEXE", "VEXEROOT", "VHASH",
		"VMODHASH", "VMODROOT", "VMOD_FILE", "VROOT")
	comptimeWords = fixed(KindKeyword, "", "__offsetof", "compile_error", "compile_notice", "compile_warn", "d", "dbg", "dump", "else", "embed_file",
		"env", "for", "if", "isreftype", "match", "new", "pkgconfig", "res", "sizeof", "tmpl", "typeof", "veb", "zero")
	comptimeCalled = fixed(KindKeyword, "", "method")                  // x.$method(), in a $for over methods
	templates      = fixed(KindFunction, "", "html")                   // of $veb
	compressions   = fixed(KindEnumMember, "", "gzip", "none", "zlib") // of $embed_file
	comptimeTypes  = fixed(KindKeyword, "type", "alias", "array", "array_dynamic", "array_fixed", "enum", "float", "function", "int", "interface",
		"map", "option", "pointer", "shared", "string", "struct", "sumtype", "voidptr")
	// flags are what `$if` can ask without a `?`.
	flags = fixed(KindKeyword, "flag", "aarch64", "amd64", "android", "apk", "arm32", "arm64", "autofree", "big_endian", "bsd", "clang", "cplusplus",
		"darwin", "debug", "dragonfly", "es5", "fast_math", "freebsd", "freestanding", "gcc", "glibc", "gnu", "haiku", "hpux", "i386", "interpreter",
		"ios", "js", "js_browser", "js_freestanding", "js_node", "linux", "little_endian", "loongarch64", "mac", "mach", "macos", "mingw", "msvc",
		"native", "netbsd", "no_backtrace", "no_bounds_checking", "no_main", "no_segfault_handler", "openbsd", "plan9", "posix", "ppc", "ppc64",
		"ppc64le", "prealloc", "prod", "profile", "qnx", "rv32", "rv64", "s390x", "serenity", "solaris", "sparc64", "syscalls", "termux", "test",
		"threads", "tinyc", "unix", "vinix", "wasm32", "wasm32_emscripten", "wasm32_wasi", "windows", "x32", "x64")
	flagTexts = fixed(KindConstant, "string", "c_std") // that only `$if` knows, and compares
	// Of a type, `$for` goes over what the first ones say, and the others tell something.
	parts     = fixed(KindField, "", "attributes", "fields", "methods", "params", "values", "variants")
	typeName  = fixed(KindField, "string", "name")
	typeFacts = fixed(KindField, "int", "element_type", "idx", "indirections", "key_type", "payload_type", "pointee_type", "typ", "unaliased_typ", "value_type")
	typeLists = fixed(KindField, "[]int", "variant_types")
)

var sqlWords = fixed(KindKeyword, "", "all", "as", "asc", "avg", "by", "count", "create", "delete", "desc", "distinct", "drop", "dynamic",
	"except", "exists", "from", "group", "having", "ilike", "inner", "insert", "intersect", "into", "is", "join", "left", "like", "limit",
	"max", "min", "offset", "on", "order", "right", "select", "set", "sum", "table", "union", "update", "upsert", "where", "with")

// sql returns the block of SQL where the place is, or nil.
func (c *completer) sql() *syntax.Sql {
	for _, n := range slices.Backward(c.path) {
		if s, ok := n.(*syntax.Sql); ok && int(s.Body.P) < c.off {
			return s
		}
	}
	return nil
}

// sqlNames offers the words of SQL and the columns that a statement of the block can name.
func (c *completer) sqlNames(s *syntax.Sql) {
	c.offer(sqlWords, 1, nil)
	if c.comparing() { // V only looks for variables there, not for constants nor for other columns
		c.restrict(func(o *sema.Object) bool {
			return o == nil || o.Kind != sema.ConstObj || o.Pkg != nil && o.Pkg != c.in.World.Builtin && !o.Pkg.SameModule(c.in.Pkg)
		})
		c.loose = slices.DeleteFunc(c.loose, func(l loose) bool {
			return l.obj != nil && l.obj.Kind == sema.ConstObj && !strings.Contains(l.Label, ".")
		})
		return
	}
	var at *syntax.SqlStmt // the last that begins before
	for _, x := range s.Stmts {
		if x.Pos() < c.start {
			at = x
		}
	}
	all := s.Stmts
	for at != nil { // and the query inside of it where the place is, in the parentheses or after a union
		i := slices.IndexFunc(at.Inner, func(x *syntax.SqlStmt) bool {
			return x.Pos() < c.start && (x.End() >= c.start || !strings.Contains(c.src[x.End():c.start], ")"))
		})
		if i < 0 {
			break
		}
		all, at = at.Inner, at.Inner[i]
	}
	for _, x := range all {
		if x == at || at != nil && at.Table == nil { // it is not written yet
			for _, t := range append([]syntax.Expr{x.Table}, x.Joined...) {
				c.columns(c.in, t)
			}
		}
	}
}

// comparing reports whether the place is right after a comparison of a query.
func (c *completer) comparing() bool {
	before := strings.TrimRight(c.src[:c.start], " \t\r\n")
	if before == "" {
		return false
	}
	if last := before[len(before)-1]; last == '=' {
		before = before[:len(before)-1]
		return before != "" && strings.IndexByte("=!<>", before[len(before)-1]) >= 0
	} else if last == '<' || last == '>' {
		return true
	}
	from := len(before)
	for from > 0 && isWord(before[from-1]) {
		from--
	}
	return slices.Contains([]string{"in", "like", "ilike"}, before[from:])
}

// stored offers the columns for the conditions that a variable has, { name == x, ... }, which are
// those of the queries that take it.
func (c *completer) stored() {
	i := slices.IndexFunc(c.path, func(n syntax.Node) bool { m, ok := n.(*syntax.MapLit); return ok && m.Orm })
	if i < 1 {
		return
	}
	d, ok := c.path[i-1].(*syntax.DefineStmt)
	all, _ := look(c.s, c.file.Path, c.here(syntax.Span{P: int32(c.off), E: int32(c.off)}).Pos()) // the queries are not near
	if !ok || all == nil {
		return
	}
	k := slices.IndexFunc(d.Rhs, func(x syntax.Expr) bool { return x == c.path[i] })
	syntax.Walk(c.path[0], func(n syntax.Node) bool {
		if s, ok := n.(*syntax.SqlStmt); ok {
			for _, x := range s.Data {
				if u := all.in.UseAt(x.Pos()); u != nil && u.Obj != nil && k < len(d.Vars) && u.Obj.Span.Pos() == d.Vars[k].Name.Pos() {
					c.columns(all.in, s.Table)
				}
			}
		}
		return true
	})
}

// columns offers those of the table that x names.
func (c *completer) columns(in *sema.Info, x syntax.Expr) {
	if s, ok := x.(*syntax.Index); ok { // Row[int]
		x = s.X
	}
	if s, ok := x.(*syntax.Selector); ok {
		x = s.Sel
	}
	if id, ok := x.(*syntax.Ident); ok {
		if u := in.UseAt(id.Pos()); u != nil && u.Obj != nil && u.Obj.Kind.IsType() {
			c.fieldsOf(c.in.World.TypeOf(u.Obj), 0, func(o *sema.Object) bool { return o.Column() != "" })
		}
	}
}

func (c *completer) fieldsOf(t sema.Type, rank int, ok func(*sema.Object) bool) {
	c.offer(c.members(c.in.Pkg, c.in.Unit, t, false).declared, rank, func(o *sema.Object) bool { return o.Kind == sema.FieldObj && ok(o) })
}

// inSQL offers what follows x and a dot in a block of SQL that x would not have elsewhere: the
// columns of a table in User.id, and the fields of the elements in `set name = rows.name`. path
// is that of the selector.
func (c *completer) inSQL(path []syntax.Node, x syntax.Expr) {
	for i, n := range slices.Backward(path) {
		s, ok := n.(*syntax.SqlStmt)
		if !ok {
			continue
		}
		sel, in := path[len(path)-1], path[len(path)-2]
		if b, ok := in.(*syntax.Binary); i == len(path)-2 || ok && b.X == sel {
			c.columns(c.in, x)
		} else if list, ok := c.in.World.Under(c.in.Pkg, c.in.TypeOf(x)).(*sema.Array); ok && s.Verb == "update" {
			c.fieldsOf(list.Elem, 1, func(*sema.Object) bool { return true })
		}
		return
	}
}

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
	c.sources = append(c.sources, source{shelf: s, rank: rank, keep: keep, edits: edits})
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

// escaped reports whether the name of o has an @ before it: V needs it for its words.
func escaped(o *sema.Object) bool { return syntax.Reserved(o.Name) || o.Spelled() != o.Name }

// unescape leaves only the names that are words of the language: the @ is there.
func (c *completer) unescape() {
	var out []loose
	take := func(it *Item, rank int, edits []Edit) {
		x := &Item{Label: it.Label, Kind: it.Kind, Detail: it.Detail, obj: it.obj, call: it.call, by: it.by}
		x.Insert, x.Snippet = strings.TrimPrefix(it.Insert, "@"), strings.TrimPrefix(it.Snippet, "@")
		if score, ok := c.fits(x.Label, x.Label); ok {
			out = append(out, loose{Choice{x, edits}, rank, score})
		}
	}
	for _, s := range c.sources {
		for i := range s.names {
			if s.objs[i] != nil && escaped(s.objs[i]) && (s.keep == nil || s.keep(s.objs[i])) {
				take(s.item(i), s.rank, s.edits)
			}
		}
	}
	for _, l := range c.loose {
		if l.obj != nil && escaped(l.obj) {
			take(l.Item, l.rank, l.Edits)
		}
	}
	c.sources, c.loose = nil, out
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
func (m *maker) object(o *sema.Object, t sema.Type) *Item {
	it := &Item{Label: o.Name, obj: o}
	if name := o.Spelled(); name != o.Name {
		it.Insert = name
	}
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
		if t == nil { // what it is declared with
			t = m.world.TypeOf(o)
		}
	case sema.ModuleObj:
		it.Kind, it.Detail = KindModule, "module"
	case sema.TypeParamObj:
		it.Kind = KindType
	default:
		it.Kind = KindVariable
		if t == nil {
			t = m.world.TypeOf(o)
		}
	}
	m.typed(it, t)
	return it
}

// member makes the item of a field or method.
func (m *maker) member(x *sema.Member) *Item {
	if x.Obj != nil && x.Obj.Name == x.Name && !x.Obj.Kind.IsType() {
		it := m.object(x.Obj, x.Type)
		if x.Quoted {
			it.Insert = "@" + x.Name
		}
		return it
	}
	it := &Item{Label: x.Name, Kind: KindField, obj: x.Obj} // or an embedded struct
	if x.Obj == nil && x.Method {
		it.Kind = KindMethod
	}
	m.typed(it, x.Type)
	return it
}

// typed fills in the type of an item, and the parentheses of a call.
func (m *maker) typed(it *Item, t sema.Type) {
	if t == nil {
		return
	}
	it.Detail = sema.Format(sema.Settled(t), m.from)
	f, ok := t.(*sema.Fn)
	if !ok || f == nil || it.Kind != KindFunction && it.Kind != KindMethod {
		return
	}
	name := cmp.Or(it.Insert, it.Label)
	it.Insert, it.Snippet = name+"()", name+"()"
	if len(f.Params) > 0 {
		it.Insert, it.Snippet = name, name+"($1)$0"
		it.call, it.by = f, m
	}
}

// after offers the members of t, or what follows its name.
func (c *completer) after(t sema.Type, static bool) {
	ms := c.members(c.in.Pkg, c.in.Unit, t, static)
	if c.quoted && !static {
		for _, m := range c.in.World.Quoted(c.in.Pkg, c.in.Unit, t) {
			c.add(c.maker.member(&m), 0)
		}
	} else {
		c.offer(ms.declared, 0, nil)
		c.offer(ms.provided, 1, nil)
	}
	if c.dormant != nil {
		for _, m := range c.in.World.OtherMembers(c.in.Pkg, c.in.Unit, t, static, c.dormant) {
			c.add(c.maker.member(&m), 1)
		}
	}
	c.uncalled(ms.methods, 2, func(o *sema.Object) bool { return true })
}

// uncalled offers functions where they are values: without the parentheses of a call.
func (c *completer) uncalled(s *shelf, rank int, keep func(*sema.Object) bool) {
	for i, o := range s.objs {
		if keep(o) {
			it := s.item(i)
			c.add(&Item{Label: it.Label, Kind: it.Kind, Detail: it.Detail, Insert: o.Spelled(), obj: o}, rank)
		}
	}
}

// selected returns the selector whose name is at the place, nil if there is none.
func (c *completer) selected() *syntax.Selector {
	if n := len(c.path); n > 1 {
		if s, ok := c.path[n-2].(*syntax.Selector); ok && c.path[n-1] == syntax.Node(s.Sel) {
			return s
		}
	}
	return nil
}

// member completes what follows a dot at start-1, to which path leads.
func (c *completer) member(start int, path []syntax.Node) {
	for i, n := range slices.Backward(path) {
		switch n := n.(type) {
		case *syntax.Selector:
			if n.X.End() < start && start <= n.Sel.Pos() { // the name may be that in the next line
				switch in := path[max(0, i-1)].(type) {
				case *syntax.ForIn:
					if in.Comptime {
						c.offer(parts, 0, nil)
					}
				case *syntax.MapLit: // a: 1 and, in the next line, .b
					if strings.Contains(c.src[n.X.End():start], "\n") {
						c.enum(c.in.TypeOf(in.Keys[0]))
					}
				}
				c.membersOf(n.X)
				c.inSQL(path[:i+1], n.X)
				return
			}
		case *syntax.EnumVal:
			if n.Pos() < start && start <= n.Name.Pos() {
				if call, ok := path[max(0, i-1)].(*syntax.ComptimeCall); ok && call.Name.Name == "embed_file" {
					c.offer(compressions, 0, nil)
				} else if t := c.in.TypeOf(n); t != nil {
					c.enum(t)
				}
				return
			}
		case *syntax.Range: // a..b, where the name after a. is not written yet
			for _, x := range []syntax.Expr{n.Lo, n.Hi} {
				if x != nil && x.End() == start-1 {
					c.membersOf(lastOperand(x))
					return
				}
			}
		}
	}
}

// lastOperand returns what a dot written after x belongs to.
func lastOperand(x syntax.Expr) syntax.Expr {
	for {
		switch y := x.(type) {
		case *syntax.Binary:
			x = y.Y
		case *syntax.Unary:
			x = y.X
		case *syntax.Range:
			if y.Hi == nil {
				return x
			}
			x = y.Hi
		default:
			return x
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
		if id.Name == "C" || id.Name == "JS" || id.Name == "WASM" || id.Name == "WASI" {
			c.foreignNames(id.Name)
			return
		}
		value := false
		if u := c.in.UseAt(id.Pos()); u != nil && u.Obj != nil && u.Span == id.Span {
			if u.Obj.Kind == sema.ModuleObj {
				if u.Obj.Import == c.in.Pkg.Key {
					c.itself()
				} else {
					c.module(u.Obj.Import)
				}
				return
			}
			value = u.Obj.Pkg == nil || u.Obj.Kind == sema.ConstObj || u.Obj.Kind == sema.GlobalObj
			if u.Obj.Kind == sema.ConstObj && id.Name == c.in.Unit.Module { // the other constants come before its fields
				isConst := func(o *sema.Object) bool { return o != nil && o.Kind == sema.ConstObj }
				c.offer(c.names(c.in.Pkg), 0, isConst)
				defer c.restrict(func(o *sema.Object) bool { return o == nil || isConst(o) || !isConst(c.in.Pkg.Lookup(o.Name)) })
			}
		}
		if id.Name == c.in.Unit.Module && !value {
			c.itself()
		}
	}
	if call, ok := x.(*syntax.ComptimeCall); ok && call.Name.Name == "veb" {
		c.offer(templates, 0, nil)
		return
	}
	t := c.in.TypeOf(x)
	c.owner, c.owns = x, t
	if w := c.in.WrittenType(x); w != nil {
		c.owns = said(w, t)
		c.written = c.in.World.Members(c.in.Pkg, c.in.Unit, w)
	}
	if list, ok := x.(*syntax.ArrayLit); ok { // no other array has it
		if of, ok := t.(*sema.Array); ok {
			it := &Item{Label: "to_fixed_size", Kind: KindMethod}
			c.typed(it, &sema.Fn{Ret: &sema.Fixed{Elem: sema.Settled(of.Elem), Len: int64(len(list.Elems))}})
			c.add(it, 1)
		}
	}
	if key, ok := sema.AsModule(t); ok {
		c.module(key)
		return
	}
	if _, whole := x.(*syntax.Builtin); (t == nil || whole) && reflected(x) { // typeof(y) alone is a text
		c.facts()
		return
	}
	if typ, ok := sema.AsType(t); ok {
		if _, generic := typ.(*sema.TypeParam); generic {
			c.facts()
		}
		c.after(typ, true)
		return
	}
	if isName && c.valued(id) { // V does not know its type yet, but takes any field
		defer c.restrict(func(o *sema.Object) bool { return o != nil && o.Kind == sema.FieldObj })
	}
	if t == nil && isName && c.in.UseAt(id.Pos()) == nil {
		c.moduleNamed(id.Name)
		return
	}
	if sum := c.typeNamed(x); t == nil && sum != nil { // x is Shape.Circle
		c.after(sum, true)
		c.restrict(func(o *sema.Object) bool { return o != nil && o.Kind == sema.VariantObj })
		return
	}
	if t == nil {
		if list := c.in.Variants(x); len(list) > 0 {
			c.common(list)
		} else {
			t = c.declared(x) // what is known here says nothing
		}
	}
	if of, ok := c.declared(x).(*sema.TypeParam); ok && slices.Contains(c.in.TypeParamsAt(c.off), of.Name) {
		// $if T is Shape: it is still another type, which may be no interface
		if n, ok := sema.Strip(t).(*sema.Named); ok && c.isInterface(n) {
			c.offer(c.members(c.in.Pkg, c.in.Unit, t, false).declared, 0, nil)
			t = of
		}
	}
	var limit sema.Type
	if p, ok := sema.Strip(t).(*sema.TypeParam); ok && len(c.sources) == 0 {
		limit = c.limit(p)
	}
	if limit != nil {
		c.limited(limit)
	} else {
		c.after(t, false)
	}
	if c.bare { // anybody can call a function that is private in a field
		for _, m := range c.in.World.Fields(c.in.Pkg, t) {
			if f, ok := m.Type.(*sema.Fn); ok && f != nil && m.Obj != nil && !c.in.Unit.Sees(c.in.World, c.in.Pkg, t, m.Obj) {
				c.add(c.maker.member(&m), 1)
			}
		}
	}
	switch x.(type) {
	case *syntax.Call, *syntax.Index: // no smart cast says which of its types it has
		c.offer(c.rare(c.in.Pkg, c.in.Unit, t), 1, nil)
	}
	if isName && c.reflects(id, t) {
		for _, m := range c.in.World.Fields(c.in.Pkg, t) {
			c.add(c.maker.member(&m), 0)
		}
	}
	if was := c.wider(x); was != nil {
		c.offer(c.members(c.in.Pkg, c.in.Unit, was, false).declared, 1, func(o *sema.Object) bool { return o.Kind == sema.MethodObj })
	}
}

func (c *completer) isInterface(n *sema.Named) bool {
	o := c.in.World.DeclOf(c.in.Pkg, n)
	return o != nil && o.Kind == sema.InterfaceObj
}

// valued reports whether id names the constant whose value is being written.
func (c *completer) valued(id *syntax.Ident) bool {
	u := c.in.UseAt(id.Pos())
	return u != nil && u.Obj != nil && u.Obj.Kind == sema.ConstObj && slices.ContainsFunc(c.path, func(n syntax.Node) bool {
		s, ok := n.(*syntax.ConstSpec)
		return ok && s.Name.Span == u.Obj.Span && u.Obj.Unit.Path == c.in.Unit.Path
	})
}

// typeNamed returns the type that x names where only a type can come, nil if it is another
// thing.
func (c *completer) typeNamed(x syntax.Expr) sema.Type {
	if i, ok := x.(*syntax.Index); ok {
		x = i.X
	}
	at := x.Pos()
	if sel, ok := x.(*syntax.Selector); ok {
		at = sel.Sel.Pos()
	}
	if u := c.in.UseAt(at); u != nil && u.Obj != nil && u.Obj.Kind.IsType() {
		return c.in.World.TypeOf(u.Obj)
	}
	return nil
}

// reflects reports whether the variable id stands for an attribute, which `$if` knows to be
// of type t: all of its fields can be read.
func (c *completer) reflects(id *syntax.Ident, t sema.Type) bool {
	u := c.in.UseAt(id.Pos())
	if u == nil || u.Obj == nil || u.Obj.Kind != sema.VarObj {
		return false
	}
	was := c.in.World.DeclOf(c.in.Pkg, u.Obj.Type)
	return was != nil && was.Pkg == c.in.World.Builtin && was.Name == "VAttribute" && was != c.in.World.DeclOf(c.in.Pkg, t)
}

// common offers what all of some types have.
func (c *completer) common(types []sema.Type) {
	if len(types) == 0 {
		return
	}
	have := map[string]int{} // how many of the first ones have each name
	for i, t := range types {
		for _, m := range c.in.World.Members(c.in.Pkg, c.in.Unit, t) {
			if have[m.Name] == i {
				have[m.Name]++
			}
		}
	}
	c.after(types[len(types)-1], false)
	c.restrict(func(o *sema.Object) bool { return o != nil && have[o.Name] == len(types) })
}

// reflected reports whether x tells about a type: typeof(y), or typeof(y).key_type.
func reflected(x syntax.Expr) bool {
	for {
		switch y := x.(type) {
		case *syntax.Builtin:
			return y.Kind == syntax.KwTypeOf
		case *syntax.Selector:
			x = y.X
		default:
			return false
		}
	}
}

func (c *completer) facts() {
	c.offer(typeName, 0, nil)
	c.offer(typeFacts, 0, nil)
	c.offer(typeLists, 0, nil)
}

// limited offers what a value of a type parameter has because of its constraint.
func (c *completer) limited(limit sema.Type) {
	if types := c.in.World.Allowed(c.in.Pkg, limit); len(types) > 0 {
		c.common(types)
		for _, m := range c.in.World.Members(c.in.Pkg, c.in.Unit, types[len(types)-1]) {
			// The compiler gives it to nearly all.
			if m.Name == "str" && m.Obj == nil && !slices.ContainsFunc(c.loose, func(l loose) bool { return l.Label == "str" }) {
				c.add(c.maker.member(&m), 1)
			}
		}
		return
	}
	c.after(limit, false)
	if o := c.in.World.DeclOf(c.in.Pkg, limit); o != nil && o.Kind == sema.InterfaceObj {
		asked := map[string]bool{}
		for _, m := range c.in.World.Demands(c.in.Pkg, o) {
			asked[m.Name] = true
		}
		c.restrict(func(o *sema.Object) bool { return o != nil && asked[o.Name] })
	}
}

// limit returns the constraint of the type parameter p, nil if it can be anything.
func (c *completer) limit(p *sema.TypeParam) sema.Type {
	if len(c.path) == 0 {
		return nil
	}
	if d, ok := c.path[0].(*syntax.FnDecl); ok {
		for _, id := range sema.ParamsOf(d) {
			if u := c.in.UseAt(id.Pos()); id.Name == p.Name && u != nil && u.Obj != nil && u.Obj.Type != nil {
				return u.Obj.Type
			}
		}
	}
	return nil
}

// wider returns the sum type of a value that is known to have one of its variants here:
// the methods of both can be called.
func (c *completer) wider(x syntax.Expr) sema.Type {
	was := c.declared(x)
	if o := c.in.World.DeclOf(c.in.Pkg, was); o == nil || o.Kind != sema.SumObj {
		return nil
	}
	return was
}

// declared returns the type that x, a name, has without what is known of it at the place.
func (c *completer) declared(x syntax.Expr) sema.Type {
	at := x.Pos()
	switch x := x.(type) {
	case *syntax.Ident:
	case *syntax.Selector:
		at = x.Sel.Pos()
	default:
		return nil
	}
	u := c.in.UseAt(at)
	if u == nil || u.Obj == nil {
		return nil
	}
	return c.in.World.TypeOf(c.in.Written(u).Obj)
}

// foreignNames offers what is declared of C or of JavaScript here, in the modules that are
// imported and in builtin.
func (c *completer) foreignNames(lang string) {
	keep := func(o *sema.Object) bool { return o.Lang == lang }
	c.offer(c.cNames(c.in.Pkg), 0, keep)
	for _, p := range c.others(c.in.Pkg) {
		c.offer(c.cNames(p), 1, keep)
	}
	for _, im := range c.in.Unit.Imports {
		if p := c.in.World.Package(c.in.World.Resolve(c.in.Unit, im.Path)); p != nil {
			c.offer(c.cNames(p), 1, keep)
		}
	}
	c.offer(c.cNames(c.in.World.Builtin), 2, keep)
	c.offer(c.reached(), 3, keep)
}

// others returns p for every platform and flag, if the code is for another one than those here.
func (c *completer) others(p *sema.Package) []*sema.Package {
	if c.dormant == nil {
		return nil
	}
	return c.in.World.ForAll(p)
}

// lacks reports whether p does not have what is called like o for the code here.
func (c *completer) lacks(p *sema.Package, o *sema.Object) bool {
	own := p.Lookup(o.Name)
	return own == nil || c.dormant(own) == nil
}

// there returns the item of the declaration that the code has of what it stands for.
func (c *completer) there(it *Item) *Item {
	if it.obj == nil {
		return it
	}
	o := c.dormant(it.obj)
	if o == nil || o == it.obj {
		return it
	}
	x := c.object(o, nil)
	if it.Snippet == "" { // it is not called here
		x.Insert, x.Snippet = it.Insert, ""
	}
	return x
}

// asWritten returns the item of a member with the type to show.
func (c *completer) asWritten(it *Item) *Item {
	for _, m := range c.written {
		if m.Name == it.Label && m.Method == (it.Kind == KindMethod) && m.Type != nil {
			x := &Item{Label: it.Label, Kind: it.Kind, Detail: sema.Format(m.Type, c.in.Pkg), Insert: it.Insert, Snippet: it.Snippet, obj: it.obj}
			if f, ok := m.Type.(*sema.Fn); ok && it.call != nil {
				x.call, x.by = f, it.by
			}
			return x
		}
	}
	return it
}

func public(o *sema.Object) bool { return o.Pub }

// module lists the names of a package that can be used here: a test sees all of them, and
// everybody can write a type that is private where one is asked for. edits go with each.
func (c *completer) module(key string, edits ...Edit) {
	p := c.in.World.Package(key)
	if p == nil {
		return
	}
	own, test, only := c.in.Pkg.SameModule(p), project.IsTest(filepath.Base(c.in.Unit.Path)), c.typePosition()
	keep := func(o *sema.Object) bool {
		return (o.Pub || own || test && !o.Unsure) && (!only || o.Kind.IsType())
	}
	c.offer(c.names(p), 0, keep, edits...)
	if only || c.matching() {
		c.offer(c.names(p), 1, func(o *sema.Object) bool { return o.Kind.IsType() && !keep(o) }, edits...)
	}
	for _, q := range c.others(p) {
		c.offer(c.names(q), 1, func(o *sema.Object) bool {
			return c.lacks(p, o) && (o.Pub || own || test) && (!only || o.Kind.IsType())
		}, edits...)
	}
}

// itself lists what a file can say after the name of its own module. Of main V only knows the
// constants there, and the types and the functions as values if the file says that it is main.
// In a test the function main is the one with that name.
func (c *completer) itself() {
	if c.in.Unit.Module != "main" {
		c.module(c.in.Pkg.Key)
		return
	}
	names, said, types := c.names(c.in.Pkg), c.in.Unit.Whole().File.Module != nil, c.typePosition()
	c.offer(names, 0, func(o *sema.Object) bool { return o.Kind == sema.ConstObj && !types || said && o.Kind.IsType() })
	if said && !types && !(project.IsTest(filepath.Base(c.in.Unit.Path)) && c.in.Pkg.Function("main") != nil) {
		c.uncalled(names, 1, func(o *sema.Object) bool { return o.Kind == sema.FnObj && !c.reserved(o) })
	}
}

// moduleNamed lists what the module called name offers. If the file does not import it, all
// of those with that name do, importing them on the way.
func (c *completer) moduleNamed(name string) {
	for _, im := range c.in.Unit.Imports {
		if im.Name == name {
			c.module(c.in.World.Resolve(c.in.Unit, im.Path))
			return
		}
	}
	for _, m := range c.s.Modules(filepath.Dir(c.file.Path)) {
		if (m.Path == name || strings.HasSuffix(m.Path, "."+name)) && !c.out(m) {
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
	dir := filepath.Dir(c.file.Path)
	for _, m := range c.s.Modules(dir) {
		rest, ok := strings.CutPrefix(m.Path, parent)
		if !ok || c.out(m) {
			continue
		}
		name, _, deeper := strings.Cut(rest, ".")
		if deeper && parent == "" && c.prefix != "" { // offer net.http for htt
			c.add(&Item{Label: rest, Kind: KindModule, Detail: "module"}, 1)
		}
		c.add(&Item{Label: name, Kind: KindModule, Detail: "module"}, 0)
	}
	if p := c.in.World.Package(dir); parent == "" && p != nil && p.Name != c.in.Unit.Module && p.Name != "main" { // that of the folder of a program
		c.add(&Item{Label: p.Name, Kind: KindModule, Detail: "module"}, 0)
	}
	cfg := c.s.Config
	cfg.Target = c.in.World.Target
	r := &project.Resolver{Config: cfg, FS: c.s}
	for _, m := range r.Folders(dir, parent) {
		if !c.own(m) || len(r.Folders(dir, m.Path+".")) > 0 { // a module can import what is below it
			c.add(&Item{Label: m.Name(), Kind: KindModule, Detail: "module"}, 1)
		}
	}
}

// importSymbols completes the names in braces after the path of an import. V takes functions
// and types there, once.
func (c *completer) importSymbols(path string) {
	var have []*syntax.Ident
	for _, im := range c.in.Unit.Imports { // V does not take a name of another one either
		have = append(have, im.Decl.Syms...)
	}
	c.module(c.in.World.Resolve(c.in.Unit, path))
	c.restrict(func(o *sema.Object) bool {
		return o != nil && (o.Kind == sema.FnObj || o.Kind.IsType()) && !slices.ContainsFunc(have, func(id *syntax.Ident) bool {
			return (c.start < id.Pos() || id.End() < c.start) && sema.Plain(id.Name) == o.Name
		})
	})
	c.bare = true
}

// knownAttrs are the attributes that V knows.
var knownAttrs = fixed(KindKeyword, "attribute",
	"_allow_multiple_values", "_constructor", "_destructor", "_linker_section", "_naked", "_pack", "_packed", "alias", "aligned", "application",
	"assert_continues", "attribute", "autostr", "c", "c_anon", "c_extern", "callconv", "cbor", "cbor_rename_all", "cinit", "cold", "comment", "comptime",
	"connect", "console", "context_specific", "default", "delete", "deprecated", "deprecated_after", "description", "direct_array_access", "doc", "email",
	"env", "example", "explicit", "export", "fkey", "flag", "footer", "freed", "generated", "generic", "get", "has_default", "has_globals", "head",
	"heap", "host", "if", "ignore", "ignore_overflow", "immutable", "implicit", "index", "inline", "inner", "json", "json_as_number", "json_null", "keep_args_alive",
	"live", "long", "manualfree", "markused", "max", "min", "minify", "must_use", "name", "noalloc", "nocopy", "noinit", "noinline", "noreturn",
	"omitempty", "only", "optional", "options", "packed", "params", "patch", "post", "primary", "private", "put", "raw", "references", "repeats",
	"required", "serial", "serialize", "short", "skip", "soa", "spawn_stack", "sql", "sql_insert_only", "sql_select", "sql_type", "str",
	"strict_map_index", "sumtype_to", "table", "tail", "toml", "trace", "translated", "trusted", "typedef", "union", "unique", "unique_key", "unsafe",
	"unscoped", "version", "wasm_import_namespace", "weak", "xdoc",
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
			return start > int(n.P) || start < len(c.src) && c.src[start] != '@' // or it is before all of it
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
	before := c.src[:start]
	before = strings.TrimSpace(before[strings.LastIndexAny(before, "[;")+1:])
	if word, _, _ := strings.Cut(before, " "); word == "if" { // @[if debug]
		c.offer(flags, 0, nil)
	}
	if before != "" {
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
		if f, ok := c.path[max(0, n-3)].(*syntax.FnLit); ok && (f.Body == nil || start < f.Body.Pos()) { // fn [captured] ()
			if sc := c.outside(f); sc != nil {
				sc.Visible(f.Pos(), func(o *sema.Object, t sema.Type) bool { c.local(o, t, 0); return true })
			}
		}
		return true
	case *syntax.Branch:
		c.labels(p.Kind == syntax.KwGoto)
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

// labels offers those that break and continue can name here, or goto.
func (c *completer) labels(all bool) {
	add := func(id *syntax.Ident) {
		if id != nil {
			c.add(&Item{Label: id.Name, Kind: KindKeyword, Detail: "label"}, 0)
		}
	}
	label := func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.LabelStmt:
			add(n.Name)
		case *syntax.For:
			add(n.Label)
		case *syntax.ForIn:
			add(n.Label)
		}
		return true
	}
	if all {
		syntax.Walk(c.path[0], label)
		return
	}
	for _, n := range c.path {
		label(n)
	}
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
			t := c.typeOf(n)
			fields := c.in.World.Fields(c.in.Pkg, t)
			// The values can also come without names, in the order of the fields. Those of an
			// attribute are literals.
			isAttr := slices.ContainsFunc(c.path, func(n syntax.Node) bool { _, ok := n.(*syntax.Attr); return ok })
			named := c.fieldNames(t, fields, n.Fields, start, false, isAttr)
			return len(fields) > 0 && (named || fields[0].Obj == nil || isAttr)
		case *syntax.Call:
			if !c.atEntry(start) {
				return false
			}
			ci := c.in.WrittenCall(c.off)
			if ci == nil || ci.Call != n {
				return false
			}
			c.infers = generic(c.in.World, ci.Obj)
			pos := c.before(n.Args, start)
			f, last := *ci.Fn.Shown(), pos
			for last < len(f.Params)-1 && c.optional(f.Params[last].Type) {
				last++
			}
			f.Params = f.Params[:min(len(f.Params), last+1)] // V takes no options before the others are given
			t := c.in.World.OptionsOf(c.in.Pkg, &f, pos)
			o := c.in.World.DeclOf(c.in.Pkg, t)
			named := c.fieldNames(t, c.in.World.Fields(c.in.Pkg, t), n.Args, start, true, o != nil && o.Name == "struct")
			return named && t != nil && !ci.Fn.Variadic && pos == len(ci.Fn.Params)-1 // there is no other argument
		default:
			return false
		}
	}
	return false
}

// optional reports whether an argument of type t can be left out.
func (c *completer) optional(t sema.Type) bool {
	_, ok := c.in.World.Under(c.in.Pkg, t).(*sema.Option)
	return ok
}

// before counts the arguments before the one at start. Those with a name that are together
// are one, to which it may belong.
func (c *completer) before(args []*syntax.Arg, start int) (n int) {
	named := false
	for _, a := range args {
		if a.End() >= start && a.Pos() <= start {
			break
		}
		if a.Name == nil && named {
			n++
		}
		if named = a.Name != nil; !named {
			n++
		}
	}
	return n
}

// offsetField completes the field in __offsetof(T, field).
func (c *completer) offsetField(start int) bool {
	for _, n := range slices.Backward(c.path) {
		if b, ok := n.(*syntax.Builtin); ok && b.Kind == syntax.KwOffsetOf && len(b.Args) == 2 && b.Args[1].Pos() == start {
			if t, ok := sema.AsType(c.in.TypeOf(b.Args[0])); ok {
				c.after(t, false)
				c.restrict(func(o *sema.Object) bool { return o != nil && o.Kind == sema.FieldObj })
			}
			return true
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

// colon reports whether the name at the place has a colon after it already.
func (c *completer) colon() bool {
	i := c.off
	for i < len(c.src) && isWord(c.src[i]) {
		i++
	}
	rest := strings.TrimLeft(c.src[i:], " \t")
	return strings.HasPrefix(rest, ":") && !strings.HasPrefix(rest, ":=")
}

// fieldNames offers the fields of t that are not given yet, and also the private ones where
// V does not mind: if all is true, or in an unsafe block. It reports whether some are given.
func (c *completer) fieldNames(t sema.Type, fields []sema.Member, given []*syntax.Arg, start int, call, all bool) (named bool) {
	have := map[string]bool{}
	for _, a := range given {
		if a.Name != nil && a.Name.Pos() != start {
			have[sema.Plain(a.Name.Name)] = true
		}
		named = named || a.Spread
	}
	named = named || len(have) > 0
	all = all || slices.ContainsFunc(c.path, func(n syntax.Node) bool { _, ok := n.(*syntax.Unsafe); return ok })
	rank := toSet
	if o := c.in.World.DeclOf(c.in.Pkg, t); call && !named && o != nil && !o.HasAttr("params") { // it may come as a value too
		rank = 0
	}
	c.settable(t, fields, have, all, rank, 0)
	if c.quoted {
		for _, m := range c.in.World.Quoted(c.in.Pkg, c.in.Unit, t) {
			for i, l := range c.loose {
				if !m.Method && l.Kind == KindField && l.Label == m.Name && l.obj != m.Obj {
					it := &Item{Label: l.Label, Kind: l.Kind, obj: m.Obj}
					c.typed(it, m.Type)
					c.loose[i].Choice = Choice{it, c.give(it, literalName(m), m.Type, c.colon())}
				}
			}
		}
	}
	return named
}

// settable offers the fields of t that a literal can set, but for those in have. Those of an
// embedded struct are among them.
func (c *completer) settable(t sema.Type, fields []sema.Member, have map[string]bool, all bool, rank, depth int) {
	colon := c.colon()
	for _, m := range fields {
		if have[m.Name] {
			continue
		}
		have[m.Name] = true // of an embedded struct too, although this one is private
		if m.Obj == nil || all || c.in.Unit.Sets(c.in.World, c.in.Pkg, t, m.Obj) {
			if _, ok := c.fits(m.Name, strings.ToLower(m.Name)); ok { // values take long to write
				it := &Item{Label: m.Name, Kind: KindField, obj: m.Obj}
				c.typed(it, m.Type)
				c.add(it, rank, c.give(it, literalName(m), m.Type, colon)...)
			}
		}
		if m.Obj != nil && m.Obj.Kind.IsType() && depth < 8 { // embedded, maybe with another name
			c.settable(m.Type, c.in.World.Fields(c.in.Pkg, m.Type), have, all, rank, depth+1)
		}
	}
}

// give makes the item of a field write its name, and what a value of its type looks like. It
// returns the changes that go with it.
func (c *completer) give(it *Item, name string, t sema.Type, colon bool) []Edit {
	if it.Insert = name; colon {
		return nil
	}
	it.Insert += ": "
	d, p := &draft{}, c.pen(c.off)
	d.add(it.Insert)
	if !p.value(d, t) {
		return nil
	}
	if value := d.plain.String()[len(it.Insert):]; c.infers && (value == "[]" || value == "{}") {
		return nil
	}
	d.into(it)
	return p.edits()
}

var (
	topKeywords = fixed(KindKeyword, "", "fn", "pub", "struct", "enum", "interface", "type", "const", "import", "module", "__global", "union")
	bodyWords   = fixed(KindKeyword, "", "mut", "if", "else", "for", "in", "match", "return", "or", "defer", "unsafe", "lock", "rlock", "select", "spawn", "go",
		"break", "continue", "goto", "assert", "is", "as", "none", "true", "false", "sizeof", "typeof", "isreftype", "dump", "shared", "static", "fn", "struct", "asm", "nil")
	// byte is what u8 was called, and V does not know it any more.
	basicTypes = fixed(KindType, "type", slices.DeleteFunc(sema.BasicNames(), func(name string) bool { return name == "byte" })...)
)

// reserved reports whether only V can call the function o.
func (c *completer) reserved(o *sema.Object) bool {
	switch o.Name {
	case "main":
		return !project.IsTest(filepath.Base(c.in.Unit.Path))
	case "init", "testsuite_begin", "testsuite_end":
		d, ok := o.Node.(*syntax.FnDecl)
		return ok && len(d.Params) == 0
	}
	return false
}

// locals offers the names that are declared around the place.
func (c *completer) locals(types bool) {
	late := append(c.late, defining(c.path, c.off, 0)...)
	around := func(at int, sc *sema.Scope) {
		if sc != nil {
			written := c.in.WrittenLocals(at)
			sc.Visible(at, func(o *sema.Object, t sema.Type) bool {
				if slices.ContainsFunc(late, func(s syntax.Span) bool { return s.P <= o.Span.P && o.Span.P < s.E }) {
					return false
				}
				if c.hope.typ != nil {
					c.hope.hidden = append(c.hope.hidden, o.Name)
				}
				typ, rank := t, 0
				if w := written[o.Span]; w != nil {
					typ = w
				}
				if !types && c.localFits(o, typ, t) {
					rank = ofLocal
				}
				if !types || o.Kind.IsType() || c.looping(o) {
					c.local(o, typ, rank)
				}
				if o.Kind == sema.ParamObj && c.hope.typ != nil && !c.hope.changed {
					c.fields(o, said(typ, t))
				}
				if c.begins && !o.Kind.IsType() {
					c.statementWith(o, said(typ, t))
				}
				return true
			})
		}
	}
	around(c.off, c.in.ScopeAt(c.off))
	for _, n := range c.path { // the types of a function without a name can say typeof(x)
		if f, ok := n.(*syntax.FnLit); ok && !types && (f.Body == nil || c.off <= f.Body.Pos()) {
			around(f.Pos(), c.outside(f))
		}
	}
}

// outside returns the scope that a function without a name is in.
func (c *completer) outside(f *syntax.FnLit) *sema.Scope {
	sc := c.in.ScopeAt(f.Pos())
	for sc != nil && sc.Parent != nil && sc.Span.P == f.P {
		sc = sc.Parent
	}
	return sc
}

// looping reports whether o is the variable of a $for, which can be a type: x is v.
func (c *completer) looping(o *sema.Object) bool {
	return slices.ContainsFunc(c.path, func(n syntax.Node) bool {
		f, ok := n.(*syntax.ForIn)
		return ok && f.Comptime && slices.ContainsFunc(f.Vars, func(b *syntax.Binding) bool { return b.Name != nil && b.Name.Span == o.Span })
	})
}

// defining returns where the variables are that are going to have the value that off is in, which
// path leads to. All is moved by some bytes.
func defining(path []syntax.Node, off, by int) (names []syntax.Span) {
	for _, n := range path {
		var value syntax.Expr
		switch n := n.(type) {
		case *syntax.DefineStmt:
			if len(n.Rhs) > 0 {
				value = n.Rhs[0]
			}
		case *syntax.Guard:
			value = n.X
		case *syntax.ForIn:
			if n.X != nil && off <= n.X.End() {
				value = n.X
			}
		}
		if value != nil {
			names = append(names, syntax.Span{P: int32(n.Pos() + by), E: int32(value.Pos() + by)})
		}
	}
	return names
}

// compiled reports whether the place is in what `$if` or `$match` ask.
func (c *completer) compiled() bool {
	for _, n := range slices.Backward(c.path) {
		switch n := n.(type) {
		case *syntax.Block:
			return false
		case *syntax.If:
			return n.Comptime
		case *syntax.Match:
			return n.Comptime
		}
	}
	return false
}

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
	switch c.prefix {
	case "in", "is", "as", "or": // it may be the beginning of a name, and then no operator
		types = false
	}
	if !types {
		c.expecting()
	}
	if body && !types {
		c.statements()
	}
	c.locals(types)
	c.fitting()
	for _, name := range in.TypeParamsAt(c.off) {
		c.add(&Item{Label: name, Kind: KindType, Detail: "type parameter"}, 0)
	}
	pick := func(all bool) func(*sema.Object) bool {
		return func(o *sema.Object) bool {
			return (all || o.Pub || o.Kind == sema.GlobalObj) && (!types || o.Kind.IsType()) && !(o.Kind == sema.FnObj && c.reserved(o))
		}
	}
	c.offer(c.names(in.Pkg), 1, pick(true))
	c.offer(c.twice(in.Unit), 0, pick(true))
	for _, p := range c.others(in.Pkg) {
		c.offer(c.names(p), 2, func(o *sema.Object) bool { return c.lacks(in.Pkg, o) && pick(true)(o) })
	}
	if body && !types {
		c.ownMethods()
	}
	for _, im := range in.Unit.Imports {
		if _, ok := c.match(im.Name); ok && im.Name != "_" {
			c.add(&Item{Label: im.Name, Kind: KindModule, Detail: "module " + im.Path}, 2)
		}
		if len(im.Decl.Syms) == 0 {
			continue
		}
		if p := in.World.Package(in.World.Resolve(in.Unit, im.Path)); p != nil {
			for _, s := range im.Decl.Syms {
				if o := p.Lookup(sema.Plain(s.Name)); o != nil && pick(true)(o) {
					c.local(o, nil, 1)
				}
			}
		}
	}
	if body && !types {
		c.offer(c.globals(in.Unit), 2, func(o *sema.Object) bool { return in.Pkg.Lookup(o.Name) == nil })
	}
	if own := in.Unit.Module; own != "builtin" { // a module can say its own name
		rank := 2
		if own == "main" {
			rank = 5
		}
		c.add(&Item{Label: own, Kind: KindModule, Detail: "module"}, rank)
	}
	lang := "C"
	if strings.HasSuffix(in.Unit.Path, ".js.v") {
		lang = "JS"
	}
	c.add(&Item{Label: lang, Kind: KindModule, Detail: "module"}, 5)
	if c.compiled() {
		c.offer(flags, 1, nil)
		c.offer(flagTexts, 1, nil)
	}
	if strings.HasSuffix(in.Unit.Path, ".vsh") && !types { // scripts have the names of os, but not its types
		if p := in.World.Package(in.World.Resolve(in.Unit, "os")); p != nil {
			c.offer(c.names(p), 2, func(o *sema.Object) bool { return pick(false)(o) && !o.Kind.IsType() })
		}
	}
	beside := in.Pkg.Dir == in.World.Builtin.Dir // its tests see what is private in it
	fromBuiltin := pick(beside)
	unknown := func(o *sema.Object) bool { // V has the types of functions only in the module main
		return o.Kind == sema.AliasObj && in.Unit.Module != "main" && in.Unit.Module != "builtin" || o.Kind == sema.StructObj && slices.Contains(basicTypes.names, o.Name)
	}
	c.offer(c.names(in.World.Builtin), 3, func(o *sema.Object) bool { return fromBuiltin(o) && !unknown(o) && !(beside && o.Unsure) })
	if types || c.matching() {
		c.offer(c.names(in.World.Builtin), 5, func(o *sema.Object) bool { return o.Kind.IsType() && !o.Pub && !beside && !unknown(o) })
	}
	c.offer(basicTypes, 4, nil)
	if body && !types {
		c.offer(bodyWords, 5, nil)
	}
	if len(c.prefix) >= 2 {
		for _, m := range c.s.ModulesNamed(filepath.Dir(c.file.Path), c.prefix) {
			name := m.Name()
			if c.out(m) || name == in.Unit.Module || slices.ContainsFunc(in.Unit.Imports, func(im sema.Import) bool { return im.Name == name }) {
				continue
			}
			depth := strings.Count(m.Path, ".")
			c.add(&Item{Label: name, Kind: KindModule, Detail: "import " + m.Path}, 6+depth, importEdit(in.Unit.Whole().File, m.Path))
		}
	}
}

// ownMethods offers the methods that a generic one can call without saying of what.
func (c *completer) ownMethods() {
	d, ok := c.path[0].(*syntax.FnDecl)
	if !ok || d.Receiver == nil || d.Receiver.Name == nil || len(c.in.TypeParamsAt(c.off)) == 0 {
		return
	}
	if u := c.in.UseAt(d.Receiver.Name.Pos()); u != nil && u.Obj != nil {
		ms := c.members(c.in.Pkg, c.in.Unit, u.Obj.Type, false)
		c.offer(ms.declared, 3, func(o *sema.Object) bool { return o.Kind == sema.MethodObj })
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

// matching reports whether the place is in what a branch of a match asks, where types can be.
func (c *completer) matching() bool {
	for i := len(c.path) - 1; i > 0; i-- {
		if b, ok := c.path[i-1].(*syntax.MatchBranch); ok {
			return c.path[i] != syntax.Node(b.Body)
		}
	}
	return false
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
		case *syntax.ConstSpec:
			return p.Type == child || p.Static == child
		case *syntax.StructDecl:
			return p.Name != child
		case *syntax.AsExpr:
			return p.Type == child
		case *syntax.Builtin: // typeof(x)
			return false
		case *syntax.ArrayType:
			return p.Elem == child
		case *syntax.MapType, *syntax.PrefixType, *syntax.ChanType:
			return true
		case *syntax.Binary:
			_, query := c.path[max(i-2, 0)].(*syntax.SqlStmt) // nick is none
			return (p.Op == syntax.KwIs || p.Op == syntax.NotIs) && p.Y == child && !query
		case *syntax.Block:
			return false
		}
	}
	return false
}
