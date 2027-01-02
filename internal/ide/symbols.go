package ide

import (
	"context"
	"path/filepath"
	"slices"
	"sort"
	"strings"
	"unicode/utf8"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// SymbolKind is the kind of a symbol, with the numbers of the protocol.
type SymbolKind int

const (
	SymMethod     SymbolKind = 6
	SymField      SymbolKind = 8
	SymEnum       SymbolKind = 10
	SymInterface  SymbolKind = 11
	SymFunction   SymbolKind = 12
	SymVariable   SymbolKind = 13
	SymConstant   SymbolKind = 14
	SymEnumMember SymbolKind = 22
	SymStruct     SymbolKind = 23
	SymOperator   SymbolKind = 25
	SymType       SymbolKind = 26
)

// Symbol is a declaration of a file.
type Symbol struct {
	Name, Detail string
	Kind         SymbolKind
	Span         syntax.Span // the whole declaration
	NameSpan     syntax.Span
	Children     []Symbol
}

// Symbols lists the declarations of a file.
func Symbols(f *cache.File) []Symbol {
	u, now := f.Base()
	list := symbols(u.File.Src, u.File.Comments(), u.File.Decls)
	if now != nil {
		move(list, now)
	}
	return list
}

func move(list []Symbol, now func(syntax.Span) syntax.Span) {
	for i := range list {
		s := &list[i]
		s.Span, s.NameSpan = now(s.Span), now(s.NameSpan)
		move(s.Children, now)
	}
}

func symbols(src string, comments []syntax.Comment, decls []syntax.Stmt) []Symbol {
	out := make([]Symbol, 0, len(decls))
	code := func(p, e int) string {
		if strings.IndexByte(src[p:e], '/') < 0 {
			return oneLine(src[p:e])
		}
		var b strings.Builder
		i := sort.Search(len(comments), func(i int) bool { return int(comments[i].Pos) >= p })
		for ; i < len(comments) && int(comments[i].Pos) < e; i++ {
			b.WriteString(src[p:comments[i].Pos])
			b.WriteByte(' ')
			p = int(comments[i].End)
		}
		return oneLine(b.String() + src[p:e])
	}
	text := func(n syntax.Node) string {
		if n == nil {
			return ""
		}
		return code(n.Pos(), n.End())
	}
	add := func(kind SymbolKind, id *syntax.Ident, n syntax.Node, name, detail string) *Symbol {
		if id == nil || id.Name == "" {
			return &Symbol{}
		}
		out = append(out, Symbol{Name: name, Detail: detail, Kind: kind, Span: syntax.Span{P: int32(n.Pos()), E: int32(n.End())}, NameSpan: id.Span})
		return &out[len(out)-1]
	}
	field := func(s *Symbol, name *syntax.Ident, typ syntax.Expr, span syntax.Span) {
		if name == nil { // what is embedded goes by the name of its type
			name = lastName(typ)
		}
		if name != nil && name.Name != "" && typ != nil {
			s.Children = append(s.Children, Symbol{Name: name.Name, Detail: text(typ), Kind: SymField, Span: span, NameSpan: name.Span})
		}
	}
	signature := func(d *syntax.FnDecl) string {
		if from := d.Name.End(); from <= d.Sig.End() {
			return "fn " + code(from, d.Sig.End())
		}
		return ""
	}
	for _, d := range decls {
		switch d := d.(type) {
		case *syntax.FnDecl:
			if d.Name == nil {
				continue
			}
			name, kind := d.Name.Name, SymFunction
			if d.Receiver != nil && d.Receiver.Type != nil {
				name, kind = strings.TrimLeft(text(d.Receiver.Type), "&")+"."+name, SymMethod
			} else if d.Static != nil {
				name, kind = d.Static.Name+"."+name, SymMethod
			} else if d.Lang != "" {
				name = d.Lang + "." + name
			}
			add(kind, d.Name, d, name, signature(d))
		case *syntax.StructDecl:
			detail := "struct"
			if d.Union {
				detail = "union"
			}
			s := add(SymStruct, d.Name, d, qualified(d.Lang, d.Name), detail)
			s.Children = make([]Symbol, 0, len(d.Fields))
			for _, f := range d.Fields {
				field(s, f.Name, f.Type, f.Span)
			}
		case *syntax.InterfaceDecl:
			s := add(SymInterface, d.Name, d, qualified(d.Lang, d.Name), "interface")
			s.Children = make([]Symbol, 0, len(d.Embeds)+len(d.Fields)+len(d.Methods))
			for _, x := range d.Embeds {
				field(s, nil, x, syntax.Span{P: int32(x.Pos()), E: int32(x.End())})
			}
			for _, f := range d.Fields {
				field(s, f.Name, f.Type, f.Span)
			}
			for _, m := range d.Methods {
				if m.Name != nil && m.Name.Name != "" {
					s.Children = append(s.Children, Symbol{Name: m.Name.Name, Detail: signature(m), Kind: SymMethod, Span: m.Span, NameSpan: m.Name.Span})
				}
			}
			slices.SortFunc(s.Children, func(a, b Symbol) int { return int(a.NameSpan.P - b.NameSpan.P) })
		case *syntax.EnumDecl:
			s := add(SymEnum, d.Name, d, name(d.Name), "enum")
			for _, f := range d.Fields {
				if f.Name != nil && f.Name.Name != "" {
					s.Children = append(s.Children, Symbol{Name: f.Name.Name, Kind: SymEnumMember, Span: f.Span, NameSpan: f.Name.Span})
				}
			}
		case *syntax.TypeDecl:
			add(SymType, d.Name, d, qualified(d.Lang, d.Name), "type")
		case *syntax.ConstDecl:
			for _, sp := range d.Specs {
				add(SymConstant, sp.Name, whole(d, d.LParen, sp), constantName(sp), "const")
			}
		case *syntax.GlobalDecl:
			for _, sp := range d.Specs {
				add(SymVariable, sp.Name, whole(d, d.LParen, sp), qualified(sp.Lang, sp.Name), "__global")
			}
		case *syntax.ComptimeIfDecl:
			for _, b := range d.If.Branches {
				out = append(out, symbols(src, comments, b.Body.Stmts)...)
			}
		case *syntax.ExprStmt:
			if m, ok := d.X.(*syntax.Match); ok && m.Comptime {
				for _, b := range m.Branches {
					out = append(out, symbols(src, comments, b.Body.Stmts)...)
				}
			}
		}
	}
	return out
}

// whole returns what declares a constant or a variable: only its part of a declaration of
// several, which are between parentheses.
func whole(decl syntax.Node, paren int32, part syntax.Node) syntax.Node {
	if paren >= 0 {
		return part
	}
	return decl
}

// lastName returns the name of a type without its module and its arguments.
func lastName(x syntax.Expr) *syntax.Ident {
	switch x := x.(type) {
	case *syntax.Ident:
		return x
	case *syntax.Selector:
		return x.Sel
	case *syntax.Index:
		return lastName(x.X)
	case *syntax.PrefixType:
		return lastName(x.X)
	}
	return nil
}

// oneLine returns code with single spaces for all its white space, as most code has
// already.
func oneLine(code string) string {
	for i := range len(code) {
		c := code[i]
		if c <= ' ' && (c != ' ' || i == 0 || i == len(code)-1 || code[i+1] == ' ') || c >= utf8.RuneSelf {
			return strings.Join(strings.Fields(code), " ")
		}
	}
	return code
}

func name(id *syntax.Ident) string {
	if id == nil {
		return ""
	}
	return id.Name
}

func qualified(lang string, id *syntax.Ident) string {
	if lang != "" {
		return lang + "." + name(id)
	}
	return name(id)
}

// constantName returns the name of a constant, after the type that it belongs to.
func constantName(d *syntax.ConstSpec) string {
	if d.Static != nil {
		return name(d.Static) + "." + name(d.Name)
	}
	return qualified(d.Lang, d.Name)
}

// kinds has those of what files declare.
var kinds = map[sema.Kind]SymbolKind{
	sema.FnObj: SymFunction, sema.MethodObj: SymMethod, sema.StructObj: SymStruct, sema.InterfaceObj: SymInterface,
	sema.EnumObj: SymEnum, sema.AliasObj: SymType, sema.ConstObj: SymConstant, sema.GlobalObj: SymVariable,
}

// KindOf returns the kind of a declaration found by WorkspaceSymbols.
func KindOf(f cache.Found) SymbolKind { return kinds[f.Kind] }

// mostSymbols is how many declarations WorkspaceSymbols returns, unless there are more with
// the very name that is asked for.
const mostSymbols = 200

// WorkspaceSymbols finds declarations by name in all the files under roots.
func WorkspaceSymbols(ctx context.Context, s *cache.Snapshot, roots []string, query string) []cache.Found {
	if query == "" {
		return s.Find(ctx, roots, 0, mostSymbols, func(string) (int, bool) { return 0, true })
	}
	q, letters := newQuery(query), cache.Letters(query)
	if strings.IndexFunc(query, func(r rune) bool { return r >= utf8.RuneSelf }) >= 0 {
		letters = 0 // its lower-case letters may be in ASCII
	}
	return s.Find(ctx, roots, letters, mostSymbols, func(name string) (int, bool) {
		dot := strings.LastIndexByte(name, '.')
		switch last := name[dot+1:]; { // with these, none is too many
		case last == query || name == query:
			return -2, true
		case strings.EqualFold(last, query) || strings.EqualFold(name, query):
			return -1, true
		}
		score, ok := q.match(name[dot+1:])
		if !ok && dot >= 0 {
			score, ok = q.match(name)
		}
		return score, ok
	})
}

// Fold is a stretch that can be hidden.
type Fold struct {
	Span syntax.Span
	Kind string // "comment", "imports" or ""
}

// Folds lists the stretches of a file that can be hidden.
func Folds(f *cache.File) []Fold {
	file, src := f.Unit().File, f.Text()
	var out []Fold
	add := func(p, e int, kind string) {
		if p < e && strings.IndexByte(src[p:e], '\n') >= 0 {
			out = append(out, Fold{syntax.Span{P: int32(p), E: int32(e)}, kind})
		}
	}
	imports := func(list []syntax.Stmt) {
		first := -1
		for i, s := range list {
			if _, ok := s.(*syntax.ImportDecl); !ok {
				first = -1
				continue
			}
			if first < 0 {
				first = i
			}
			if i+1 < len(list) {
				if _, more := list[i+1].(*syntax.ImportDecl); more {
					continue
				}
			}
			add(list[first].Pos(), s.End(), "imports")
		}
	}
	imports(file.Decls)
	for _, d := range file.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.Block:
				imports(n.Stmts)
				add(n.Pos(), n.End()-1, "")
			case *syntax.ArrayLit, *syntax.MapLit, *syntax.StringLit, *syntax.ImportDecl, *syntax.Match, *syntax.Select:
				add(n.Pos(), n.End()-1, "")
			case *syntax.StructLit:
				add(int(n.LBrace), n.End()-1, "")
			case *syntax.StructDecl:
				add(int(n.LBrace), n.End()-1, "")
			case *syntax.InterfaceDecl:
				add(int(n.LBrace), n.End()-1, "")
			case *syntax.EnumDecl:
				add(int(n.LBrace), n.End()-1, "")
			case *syntax.ConstDecl:
				if n.LParen >= 0 {
					add(int(n.LParen), n.End()-1, "")
				}
			case *syntax.GlobalDecl:
				if n.LParen >= 0 {
					add(int(n.LParen), n.End()-1, "")
				}
			case *syntax.Asm:
				add(n.Body.Pos(), n.Body.End()-1, "")
			case *syntax.Sql:
				add(n.Body.Pos(), n.Body.End()-1, "")
				for _, b := range n.Blocks {
					add(b.Pos(), b.End()-1, "")
				}
				return false // these are all that it has
			}
			return true
		})
	}
	comments := file.Comments()
	for i := 0; i < len(comments); {
		j := i
		// One after some code is about it, and those below are not.
		if line := strings.LastIndexByte(src[:comments[i].Pos], '\n') + 1; strings.TrimSpace(src[line:comments[i].Pos]) == "" {
			for j+1 < len(comments) {
				between := src[comments[j].End:comments[j+1].Pos]
				if strings.TrimSpace(between) != "" || strings.Count(between, "\n") > 1 {
					break
				}
				j++
			}
		}
		add(int(comments[i].Pos), int(comments[j].End), "comment")
		i = j + 1
	}
	return out
}

// Token is a name colored by what it means.
type Token struct {
	Span syntax.Span
	Type int // an index in TokenTypes
	Mods int // bits, by the order of TokenModifiers
}

// TokenTypes and TokenModifiers are the names Token refers to.
var (
	TokenTypes     = []string{"namespace", "type", "struct", "enum", "interface", "enumMember", "function", "method", "property", "variable", "parameter", "typeParameter", "label"}
	TokenModifiers = []string{"declaration", "readonly", "defaultLibrary"}
)

// Tokens lists the names of a file by position, with what they stand for.
func Tokens(s *cache.Snapshot, path string) (out []Token) {
	TokensOf(s, path, func(n *cache.Names, tokens func() []Token) {
		for _, t := range tokens() {
			t.Span.P, t.Span.E = t.Span.P+n.By, t.Span.E+n.By
			out = append(out, t)
		}
	})
	return out
}

// TokensOf calls f with a function that lists the tokens of each declaration of a file.
// They are where its names say.
func TokensOf(s *cache.Snapshot, path string, f func(n *cache.Names, tokens func() []Token)) {
	in, _ := s.Look(path, 0)
	if in == nil {
		return
	}
	s.Uses(path, "", func(n *cache.Names) {
		f(n, func() []Token {
			out := make([]Token, 0, len(n.Uses))
			last := int32(-1)
			for i := range n.Uses {
				u := &n.Uses[i]
				if u.Span.P < last || u.Span.E <= u.Span.P {
					continue
				}
				t := roles[u.Role]
				t.Span = u.Span
				if u.Role == sema.Declared {
					t.Type, t.Mods = looks(u.Obj)
					if u.Def {
						t.Mods |= 1
					}
					if u.Obj.Pkg != nil && ofBuiltin(u.Obj.Pkg, in.World.Builtin) {
						t.Mods |= 4
					}
				}
				last = t.Span.E
				out = append(out, t)
			}
			return out
		})
	})
}

// roles has the colors of the names whose declaration does not tell.
var roles = [...]Token{sema.Declared: {}, sema.Field: {Type: 8}, sema.Method: {Type: 7}, sema.OwnField: {Type: 8, Mods: 4},
	sema.OwnMethod: {Type: 7, Mods: 4}, sema.Flag: {Type: 9, Mods: 2 | 4}, sema.Integer: {Type: 1, Mods: 4}}

// ofBuiltin reports whether p is the module builtin, or a file of it that is for another
// platform or flag.
func ofBuiltin(p, builtin *sema.Package) bool {
	return p == builtin || p.Dir == builtin.Dir && !project.IsTest(filepath.Base(p.Key))
}

// looks returns the color of what a name stands for.
func looks(o *sema.Object) (kind, mods int) {
	switch o.Kind {
	case sema.ModuleObj:
		return 0, 0
	case sema.AliasObj, sema.SumObj:
		return 1, 0
	case sema.StructObj:
		return 2, 0
	case sema.EnumObj:
		return 3, 0
	case sema.InterfaceObj:
		return 4, 0
	case sema.EnumValueObj, sema.VariantObj:
		return 5, 0
	case sema.FnObj:
		if d, ok := o.Node.(*syntax.FnDecl); ok && d.Static != nil {
			return 7, 0
		}
		return 6, 0
	case sema.MethodObj:
		return 7, 0
	case sema.FieldObj:
		return 8, 0
	case sema.ConstObj:
		return 9, 2
	case sema.ParamObj:
		return 10, 0
	case sema.TypeParamObj:
		return 11, 0
	case sema.LabelObj:
		return 12, 0
	}
	return 9, 0
}

// Hint is a type shown next to a name that has none written.
type Hint struct {
	At   int
	Text string
}

// Hints lists the types of the variables declared inside span.
func Hints(s *cache.Snapshot, path string, span syntax.Span) []Hint {
	v := open(s, path)
	if v == nil {
		return nil
	}
	var out []Hint
	for u := range v.in.All() {
		if !u.Def || u.Obj == nil || u.Obj.Kind != sema.VarObj || u.Type == nil || !span.Contains(u.Span.Pos()) {
			continue
		}
		if _, ok := u.Obj.Node.(*syntax.Binding); !ok {
			continue
		}
		if t := v.fmt(v.in.World.Shown(v.in.Pkg, v.in.Written(u))); t != "" && !strings.Contains(t, "unknown") && len(t) <= 60 {
			out = append(out, Hint{u.Span.End(), t})
		}
	}
	return out
}

// Diagnostics lists the problems of a file. Without the library of V only the
// syntax can be judged.
func Diagnostics(s *cache.Snapshot, path string) []sema.Diag {
	f := s.File(path)
	if f == nil {
		return nil
	}
	var out []sema.Diag
	for _, e := range f.SyntaxErrors() {
		out = append(out, sema.Diag{Span: syntax.Span{P: e.Pos, E: e.End}, Severity: sema.Error, Code: "syntax", Msg: e.Msg})
	}
	if s.Config.VRoot == "" || filepath.Ext(path) == ".vv" {
		return out
	}
	return append(append(out, s.Problems(path)...), NotThere(s, f)...)
}
