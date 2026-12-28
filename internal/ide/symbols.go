package ide

import (
	"context"
	"path/filepath"
	"strings"
	"unicode/utf8"

	"github.com/MARCROCK22/vlupus/internal/cache"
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
func Symbols(f *cache.File) []Symbol { return symbols(f.Src, f.Unit().File.Decls) }

func symbols(src string, decls []syntax.Stmt) []Symbol {
	var out []Symbol
	text := func(n syntax.Node) string {
		if n == nil {
			return ""
		}
		return strings.Join(strings.Fields(src[n.Pos():n.End()]), " ")
	}
	add := func(kind SymbolKind, id *syntax.Ident, n syntax.Node, name, detail string) *Symbol {
		if id == nil || id.Name == "" {
			return &Symbol{}
		}
		out = append(out, Symbol{Name: name, Detail: detail, Kind: kind, Span: syntax.Span{P: int32(n.Pos()), E: int32(n.End())}, NameSpan: id.Span})
		return &out[len(out)-1]
	}
	fields := func(s *Symbol, list []*syntax.Field) {
		for _, f := range list {
			if f.Name != nil && f.Name.Name != "" && f.Type != nil {
				s.Children = append(s.Children, Symbol{Name: f.Name.Name, Detail: text(f.Type), Kind: SymField, Span: f.Span, NameSpan: f.Name.Span})
			}
		}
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
			detail := ""
			if from := d.Name.End(); from <= d.Sig.End() {
				detail = "fn " + strings.Join(strings.Fields(src[from:d.Sig.End()]), " ")
			}
			add(kind, d.Name, d, name, detail)
		case *syntax.StructDecl:
			if d.Name != nil {
				fields(add(SymStruct, d.Name, d, qualified(d.Lang, d.Name), "struct"), d.Fields)
			}
		case *syntax.InterfaceDecl:
			if d.Name == nil {
				continue
			}
			s := add(SymInterface, d.Name, d, qualified(d.Lang, d.Name), "interface")
			fields(s, d.Fields)
			for _, m := range d.Methods {
				if m.Name != nil && m.Name.Name != "" {
					s.Children = append(s.Children, Symbol{Name: m.Name.Name, Kind: SymMethod, Span: m.Span, NameSpan: m.Name.Span})
				}
			}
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
				add(SymConstant, sp.Name, sp, name(sp.Name), "const")
			}
		case *syntax.GlobalDecl:
			for _, sp := range d.Specs {
				add(SymVariable, sp.Name, sp, name(sp.Name), "__global")
			}
		case *syntax.ComptimeIfDecl:
			for _, b := range d.If.Branches {
				out = append(out, symbols(src, b.Body.Stmts)...)
			}
		}
	}
	return out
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

// kinds has those of what files declare.
var kinds = map[sema.Kind]SymbolKind{
	sema.FnObj: SymFunction, sema.MethodObj: SymMethod, sema.StructObj: SymStruct, sema.InterfaceObj: SymInterface,
	sema.EnumObj: SymEnum, sema.AliasObj: SymType, sema.ConstObj: SymConstant, sema.GlobalObj: SymVariable,
}

// KindOf returns the kind of a declaration found by WorkspaceSymbols.
func KindOf(f cache.Found) SymbolKind { return kinds[f.Kind] }

// mostSymbols is how many declarations WorkspaceSymbols returns.
const mostSymbols = 200

// WorkspaceSymbols finds declarations by name in all the files under roots.
func WorkspaceSymbols(ctx context.Context, s *cache.Snapshot, roots []string, query string) []cache.Found {
	if query == "" {
		return s.Find(ctx, roots, 0, mostSymbols, func(string) (int, bool) { return 0, true })
	}
	q := asked{typed: query, lower: strings.ToLower(query)}
	letters := cache.Letters(query)
	if q.ascii = isASCII(query); !q.ascii {
		letters = 0 // an upper-case letter may have a lower-case one of ASCII
	}
	return s.Find(ctx, roots, letters, mostSymbols, func(name string) (int, bool) {
		dot := strings.LastIndexByte(name, '.')
		score, ok := q.match(name[dot+1:])
		if !ok && dot >= 0 {
			score, ok = q.match(name)
		}
		return score, ok
	})
}

// asked is what was typed to find some of many names.
type asked struct {
	typed, lower string
	ascii        bool
}

// match is the function of the same name, without making a string for each name.
func (q *asked) match(name string) (score int, ok bool) {
	var space [64]byte
	if !q.ascii || len(name) > len(space) || !isASCII(name) {
		return match(q.typed, name)
	}
	if strings.HasPrefix(name, q.typed) {
		return 0, true
	}
	n := space[:len(name)]
	for i := range n {
		n[i] = name[i]
		if 'A' <= n[i] && n[i] <= 'Z' {
			n[i] += 'a' - 'A'
		}
	}
	t := q.lower
	if strings.HasPrefix(string(n), t) {
		return 1, true
	}
	in := false // a part of the name is the same
	for at := 1; at+len(t) <= len(n); at++ {
		if n[at] == t[0] && string(n[at:at+len(t)]) == t {
			if n[at-1] == '_' {
				return 2, true
			}
			in = true
		}
	}
	if in && len(t) > 1 {
		return 3, true
	}
	if t[0] != n[0] {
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

func isASCII(s string) bool {
	for i := range len(s) {
		if s[i] >= utf8.RuneSelf {
			return false
		}
	}
	return true
}

// Fold is a stretch that can be hidden.
type Fold struct {
	Span syntax.Span
	Kind string // "comment", "imports" or ""
}

// Folds lists the stretches of a file that can be hidden.
func Folds(f *cache.File) []Fold {
	file := f.Unit().File
	var out []Fold
	lines := f.Lines()
	add := func(p, e int, kind string) {
		a, _ := lines.Position(p)
		b, _ := lines.Position(e)
		if b > a {
			out = append(out, Fold{syntax.Span{P: int32(p), E: int32(e)}, kind})
		}
	}
	if n := len(file.Imports); n > 1 {
		add(file.Imports[0].Pos(), file.Imports[n-1].End(), "imports")
	}
	for i := 0; i < len(file.Comments); {
		j := i
		for j+1 < len(file.Comments) && strings.TrimSpace(f.Src[file.Comments[j].End:file.Comments[j+1].Pos]) == "" &&
			strings.Count(f.Src[file.Comments[j].End:file.Comments[j+1].Pos], "\n") <= 1 {
			j++
		}
		add(int(file.Comments[i].Pos), int(file.Comments[j].End), "comment")
		i = j + 1
	}
	for _, d := range file.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.Block, *syntax.ArrayLit, *syntax.MapLit, *syntax.StructDecl, *syntax.InterfaceDecl, *syntax.EnumDecl, *syntax.Match, *syntax.Select:
				add(n.Pos(), n.End()-1, "")
			case *syntax.StructLit:
				add(int(n.LBrace), n.End()-1, "")
			case *syntax.ConstDecl:
				add(n.Pos(), n.End()-1, "")
			}
			return true
		})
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
	TokenTypes     = []string{"namespace", "type", "struct", "enum", "interface", "enumMember", "function", "method", "property", "variable", "parameter", "typeParameter"}
	TokenModifiers = []string{"declaration", "readonly", "defaultLibrary"}
)

// Tokens lists the names of a file that were resolved.
func Tokens(s *cache.Snapshot, path string) []Token {
	v := open(s, path)
	if v == nil {
		return nil
	}
	var out []Token
	last := int32(-1)
	for _, u := range v.in.Uses {
		if u.Obj == nil || u.Span.P < last || u.Span.E <= u.Span.P {
			continue
		}
		t := Token{Span: u.Span}
		switch u.Obj.Kind {
		case sema.ModuleObj:
			t.Type = 0
		case sema.AliasObj, sema.SumObj:
			t.Type = 1
		case sema.StructObj:
			t.Type = 2
		case sema.EnumObj:
			t.Type = 3
		case sema.InterfaceObj:
			t.Type = 4
		case sema.EnumValueObj, sema.VariantObj:
			t.Type = 5
		case sema.FnObj:
			t.Type = 6
		case sema.MethodObj:
			t.Type = 7
		case sema.FieldObj:
			t.Type = 8
		case sema.ConstObj:
			t.Type, t.Mods = 9, 2
		case sema.ParamObj:
			t.Type = 10
		case sema.TypeParamObj:
			t.Type = 11
		default:
			t.Type = 9
		}
		if u.Def {
			t.Mods |= 1
		}
		if u.Obj.Pkg != nil && u.Obj.Pkg == v.in.World.Builtin {
			t.Mods |= 4
		}
		last = u.Span.E
		out = append(out, t)
	}
	return out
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
	for _, u := range v.in.Uses {
		if !u.Def || u.Obj == nil || u.Obj.Kind != sema.VarObj || u.Type == nil || !span.Contains(u.Span.Pos()) {
			continue
		}
		if _, ok := u.Obj.Node.(*syntax.Binding); !ok {
			continue
		}
		if t := v.fmt(sema.Settled(u.Type)); t != "" && !strings.Contains(t, "unknown") && len(t) <= 60 {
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
	for _, e := range f.Unit().File.Errors {
		out = append(out, sema.Diag{Span: syntax.Span{P: e.Pos, E: e.End}, Severity: sema.Error, Code: "syntax", Msg: e.Msg})
	}
	if s.Config.VRoot == "" || filepath.Ext(path) == ".vv" {
		return out
	}
	if in := s.Check(path); in != nil {
		out = append(out, in.Diags...)
	}
	return out
}
