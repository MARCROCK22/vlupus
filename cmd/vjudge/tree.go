package main

import (
	"cmp"
	"reflect"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// own has the tokens that each kind of node may have for itself, outside of the nodes in
// it. Those with only a * hold text that the server does not read as code.
var own = map[string]string{
	"Lit":              "number char true false none nil",
	"StringLit":        "string ${ { } : format",
	"Selector":         ".",
	"ComptimeSelector": ". $ ( )",
	"Arg":              ": ... mut shared",
	"Call":             "( ) , ;",
	"Index":            "[ #[ ] , lifetime",
	"Range":            ".. ...",
	"StructLit":        "{ } , ; ( ) :",
	"ArrayLit":         "[ ] , ; !",
	"MapLit":           "{ } , ; : ...",
	"Unary":            "- ! ~ * & && <- + ** ...",
	"Binary":           "+ - * / % ** & | ^ << >> >>> && || == != < <= > >= !in !is in is <- = like ilike",
	"Postfix":          "++ -- ! ?",
	"OrExpr":           "or",
	"AsExpr":           "as",
	"Paren":            "( ) ;",
	"Guard":            ":= ,",
	"IfBranch":         "if else",
	"If":               "$ else",
	"MatchBranch":      ", else $",
	"Match":            "$ match mut { } , ;",
	"SelectBranch":     "else >",
	"Select":           "select { } ;",
	"FnLit":            "fn [ ] ( ) , ;",
	"Lambda":           "| || ,",
	"EnumVal":          ".",
	"Unsafe":           "unsafe",
	"Lock":             "lock rlock , ;",
	"Spawn":            "go spawn",
	"Builtin":          "$ sizeof typeof isreftype __offsetof dump _likely_ _unlikely_ ( ) [ ] ,",
	"ComptimeCall":     "$ ( ) ,",
	"Sql":              "*",
	"SqlStmt":          "*",
	"MutExpr":          "mut shared static volatile atomic",
	"PrefixType":       "& && ? ! ... shared atomic volatile mut * lifetime",
	"ArrayType":        "[ ]",
	"MapType":          "map [ ]",
	"ChanType":         "chan thread",
	"FnType":           "fn ( ) , ;",
	"TupleType":        "( ) ,",
	"StructType":       "struct union",
	"ComptimeType":     "$ ( ) ,",
	"Block":            "{ } ;",
	"BadExpr":          "*",
	"AssignStmt":       "= += -= *= /= %= **= &= |= ^= <<= >>= >>>= := ,",
	"DefineStmt":       ":= ,",
	"Return":           "return ,",
	"For":              "for : ;",
	"ForIn":            "$ for : , in mut",
	"Defer":            "defer ( fn )",
	"Assert":           "assert ,",
	"Branch":           "break continue goto",
	"LabelStmt":        ":",
	"Asm":              "*",
	"HashStmt":         "#",
	"EmptyStmt":        ";",
	"Binding":          "mut shared atomic static volatile",
	"Attr":             "*",
	"ModuleDecl":       "module",
	"ImportDecl":       "import . as { } ,",
	"ConstSpec":        "= .",
	"ConstDecl":        "pub const ( ) ;",
	"GlobalSpec":       "= volatile mut const pub .",
	"GlobalDecl":       "__global ( ) ;",
	"EnumField":        "=",
	"EnumDecl":         "pub enum as { } , ;",
	"Field":            "= volatile pub mut module_mut ,",
	"StructDecl":       "pub struct union implements [ ] { } , ; : mut __global module module_mut | . lifetime",
	"InterfaceDecl":    "pub interface [ ] { } , ; : mut | .",
	"TypeDecl":         "pub type [ ] , : = | .",
	"Param":            "mut shared atomic static volatile",
	"FnDecl":           "pub comptime fn ( ) [ ] , ; : | . lifetime",
}

var owns = func() map[string]map[string]bool {
	out := map[string]map[string]bool{}
	for kind, list := range own {
		out[kind] = map[string]bool{}
		for word := range strings.FieldsSeq(list) {
			out[kind][word] = true
		}
	}
	return out
}()

// tree checks that the nodes begin and end where a token of V does, that those inside of
// another are in order and do not overlap, that each token belongs to a node which can
// have it, and that a name can be found by its place.
func (j *judged) tree() {
	if len(j.v) == 0 {
		return
	}
	sound := len(j.rejected) == 0 && j.rejected != nil && len(j.file.Errors()) == 0
	code := slices.DeleteFunc(slices.Clone(j.v), func(t tok) bool { return t.kind == "comment" })
	var decls []syntax.Node
	for _, d := range j.file.Decls {
		decls = append(decls, d)
	}
	w := &walker{judged: j, code: code, sound: sound, nodes: map[string]int{}}
	w.inside(nil, "File", syntax.Span{E: int32(len(j.src))}, decls)
	what := "node"
	if !sound {
		what = "node in broken code (only its place among the others)"
	}
	for _, n := range w.nodes {
		j.ok(what, n)
	}
	j.ok("name found by its place", w.names)
	j.ok("token in the tree", w.owned)
}

type walker struct {
	*judged
	code         []tok
	sound        bool // the code has no errors
	nodes        map[string]int
	names, owned int
}

// inside checks the nodes that are directly inside of n.
func (w *walker) inside(n syntax.Node, kind string, sp syntax.Span, list []syntax.Node) {
	at := sp.P
	if !slices.IsSortedFunc(list, byPlace) {
		w.bad("nodes in another order in "+kind, w.place(int(sp.P)), "%.60q", sp.Text(w.src))
		slices.SortStableFunc(list, byPlace)
	}
	for _, c := range list {
		what := reflect.TypeOf(c).Elem().Name()
		from, to := int32(c.Pos()), int32(c.End())
		switch {
		case from < sp.P || to > sp.E:
			w.bad(what+" outside of its "+kind, w.place(int(from)), "%.60q in %.60q", w.src[from:to], sp.Text(w.src))
			continue
		case from < at:
			w.bad(what+" over the one before in "+kind, w.place(int(from)), "%.60q", w.src[from:to])
			continue
		}
		w.own(n, kind, at, from)
		at = to
		w.nodes[what]++
		sound := w.sound
		if lit, ok := n.(*syntax.StringLit); ok && slices.ContainsFunc(lit.Formats, func(x syntax.Expr) bool { return x == c }) {
			w.skip("width or precision of a text, whose format is one token for V", 1)
			w.sound = false
		}
		if w.sound {
			w.limits(what, kind, int(from), int(to))
		}
		var in []syntax.Node
		syntax.Children(c, func(n syntax.Node) { in = append(in, n) })
		w.inside(c, what, syntax.Span{P: from, E: to}, in)
		w.sound = sound
	}
	w.own(n, kind, at, sp.E)
}

func byPlace(a, b syntax.Node) int { return cmp.Or(a.Pos()-b.Pos(), a.End()-b.End()) }

func (w *walker) first(off int) int {
	i, _ := slices.BinarySearchFunc(w.code, off, func(t tok, off int) int { return t.pos - off })
	return i
}

// limits checks that a node inside of another begins and ends with a token.
func (w *walker) limits(what, kind string, from, to int) {
	if from == to {
		w.bad("a "+what+" with nothing in a "+kind, w.place(from), "")
		return
	}
	// && before a type or a value is two times &.
	if i := w.first(from); i == len(w.code) || w.code[i].pos != from {
		if i == 0 || w.code[i-1].kind != "&&" || w.code[i-1].pos != from-1 {
			w.bad("a "+what+" that begins inside of a token or before it", w.place(from), "%.60q", w.src[from:to])
		}
	}
	if i := w.first(to); i == 0 || w.code[i-1].end != to {
		w.bad("a "+what+" that ends inside of a token or after it", w.place(from), "%.60q", w.src[from:to])
	}
}

// own checks the tokens between two of the nodes that are inside of n.
func (w *walker) own(n syntax.Node, kind string, from, to int32) {
	if !w.sound {
		return
	}
	for _, t := range w.code[w.first(int(from)):] {
		if t.pos >= int(to) {
			return
		}
		word := t.kind
		if word == "name" {
			word = w.src[t.pos:t.end]
		}
		id, isName := n.(*syntax.Ident)
		switch {
		case isName:
			w.name(id, t)
		case own[kind] == "*":
			w.skip("token in "+kind+", which is not read as code", 1)
			continue
		case kind == "File" && (word == ";" || t.pos == 0 && word == "#"):
		case t.kind == "name" && slices.Contains(strings.Split(lang(n), "."), word):
		case !owns[kind][word]:
			if t.kind == "name" {
				word = "a name"
			}
			w.bad(word+" that the tree does not tell, in "+kind, w.place(t.pos), "%.60q", w.src[t.pos:t.end])
			continue
		}
		w.owned++
	}
}

// lang returns what is before the name that is declared: C, or JS.Foo.
func lang(n syntax.Node) string {
	switch n := n.(type) {
	case *syntax.FnDecl:
		return n.Lang
	case *syntax.StructDecl:
		return n.Lang
	case *syntax.InterfaceDecl:
		return n.Lang
	case *syntax.TypeDecl:
		return n.Lang
	case *syntax.ConstSpec:
		return n.Lang
	case *syntax.GlobalSpec:
		return n.Lang
	}
	return ""
}

// name checks that an identifier is the only token in its node and that it is found
// from its beginning, its middle and its end.
func (w *walker) name(id *syntax.Ident, t tok) {
	if id.Name == "[]" || id.Name == "[]=" { // several tokens
		if t.pos > id.Pos() {
			return
		}
		t.end = id.End()
	}
	if t.pos != id.Pos() || t.end != id.End() || id.Name != strings.ReplaceAll(w.src[t.pos:t.end], " ", "") {
		w.bad("a name that is not one token", w.place(t.pos), "%q", id.Name)
		return
	}
	for _, off := range []int{t.pos, (t.pos + t.end) / 2, t.end} {
		path := w.file.PathTo(off)
		if len(path) == 0 || path[len(path)-1] != syntax.Node(id) {
			w.bad("a name that is not found by its place", w.place(off), "%q", id.Name)
			return
		}
	}
	w.names++
}
