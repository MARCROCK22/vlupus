package syntax

import "slices"

// Span is a half-open byte range of the source.
type Span struct{ P, E int32 }

func (s Span) Pos() int               { return int(s.P) }
func (s Span) End() int               { return int(s.E) }
func (s Span) Contains(off int) bool  { return int(s.P) <= off && off <= int(s.E) }
func (s Span) Text(src string) string { return src[s.P:s.E] }
func (s Span) Union(o Span) Span      { return Span{min(s.P, o.P), max(s.E, o.E)} }

// Node is any element of the tree.
type Node interface {
	Pos() int
	End() int
}

// Expr is an expression. Type syntax is also an Expr: V writes types where it
// writes values (generic arguments, match branches, casts).
type Expr interface {
	Node
	expr()
}

// Stmt is a statement or, at the top level, a declaration.
type Stmt interface {
	Node
	stmt()
}

type exprNode struct{ Span }

func (exprNode) expr() {}

type stmtNode struct{ Span }

func (stmtNode) stmt() {}

// Expressions.
type (
	// BadExpr stands where an expression is missing or could not be parsed. X is what it
	// looks like, if anything.
	BadExpr struct {
		exprNode
		X Expr
	}
	Ident struct {
		exprNode
		Name string
	}
	// Lit is a number, rune, true, false, none or nil, told apart by Kind.
	Lit struct {
		exprNode
		Kind Kind
		Text string
	}
	StringLit struct {
		exprNode
		Prefix  byte // 'r', 'c', 'j' or 0
		Parts   []Expr
		Formats []Expr // the widths and precisions that are computed: ${x:(width).(precision)}
	}
	// Selector is X.Sel. Sel.Name is empty while the name is not typed yet.
	Selector struct {
		exprNode
		X   Expr
		Sel *Ident
	}
	// ComptimeSelector is X.$(Name) or X.$name.
	ComptimeSelector struct {
		exprNode
		X, Name Expr
	}
	Arg struct {
		Span
		Name   *Ident // set for `name: value`
		Mut    bool
		Spread bool
		X      Expr
	}
	Call struct {
		exprNode
		Fn     Expr
		Args   []*Arg
		LParen int32
		RParen int32 // -1 when missing
	}
	// Index is X[Args], which is an index or a list of generic arguments.
	Index struct {
		exprNode
		X     Expr
		Args  []Expr
		Gated bool
		Key   uint32 // what tells the text that is the only one of Args from others, if it is one that is known
	}
	Range struct {
		exprNode
		Lo, Hi Expr // nil when omitted
	}
	StructLit struct {
		exprNode
		Type   Expr
		Fields []*Arg
		LBrace int32
	}
	ArrayLit struct {
		exprNode
		Elems []Expr
		Fixed bool // [1, 2]!
	}
	MapLit struct {
		exprNode
		Spread     []Expr // each ...x
		Keys, Vals []Expr
		Orm        bool // { name == x, if c { email == y } }, conditions for the ORM
	}
	Unary struct {
		exprNode
		Op Kind
		X  Expr
	}
	Binary struct {
		exprNode
		Op    Kind
		OpPos int32
		X, Y  Expr
	}
	// Postfix is X++, X--, X? or X!.
	Postfix struct {
		exprNode
		Op Kind
		X  Expr
	}
	OrExpr struct {
		exprNode
		X    Expr
		Body *Block
	}
	AsExpr struct {
		exprNode
		X, Type Expr
	}
	Paren struct {
		exprNode
		X Expr
	}
	// Guard is the `x := f()` of an if condition.
	Guard struct {
		exprNode
		Vars []*Binding
		X    Expr
	}
	IfBranch struct {
		Span
		Cond Expr // nil for else
		Body *Block
	}
	If struct {
		exprNode
		Comptime bool
		Branches []*IfBranch
	}
	MatchBranch struct {
		Span
		Conds []Expr
		Else  bool
		Body  *Block
	}
	Match struct {
		exprNode
		Comptime bool
		Subject  Expr
		Mut      bool
		Branches []*MatchBranch
	}
	SelectBranch struct {
		Span
		Comm Stmt // nil for else
		Body *Block
		Old  bool // it begins with `>`, before how long to wait
	}
	Select struct {
		exprNode
		Branches []*SelectBranch
	}
	FnLit struct {
		exprNode
		Captures   []*Binding
		TypeParams []*Ident
		Params     []*Param
		Ret        Expr
		Body       *Block
	}
	Lambda struct {
		exprNode
		Params []*Binding
		Body   Expr
	}
	// EnumVal is .name.
	EnumVal struct {
		exprNode
		Name *Ident
	}
	Unsafe struct {
		exprNode
		Comptime bool // `$comptime { }`
		Body     *Block
	}
	Lock struct {
		exprNode
		Exprs []Expr
		Body  *Block
	}
	Spawn struct {
		exprNode
		X Expr
	}
	// Builtin is sizeof, typeof, isreftype, __offsetof, dump, _likely_ or _unlikely_.
	Builtin struct {
		exprNode
		Kind Kind
		Args []Expr
	}
	// ComptimeCall is $name(args), or $name alone. What it calls is of the language: in `$f(1)`,
	// where f is a function to call while the code is compiled, it is only `$f`.
	ComptimeCall struct {
		exprNode
		Name *Ident
		Args []Expr
	}
	Sql struct {
		exprNode
		DB     Expr
		Body   Span
		Blocks []Span // the pairs of braces in the body
		Stmts  []*SqlStmt
		// Lost tells that V may not understand all of it. Then it leaves the whole block out
		// without a word, and does not look for the columns that it needs to write C.
		Lost    bool
		Dropped *SqlDrop  // where V does so, nil if it does not or it is not certain
		Refused *SqlDrop  // where V reports how it is written instead
		Fails   []SqlDrop // where it writes a query that always fails, once for each statement
		Full    bool      // it has something of what V reads in another way: groups, unions or queries inside of others
		Unread  []Span    // the ! and ~ before a value, which V leaves out
		From    int32     // where the table of its first from begins, -1 if it has none
		Where   int32     // where its first condition begins, -1 if it has none
		Same    bool      // V reads the same statements, and leaves out none for how it is written
	}
	// SqlStmt is one of the statements in the braces of sql. A column is an Ident, or a Selector
	// if it says of which table it is.
	SqlStmt struct {
		Span
		Verb    string // the word that it begins with
		Dynamic bool
		Gives   string     // what it selects instead of rows: count, sum, avg, min or max
		Columns []Expr     // those that it selects or joins with
		By      []Expr     // those that it orders by
		Calls   []*Ident   // the functions that it orders by, as in `order by random()`
		Table   Expr       // nil if it is not written
		Joined  []Expr     // the other tables
		Sets    []*Binary  // `column = value`, where the value can be missing
		Tests   []*Binary  // of where: `column == value`. Op is Name for like and ilike
		Data    []Expr     // where they are from if it is dynamic: a MapLit, which may have no braces, or a variable that has it
		InSet   int        // how many of Data are after `set`
		Values  []Expr     // what it inserts, the limit and the offset
		Bare    *Span      // what goes after a `where` that compares nothing
		Inner   []*SqlStmt // the queries inside of it, and the right side of a union
		Name    *Ident     // what `with` calls it, if it is one of the queries before another one
	}
	// MutExpr is `mut x` or `shared x` where V allows it before a value.
	MutExpr struct {
		exprNode
		Kind Kind
		X    Expr
	}
)

// Types. A plain type name is an Ident, Selector or Index.
type (
	PrefixType struct { // &T, ?T, !T, ...T, shared T, atomic T
		exprNode
		Op Kind
		X  Expr // nil for a bare ? or !
	}
	ArrayType struct {
		exprNode
		Len    Expr // nil for []T
		Elem   Expr
		Packed bool // [8]T{packed: true} or []T{len: 8, packed: true}
	}
	MapType struct {
		exprNode
		Key, Val Expr
	}
	ChanType struct {
		exprNode
		Elem   Expr
		Thread bool
	}
	FnType struct {
		exprNode
		Params []*Param
		Ret    Expr
	}
	TupleType struct {
		exprNode
		Elems []Expr
	}
	StructType struct { // inline struct { ... }
		exprNode
		Decl  *StructDecl // nil where the fields have values: struct { a: 1 }
		Union bool        // of those
	}
	ComptimeType struct { // $int, $struct, $name(args)
		exprNode
		Name  *Ident
		Types []Expr // T of $name[T](args)
		Args  []Expr
	}
)

// Statements.
type (
	BadStmt struct{ stmtNode }
	Block   struct {
		stmtNode
		Stmts  []Stmt
		Unsafe bool
		RBrace int32 // -1 when missing
		// Types is set in the body of a function when types are declared somewhere in it.
		Types bool
	}
	ExprStmt struct {
		stmtNode
		X Expr
	}
	AssignStmt struct {
		stmtNode
		Op       Kind
		Lhs, Rhs []Expr
	}
	// DefineStmt is `mut a, b := x, y`.
	DefineStmt struct {
		stmtNode
		Vars []*Binding
		Rhs  []Expr
	}
	Return struct {
		stmtNode
		Results []Expr
	}
	For struct {
		stmtNode
		Label *Ident
		Init  Stmt
		Cond  Expr
		Post  Stmt
		Parts bool // whether its header has `;`, as in `for i := 0; i < n; i++`
		Body  *Block
	}
	ForIn struct {
		stmtNode
		Label    *Ident
		Comptime bool
		Vars     []*Binding
		X        Expr
		Body     *Block
	}
	Defer struct {
		stmtNode
		Fn   bool // `defer(fn)`, which runs when the function ends
		Body *Block
	}
	Assert struct {
		stmtNode
		X, Msg Expr
	}
	Branch struct { // break, continue, goto
		stmtNode
		Kind  Kind
		Label *Ident
	}
	LabelStmt struct {
		stmtNode
		Name *Ident
	}
	// Asm keeps what is V in it: the values it has in parentheses, and the names that
	// the code gives to those that are just a name.
	Asm struct {
		stmtNode
		Body  Span
		Args  []Expr
		Out   int // how many of them, the first ones, it writes to
		Names []*Ident
	}
	HashStmt  struct{ stmtNode }
	EmptyStmt struct{ stmtNode }
)

// Binding introduces a local name.
type Binding struct {
	Span
	Name *Ident
	Mut  bool
	Kind Kind // KwShared, KwStatic, KwVolatile or 0
}

// Attr is one @[...] group. Uses holds the attributes in it that structs declare,
// such as Route('/x', method: .get) or Label: 'Text', in the shape of a literal of
// that struct. The rest, such as `inline`, only has its text.
type Attr struct {
	Span
	Uses []*StructLit
}

// Declarations.
type (
	ModuleDecl struct {
		stmtNode
		Attrs []*Attr
		Name  *Ident
	}
	ImportDecl struct {
		stmtNode
		Path  []*Ident
		Alias *Ident
		Syms  []*Ident
	}
	ConstSpec struct {
		Span
		Attrs  []*Attr
		Lang   string // "C" in `const C.X int`
		Static *Ident // T of `const T.name = 1`
		Name   *Ident
		Type   Expr // of a constant of C, which has no value
		Value  Expr
	}
	ConstDecl struct {
		stmtNode
		Attrs  []*Attr
		Pub    bool
		LParen int32 // -1 for a single one without parentheses
		Specs  []*ConstSpec
	}
	GlobalSpec struct {
		Span
		Lang  string // "C" or "JS" for `__global C.errno int`
		Name  *Ident
		Type  Expr
		Value Expr
	}
	GlobalDecl struct {
		stmtNode
		Pub    bool
		Attrs  []*Attr
		LParen int32 // -1 for a single one without parentheses
		Specs  []*GlobalSpec
	}
	EnumField struct {
		Span
		Attrs []*Attr
		Name  *Ident
		Value Expr
		Comma int32 // where the one after it is, -1 if there is none
	}
	EnumDecl struct {
		stmtNode
		Attrs  []*Attr
		Pub    bool
		Name   *Ident
		Base   Expr
		LBrace int32
		Fields []*EnumField
		Choice bool // some of the fields are in a `$if`, and only those of one of its branches are there
	}
	Field struct {
		Span
		Name     *Ident // nil for an embedded type
		Type     Expr
		Default  Expr
		Mut, Pub bool
		Attrs    []*Attr
	}
	StructDecl struct {
		stmtNode
		Attrs       []*Attr
		Pub         bool
		Union       bool
		Lang        string // "C" for C.name, "JS.Foo" for JS.Foo.name
		Name        *Ident // nil for an inline struct
		TypeParams  []*Ident
		Constraints []Expr // of the type parameters
		Implements  []Expr
		LBrace      int32
		Fields      []*Field
		Invariant   Expr // what the fields always satisfy
		Late        bool // it is only for when the program runs
	}
	InterfaceDecl struct {
		stmtNode
		Attrs       []*Attr
		Pub         bool
		Lang        string
		Name        *Ident
		TypeParams  []*Ident
		Constraints []Expr
		LBrace      int32
		Embeds      []Expr
		Fields      []*Field
		Methods     []*FnDecl
		Spec        bool // a `spec interface`, whose methods have contracts
	}
	TypeDecl struct {
		stmtNode
		Attrs       []*Attr
		Pub         bool
		Lang        string
		Name        *Ident
		TypeParams  []*Ident
		Constraints []Expr
		Distinct    bool   // type Meters = distinct f64
		Variants    []Expr // one for an alias, more for a sum type
		Low, High   Expr   // type Percent = int in 0..100
	}
	Param struct {
		Span
		Name *Ident // nil when only the type is given
		Mut  bool
		Kind Kind // KwShared, KwAtomic or 0
		Type Expr
	}
	FnDecl struct {
		stmtNode
		Attrs       []*Attr
		Pub         bool
		Comptime    bool // runs while compiling
		Spec        bool // only for contracts
		Lang        string
		Mut         bool // of an interface, after `mut:`
		Receiver    *Param
		Static      *Ident // T of `fn T.name()`
		Name        *Ident // the operator itself for an overload
		TypeParams  []*Ident
		Constraints []Expr
		Params      []*Param
		Ret         Expr
		Results     []*Ident // the names of what it returns, for its contracts
		Sig         Span     // from fn to the end of the signature
		Contracts   []*Contract
		Body        *Block
	}
	// Contract is a condition that a function asks for or promises.
	Contract struct {
		Span
		Word string // requires, ensures, decreases or modifies
		X    Expr
		Msg  Expr // what V says if it is false, or nil
	}
	// ComptimeIfDecl is a top-level $if, whose branches hold declarations.
	ComptimeIfDecl struct {
		stmtNode
		If *If
	}
)

// File is the result of parsing one source file.
type File struct {
	Src     string
	Module  *ModuleDecl // nil when absent
	Imports []*ImportDecl
	Decls   []Stmt // everything at the top level, in source order
	// Open is where a string or a comment begins that has no end, -1 if none does. What
	// is written after it may close it, and then all that is in between changes.
	Open int32
	// Generated is set for an `@[generated]` module, and Translated for one that was C.
	Generated, Translated bool

	// comments and errors are by position. Those of the bodies are in inside.
	comments []Comment
	errors   []Error
	inside   *inside // nil if everything was parsed at once
}

// Comments returns the comments by position. Those in the bodies of functions are only
// there after Fill.
func (f *File) Comments() []Comment { return f.rest().comments }

// Errors returns what is wrong with the syntax of the file, by position.
func (f *File) Errors() []Error {
	f.Fill()
	all := f.rest().errors
	forgiven := func(e Error) bool { return e.Msg == "" }
	if !slices.ContainsFunc(all, forgiven) {
		return all
	}
	return slices.DeleteFunc(slices.Clone(all), forgiven)
}

// Damaged reports whether n contains a syntax error, or touches one. If there is none,
// forgiven has where V goes on although something is missing or left over: it does not
// say anything, but what it takes the code there for is not always what it looks like.
func (f *File) Damaged(n Node) (yes bool, forgiven []Span) {
	sp := Span{int32(n.Pos()), int32(n.End())}
	look := func(errs []Error) {
		for _, e := range errs {
			if e.Pos > sp.E || e.End < sp.P {
				continue
			}
			if e.Msg == "" {
				forgiven = append(forgiven, Span{e.Pos, e.End})
			} else {
				yes = true
			}
		}
	}
	f.FillIn(sp)
	bodies := f.touching(sp)
	for i := range bodies {
		if x := bodies[i].found; x != nil {
			look(x.errors)
		}
	}
	look(f.errors)
	return yes, forgiven
}

// Named reports whether d is a sum type that names its variants:
// `type Shape = Circle(f64) | Nothing`.
func (d *TypeDecl) Named() bool {
	for _, v := range d.Variants {
		if _, ok := v.(*Call); ok {
			return true
		}
	}
	return false
}

// Bare reports whether r is the `a, b` that ends a block, without the keyword.
func (r *Return) Bare() bool {
	return len(r.Results) > 0 && r.Results[0].Pos() == r.Pos()
}
