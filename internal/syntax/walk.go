package syntax

// Children calls f for every node directly under n, in source order as far as the
// kind of node allows. Missing parts are left out.
func Children(n Node, f func(Node)) {
	switch n := n.(type) {
	// Expressions.
	case *StringLit:
		each(n.Parts, f)
	case *Selector:
		node(n.X, f)
		one(n.Sel, f)
	case *ComptimeSelector:
		node(n.X, f)
		node(n.Name, f)
	case *Arg:
		one(n.Name, f)
		node(n.X, f)
	case *Call:
		node(n.Fn, f)
		each(n.Args, f)
	case *Index:
		node(n.X, f)
		each(n.Args, f)
	case *Range:
		node(n.Lo, f)
		node(n.Hi, f)
	case *StructLit:
		node(n.Type, f)
		each(n.Fields, f)
	case *ArrayLit:
		each(n.Elems, f)
	case *MapLit:
		node(n.Spread, f)
		for i, k := range n.Keys {
			node(k, f)
			if i < len(n.Vals) {
				node(n.Vals[i], f)
			}
		}
	case *Unary:
		node(n.X, f)
	case *Binary:
		node(n.X, f)
		node(n.Y, f)
	case *Postfix:
		node(n.X, f)
	case *OrExpr:
		node(n.X, f)
		one(n.Body, f)
	case *AsExpr:
		node(n.X, f)
		node(n.Type, f)
	case *Paren:
		node(n.X, f)
	case *Guard:
		each(n.Vars, f)
		node(n.X, f)
	case *If:
		each(n.Branches, f)
	case *IfBranch:
		node(n.Cond, f)
		one(n.Body, f)
	case *Match:
		node(n.Subject, f)
		each(n.Branches, f)
	case *MatchBranch:
		each(n.Conds, f)
		one(n.Body, f)
	case *Select:
		each(n.Branches, f)
	case *SelectBranch:
		node(n.Comm, f)
		one(n.Body, f)
	case *FnLit:
		each(n.Captures, f)
		each(n.TypeParams, f)
		each(n.Params, f)
		node(n.Ret, f)
		one(n.Body, f)
	case *Lambda:
		each(n.Params, f)
		node(n.Body, f)
	case *EnumVal:
		one(n.Name, f)
	case *Unsafe:
		one(n.Body, f)
	case *Lock:
		each(n.Exprs, f)
		one(n.Body, f)
	case *Spawn:
		node(n.X, f)
	case *Builtin:
		each(n.Args, f)
	case *ComptimeCall:
		one(n.Name, f)
		each(n.Args, f)
	case *Sql:
		node(n.DB, f)
		each(n.Tables, f)
	case *MutExpr:
		node(n.X, f)

	// Types.
	case *PrefixType:
		node(n.X, f)
	case *ArrayType:
		node(n.Len, f)
		node(n.Elem, f)
	case *MapType:
		node(n.Key, f)
		node(n.Val, f)
	case *ChanType:
		node(n.Elem, f)
	case *FnType:
		each(n.Params, f)
		node(n.Ret, f)
	case *TupleType:
		each(n.Elems, f)
	case *StructType:
		one(n.Decl, f)
	case *ComptimeType:
		one(n.Name, f)
		each(n.Args, f)

	// Statements.
	case *Block:
		each(n.Stmts, f)
	case *ExprStmt:
		node(n.X, f)
	case *AssignStmt:
		each(n.Lhs, f)
		each(n.Rhs, f)
	case *DefineStmt:
		each(n.Vars, f)
		each(n.Rhs, f)
	case *Return:
		each(n.Results, f)
	case *For:
		one(n.Label, f)
		node(n.Init, f)
		node(n.Cond, f)
		node(n.Post, f)
		one(n.Body, f)
	case *ForIn:
		one(n.Label, f)
		each(n.Vars, f)
		node(n.X, f)
		one(n.Body, f)
	case *Defer:
		one(n.Body, f)
	case *Asm:
		each(n.Args, f)
		each(n.Names, f)
	case *Assert:
		node(n.X, f)
		node(n.Msg, f)
	case *Branch:
		one(n.Label, f)
	case *LabelStmt:
		one(n.Name, f)
	case *Binding:
		one(n.Name, f)

	// Declarations.
	case *ModuleDecl:
		each(n.Attrs, f)
		one(n.Name, f)
	case *ImportDecl:
		each(n.Path, f)
		one(n.Alias, f)
		each(n.Syms, f)
	case *ConstSpec:
		each(n.Attrs, f)
		one(n.Name, f)
		node(n.Value, f)
	case *ConstDecl:
		each(n.Attrs, f)
		each(n.Specs, f)
	case *GlobalSpec:
		one(n.Name, f)
		node(n.Type, f)
		node(n.Value, f)
	case *GlobalDecl:
		each(n.Attrs, f)
		each(n.Specs, f)
	case *EnumField:
		each(n.Attrs, f)
		one(n.Name, f)
		node(n.Value, f)
	case *EnumDecl:
		each(n.Attrs, f)
		one(n.Name, f)
		node(n.Base, f)
		each(n.Fields, f)
	case *Field:
		each(n.Attrs, f)
		one(n.Name, f)
		node(n.Type, f)
		node(n.Default, f)
	case *StructDecl:
		each(n.Attrs, f)
		one(n.Name, f)
		each(n.TypeParams, f)
		each(n.Bounds, f)
		each(n.Implements, f)
		each(n.Fields, f)
	case *InterfaceDecl:
		each(n.Attrs, f)
		one(n.Name, f)
		each(n.TypeParams, f)
		each(n.Bounds, f)
		each(n.Embeds, f)
		each(n.Fields, f)
		each(n.Methods, f)
	case *TypeDecl:
		each(n.Attrs, f)
		one(n.Name, f)
		each(n.TypeParams, f)
		each(n.Bounds, f)
		each(n.Variants, f)
	case *Attr:
		each(n.Uses, f)
	case *Param:
		one(n.Name, f)
		node(n.Type, f)
	case *FnDecl:
		each(n.Attrs, f)
		one(n.Receiver, f)
		one(n.Static, f)
		one(n.Name, f)
		each(n.TypeParams, f)
		each(n.Bounds, f)
		each(n.Params, f)
		node(n.Ret, f)
		each(n.Contracts, f)
		one(n.Body, f)
	case *ComptimeIfDecl:
		one(n.If, f)
	}
}

func node(n Node, f func(Node)) {
	if n != nil {
		f(n)
	}
}

func one[T any, P interface {
	*T
	Node
}](n P, f func(Node)) {
	if n != nil {
		f(n)
	}
}

func each[T Node](list []T, f func(Node)) {
	for _, n := range list {
		f(n)
	}
}

// Walk calls f for n and everything under it, parents first. It does not go into
// the nodes for which f returns false.
func Walk(n Node, f func(Node) bool) {
	if f(n) {
		Children(n, func(c Node) { Walk(c, f) })
	}
}

// PathTo returns the nodes of the file that contain off, outermost first. Both
// ends of a node belong to it; of two neighbors that touch at off, the later wins.
func (f *File) PathTo(off int) []Node {
	var path []Node
	var next Node
	pick := func(n Node) {
		if n.Pos() <= off && off <= n.End() {
			next = n
		}
	}
	for _, d := range f.Decls {
		pick(d)
	}
	for next != nil {
		n := next
		path = append(path, n)
		next = nil
		Children(n, pick)
	}
	return path
}
