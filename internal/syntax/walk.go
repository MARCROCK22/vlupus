package syntax

import (
	"slices"
	"sort"
)

// Children calls f for every node directly under n, in source order as far as the
// kind of node allows. Missing parts are left out.
func Children(n Node, f func(Node)) {
	switch n := n.(type) {
	// Expressions.
	case *BadExpr:
		node(n.X, f)
	case *StringLit:
		if len(n.Formats) == 0 {
			each(n.Parts, f)
			break
		}
		sorted(f, func(f func(Node)) {
			each(n.Parts, f)
			each(n.Formats, f)
		})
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
		spread := n.Spread
		for i, k := range n.Keys {
			for len(spread) > 0 && spread[0].Pos() < k.Pos() {
				node(spread[0], f)
				spread = spread[1:]
			}
			node(k, f)
			if i < len(n.Vals) {
				node(n.Vals[i], f)
			}
		}
		each(spread, f)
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
		each(n.Stmts, f)
	case *SqlStmt:
		sorted(f, func(f func(Node)) {
			each(n.Columns, f)
			node(n.Table, f)
			each(n.Joined, f)
			each(n.By, f)
			each(n.Sets, f)
			each(n.Tests, f)
			each(n.Data, f)
			each(n.Values, f)
			each(n.Inner, f)
			one(n.Name, f)
		})
	case *MutExpr:
		node(n.X, f)

	// Types.
	case *PrefixType:
		node(n.X, f)
	case *ArrayType:
		if n.Packed && n.Len.Pos() > n.Elem.Pos() {
			node(n.Elem, f)
			node(n.Len, f)
			break
		}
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
		each(n.Types, f)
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
		each(n.Names, f)
		each(n.Args, f)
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
		one(n.Static, f)
		one(n.Name, f)
		node(n.Type, f)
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
		before, after := cut(n.Attrs, n.Name)
		each(before, f)
		one(n.Name, f)
		node(n.Value, f)
		each(after, f)
	case *EnumDecl:
		each(n.Attrs, f)
		one(n.Name, f)
		node(n.Base, f)
		each(n.Fields, f)
	case *Field:
		// `a` of `a, b int @[c]` ends where `b` begins, and shares the rest with it.
		mine := func(o Node) {
			if o.Pos() >= n.Pos() && o.End() <= n.End() {
				f(o)
			}
		}
		before, after := cut(n.Attrs, n.Type)
		each(before, mine)
		one(n.Name, f)
		node(n.Type, mine)
		if n.Default != nil {
			before, after = cut(after, n.Default)
			each(before, mine)
			f(n.Default)
		}
		each(after, mine)
	case *StructDecl:
		each(n.Attrs, f)
		one(n.Name, f)
		params(n.TypeParams, n.Constraints, f)
		each(n.Implements, f)
		each(n.Fields, f)
		node(n.Invariant, f)
	case *InterfaceDecl:
		each(n.Attrs, f)
		one(n.Name, f)
		params(n.TypeParams, n.Constraints, f)
		var in []Node
		add := func(n Node) { in = append(in, n) }
		each(n.Embeds, add)
		each(n.Fields, add)
		each(n.Methods, add)
		slices.SortStableFunc(in, func(a, b Node) int { return a.Pos() - b.Pos() })
		each(in, f)
	case *TypeDecl:
		each(n.Attrs, f)
		one(n.Name, f)
		params(n.TypeParams, n.Constraints, f)
		each(n.Variants, f)
		node(n.Low, f)
		node(n.High, f)
	case *Contract:
		node(n.X, f)
		node(n.Msg, f)
	case *Attr:
		each(n.Uses, f)
	case *Param:
		one(n.Name, f)
		if n.Type != nil && n.Type.Pos() <= n.End() { // `a` of `a, b int` has the type of `b`
			f(n.Type)
		}
	case *FnDecl:
		before, after := cut(n.Attrs, n.Name)
		each(before, f)
		one(n.Receiver, f)
		one(n.Static, f)
		one(n.Name, f)
		params(n.TypeParams, n.Constraints, f)
		each(n.Params, f)
		if t, ok := n.Ret.(*TupleType); ok && len(n.Results) == len(t.Elems) {
			for i, x := range t.Elems {
				one(n.Results[i], f)
				f(x)
			}
		} else {
			node(n.Ret, f)
		}
		each(after, f)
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

// sorted calls f for the nodes that list gives, by their place.
func sorted(f func(Node), list func(func(Node))) {
	var all []Node
	list(func(n Node) { all = append(all, n) })
	slices.SortStableFunc(all, func(a, b Node) int { return a.Pos() - b.Pos() })
	each(all, f)
}

// cut splits attributes in those before a node and those after it.
func cut(attrs []*Attr, n Node) (before, after []*Attr) {
	i := 0
	for i < len(attrs) && attrs[i].Pos() < n.Pos() {
		i++
	}
	return attrs[:i], attrs[i:]
}

// params calls f for the type parameters and their constraints as they are in the text.
func params(names []*Ident, constraints []Expr, f func(Node)) {
	for i, id := range names {
		f(id)
		for len(constraints) > 0 && (i == len(names)-1 || constraints[0].Pos() < names[i+1].Pos()) {
			f(constraints[0])
			constraints = constraints[1:]
		}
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
// ends of a node belong to it. Of two neighbors that touch at off, the later wins, unless
// a word ends there.
func (f *File) PathTo(off int) []Node {
	path := make([]Node, 0, 16)
	var next Node
	word := off > 0 && off <= len(f.Src) && isIdent(f.Src[off-1]) && (off == len(f.Src) || !isIdent(f.Src[off]))
	pick := func(n Node) {
		if b, ok := n.(*Block); ok && next != nil && b.P == b.E {
			return // it is missing
		}
		if n.Pos() <= off && off <= n.End() && (next == nil || !word || n.Pos() < off) {
			next = n
		}
	}
	first := sort.Search(len(f.Decls), func(i int) bool { return f.Decls[i].End() >= off })
	for _, d := range f.Decls[first:] {
		if d.Pos() > off {
			break
		}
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
