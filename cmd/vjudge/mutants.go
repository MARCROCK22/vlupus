package main

import (
	"fmt"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// mutants lists the changes to a function that should be errors: every name is changed
// into one that does not exist, and each call, assignment, match and so on is broken in
// the ways that people break them.
func mutants(in *sema.Info, d *syntax.FnDecl) (out []mutant) {
	src := in.Unit.File.Src
	other := stranger(in.Unit.Path)
	stmt := d.Sig
	add := func(kind string, from, to int, text string) {
		out = append(out, mutant{kind: kind, where: syntax.Span{P: int32(from), E: int32(to)}, text: text, stmt: stmt})
	}
	unmut := func(what string, n syntax.Node, name *syntax.Ident) {
		if at := strings.Index(src[n.Pos():n.End()], "mut "); at >= 0 {
			add("no mut: "+what, n.Pos()+at, n.Pos()+at+4, "")
			if name != nil {
				out[len(out)-1].about = name.Name
			}
		}
	}
	var visit func(n, parent syntax.Node)
	visit = func(n, parent syntax.Node) {
		if s, ok := n.(syntax.Stmt); ok {
			if _, ok := n.(*syntax.Block); !ok {
				defer func(was syntax.Span) { stmt = was }(stmt)
				stmt = syntax.Span{P: int32(s.Pos()), E: int32(s.End())}
			}
		}
		switch n := n.(type) {
		case *syntax.Attr:
			return
		case *syntax.Ident:
			if n != d.Name && isGiven(n, parent) {
				add("name: "+role(n, parent), n.End(), n.End(), "zz")
				m := &out[len(out)-1]
				m.name = n.Name
				if strings.HasSuffix(m.kind, "declared") {
					m.about = n.Name
				}
			}
		case *syntax.Call:
			if n.RParen < 0 {
				break
			}
			if k := len(n.Args); k == 0 {
				add("more arguments", int(n.LParen)+1, int(n.LParen)+1, "0")
			} else {
				from := int(n.LParen) + 1
				if k > 1 {
					from = n.Args[k-2].End()
				}
				add("less arguments", from, n.Args[k-1].End(), "")
				add("more arguments", n.Args[k-1].End(), n.Args[k-1].End(), ", 0")
			}
			for _, a := range n.Args {
				if a.Name == nil && !a.Mut && !a.Spread {
					add("type of an argument", a.X.Pos(), a.X.End(), other)
				}
			}
			if s, ok := n.Fn.(*syntax.Selector); ok {
				if name := private(in, s); name != "" {
					add("private name", s.Sel.Pos(), s.Sel.End(), name)
				}
			}
		case *syntax.StructLit:
			for _, f := range n.Fields {
				if !f.Spread && f.X.Pos() != int(n.LBrace) { // not the values of a list or of a map
					add("type of a field", f.X.Pos(), f.X.End(), other)
				}
			}
		case *syntax.AssignStmt:
			for _, x := range n.Rhs {
				add("type of what is assigned", x.Pos(), x.End(), other)
			}
		case *syntax.Binding:
			if n.Mut {
				unmut("variable", n, n.Name)
			}
		case *syntax.Param:
			if n.Mut {
				unmut("parameter", n, n.Name)
			}
		case *syntax.Arg:
			if n.Mut {
				unmut("argument", n, nil)
			}
		case *syntax.OrExpr:
			add("no or", n.X.End(), n.End(), "")
		case *syntax.Postfix:
			if n.Op == syntax.Question || n.Op == syntax.Not {
				add("no "+n.Op.String(), n.X.End(), n.End(), "")
			}
		case *syntax.Match:
			if !n.Comptime {
				for _, b := range n.Branches {
					what := "branch"
					if b.Else {
						what = "else"
					}
					add("no "+what+" of match", b.Pos(), b.End(), "")
				}
			}
		case *syntax.Return:
			k := len(n.Results)
			if k == 0 || n.Bare() {
				break
			}
			from := n.Results[0].Pos()
			if k > 1 {
				from = n.Results[k-2].End()
			}
			add("less results", from, n.Results[k-1].End(), "")
			add("more results", n.Results[k-1].End(), n.Results[k-1].End(), ", 0")
			for _, x := range n.Results {
				add("type of a result", x.Pos(), x.End(), other)
			}
		}
		syntax.Children(n, func(c syntax.Node) { visit(c, n) })
	}
	syntax.Children(d, func(n syntax.Node) { visit(n, d) })
	return out
}

// isGiven reports whether an identifier is a name that somebody has given.
func isGiven(n *syntax.Ident, parent syntax.Node) bool {
	if n.Name == "" || n.Name == "_" || n.Name[0] == '@' {
		return false
	}
	s, ok := parent.(*syntax.Selector)
	return !ok || s.X != syntax.Expr(n) || n.Name != "C" && n.Name != "JS"
}

// role tells where a name is written.
func role(n *syntax.Ident, parent syntax.Node) string {
	what := strings.TrimPrefix(fmt.Sprintf("%T", parent), "*syntax.")
	switch p := parent.(type) {
	case *syntax.Selector:
		if p.Sel == n {
			return "after a dot"
		}
		return "before a dot"
	case *syntax.Call:
		if p.Fn == syntax.Expr(n) {
			return "called"
		}
	case *syntax.StructLit:
		return "type of a literal"
	case *syntax.Binding:
		return "variable declared"
	case *syntax.Arg:
		if p.Name == n {
			return "field given"
		}
		return "argument"
	case *syntax.EnumVal:
		return "value of an enum"
	case *syntax.Param:
		if p.Name == n {
			return "parameter declared"
		}
		return "type of a parameter"
	}
	return "in " + what
}

// private finds a function of the module that a call names, which others cannot use.
func private(in *sema.Info, s *syntax.Selector) (name string) {
	id, ok := s.X.(*syntax.Ident)
	if !ok {
		return ""
	}
	u, m := in.UseAt(s.Sel.Pos()), in.UseAt(id.Pos())
	if u == nil || m == nil || u.Obj == nil || m.Obj == nil || u.Obj.Kind != sema.FnObj || m.Obj.Kind != sema.ModuleObj || u.Obj.Pkg == nil || u.Obj.Lang != "" || in.Pkg.SameModule(u.Obj.Pkg) {
		return ""
	}
	u.Obj.Pkg.Names(func(o *sema.Object) {
		if o.Kind == sema.FnObj && !o.Pub && o.Lang == "" && !o.Unsure && (name == "" || o.Name < name) && o.Name != "init" && o.Name != "main" {
			name = o.Name
		}
	})
	return name
}
