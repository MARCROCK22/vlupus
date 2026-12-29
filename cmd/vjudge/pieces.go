package main

import (
	"cmp"
	"fmt"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

func init() {
	// After each `name := value`, what is offered in a new line with one of them and a dot, and where
	// each function begins, with one of its parameters. And what `.or!` writes in the place of each
	// `or {}`.
	tracks["values-postfix"] = rewriting((*rewriter).postfixes)
	// What is offered in the place of each return and of each `or {}`, and in a new line with
	// a list, or for a match.
	tracks["values-statements"] = rewriting((*rewriter).statements)
	// The action that fills in a struct, in each literal and each call. Half of them lose first
	// all that they give by name.
	tracks["values-fill"] = rewriting((*rewriter).fills)
}

// accepted returns what is between two places of a text once that an item is taken, and the
// changes of the item elsewhere.
func (v *rewriter) accepted(src string, list *ide.Completion, it ide.Choice, from, to int) (text string, edits []ide.Edit) {
	text = cmp.Or(it.Insert, it.Label)
	if it.Snippet != "" && expand(it.Snippet) != text {
		v.r.bad("the snippet and the text differ", it.Label, "%s and %s", expand(it.Snippet), text)
	}
	return taken(src, append([]ide.Edit{{Span: list.Replace, New: text}}, it.Edits...), from, to)
}

// taken returns what is between two places of a text after some changes, and the changes elsewhere.
func taken(src string, all []ide.Edit, from, to int) (text string, edits []ide.Edit) {
	var inside []ide.Edit
	for _, e := range all {
		if from <= e.Span.Pos() && e.Span.End() <= to {
			inside = append(inside, e)
		} else {
			edits = append(edits, e)
		}
	}
	slices.SortFunc(inside, func(a, b ide.Edit) int { return a.Span.Pos() - b.Span.Pos() })
	var b strings.Builder
	for _, e := range inside {
		b.WriteString(src[from:e.Span.Pos()])
		b.WriteString(e.New)
		from = e.Span.End()
	}
	b.WriteString(src[from:to])
	return b.String(), edits
}

// typed writes a text in the place of a piece of a file, and completes at the end of it. keep says
// which items are of interest.
func (v *rewriter) typed(s *cache.Snapshot, path, src string, at syntax.Span, text string, keep func(*ide.Completion, int) bool) (now string, list *ide.Completion, found []ide.Choice) {
	now = src[:at.P] + text + src[at.E:]
	list = ide.Complete(s.WithEdited(s.File(path).Edited(at.Pos(), at.End(), text), 2), path, at.Pos()+len(text))
	if list != nil {
		for i, it := range list.Items {
			if keep(list, i) {
				found = append(found, it)
			}
		}
	}
	return now, list, found
}

func isPiece(list *ide.Completion, i int) bool { return list.Items[i].Kind == ide.KindSnippet }

// piece writes a text in the place of a piece of a file and takes one of the items that keep wants.
// It returns nil if there is none.
func (v *rewriter) piece(s *cache.Snapshot, path, src string, at syntax.Span, text string, keep func(*ide.Completion, int) bool) *rewrite {
	h := int(v.c.hash(fmt.Sprint(path, ":", at.P)))
	now, list, found := v.typed(s, path, src, at, text, keep)
	if len(found) == 0 {
		v.r.skip("no piece of code is offered", 1)
		return nil
	}
	it := found[h%len(found)]
	text, edits := v.accepted(now, list, it, at.Pos(), at.Pos()+len(text))
	what := it.Label
	if strings.HasSuffix(text, "<< ") { // the element is to be written
		what = "x << value"
		now, list, found = v.typed(s, path, src, at, text, func(list *ide.Completion, i int) bool {
			return list.Fits(i) && !strings.HasSuffix(list.Items[i].Snippet, "($1)$0")
		})
		if len(found) == 0 {
			v.r.skip("nothing is known to fit in the list", 1)
			return nil
		}
		next, others := v.accepted(now, list, found[h%min(3, len(found))], at.Pos(), at.Pos()+len(text))
		text, edits = next, append(edits, others...)
	}
	return &rewrite{what: what, path: path, Span: at, text: text, edits: edits}
}

// postfixes takes one of the pieces of code that follow a value and a dot.
func (v *rewriter) postfixes(path, src string) (out []*rewrite) {
	s := v.base.WithOpen(path, src, 1)
	in := s.Check(path)
	if in == nil {
		v.r.bad("no analysis", v.c.rel(path), "")
		return nil
	}
	take := func(decl, depth int, at syntax.Span, before, value, none string) *rewrite {
		x := v.piece(s, path, src, at, before+value+".", isPiece)
		if x != nil {
			x.none, x.decl, x.depth = none, decl, depth
			out = append(out, x)
		}
		return x
	}
	// ends makes a return take the place of what is after it in its block, which nothing can reach.
	ends := func(x *rewrite, list []syntax.Stmt) bool {
		if x == nil || x.what != "return!" || len(list) == 0 || list[len(list)-1].End() <= x.End() {
			return false
		}
		x.E = int32(list[len(list)-1].End())
		return true
	}
	var walk func(n syntax.Node, decl, depth int)
	walk = func(n syntax.Node, decl, depth int) {
		switch n := n.(type) {
		case *syntax.Attr:
			return
		case *syntax.FnDecl:
			params := n.Params
			if n.Receiver != nil {
				params = append(slices.Clip(params), n.Receiver)
			}
			if len(params) > 0 && n.Body != nil && src[n.Body.Pos()+1] == '\n' {
				if name := params[int(v.c.hash(fmt.Sprint(path, n.Pos())))%len(params)].Name; name != nil && name.Name != "_" {
					at := int32(n.Body.Pos() + 1)
					if ends(take(decl, depth, syntax.Span{P: at, E: at}, "\n", src[name.Pos():name.End()], "\nvjudge_none"), n.Body.Stmts) {
						depth++
					}
				}
			}
		case *syntax.Block:
			for _, m := range n.Stmts {
				walk(m, decl, depth)
				x, ok := m.(*syntax.DefineStmt)
				if !ok || len(x.Vars) != 1 || len(x.Rhs) != 1 {
					continue
				}
				end := int32(x.End())
				value := src[x.Rhs[0].Pos():x.Rhs[0].End()]
				if _, call := x.Rhs[0].(*syntax.Call); !call || v.c.hash(fmt.Sprint(path, end))%2 == 0 {
					value = src[x.Vars[0].Name.Pos():x.Vars[0].Name.End()]
				}
				if ends(take(decl, depth, syntax.Span{P: end, E: end}, "\n", value, "\nvjudge_none"), n.Stmts) {
					depth++
				}
			}
			return
		case *syntax.OrExpr:
			at := syntax.Span{P: int32(n.X.Pos()), E: int32(n.End())}
			if take(decl, depth, at, "", src[n.X.Pos():n.X.End()], "vjudge_none") != nil {
				depth++
			}
		}
		syntax.Children(n, func(m syntax.Node) { walk(m, decl, depth) })
	}
	for _, d := range in.Unit.File.Decls {
		walk(d, d.Pos(), 0)
	}
	return out
}

// statements takes one of those that are offered in the place of others, and after them.
func (v *rewriter) statements(path, src string) (out []*rewrite) {
	s := v.base.WithOpen(path, src, 1)
	in := s.Check(path)
	if in == nil {
		v.r.bad("no analysis", v.c.rel(path), "")
		return nil
	}
	take := func(what string, decl, depth int, at syntax.Span, text, begins, none string) bool {
		x := v.piece(s, path, src, at, text, func(list *ide.Completion, i int) bool {
			return isPiece(list, i) && strings.HasPrefix(list.Items[i].Label, begins)
		})
		if x != nil {
			x.what, x.none, x.decl, x.depth = what, none, decl, depth
			out = append(out, x)
		}
		return x != nil
	}
	var walk func(n syntax.Node, decl, depth int)
	walk = func(n syntax.Node, decl, depth int) {
		inside := false
		switch n := n.(type) {
		case *syntax.Attr:
			return
		case *syntax.Block:
			for _, x := range n.Stmts {
				x, ok := x.(*syntax.DefineStmt)
				if !ok || len(x.Vars) != 1 || x.Vars[0].Name.Name == "_" {
					continue
				}
				at := syntax.Span{P: int32(x.End()), E: int32(x.End())}
				name := src[x.Vars[0].Name.Pos():x.Vars[0].Name.End()]
				if v.c.hash(fmt.Sprint(path, at.P))%2 == 0 {
					take("match", decl, depth, at, "\nmat", "match "+name+" ", "\nvjudge_none")
				} else {
					take("x << value", decl, depth, at, "\n"+name[:1], name+" <<", "\nvjudge_none")
				}
			}
		case *syntax.Return:
			if len(n.Results) > 0 {
				inside = take("return", decl, depth, syntax.Span{P: int32(n.Pos()), E: int32(n.End())}, "ret", "return ", "return vjudge_none")
			}
		case *syntax.OrExpr:
			inside = take("or", decl, depth, syntax.Span{P: int32(n.X.End()), E: int32(n.End())}, " o", "or {", " or { vjudge_none }")
		}
		if inside {
			depth++
		}
		syntax.Children(n, func(m syntax.Node) { walk(m, decl, depth) })
	}
	for _, d := range in.Unit.File.Decls {
		walk(d, d.Pos(), 0)
	}
	return out
}

// fills takes the action that fills in the literals and the options of the calls of a file.
func (v *rewriter) fills(path, src string) (out []*rewrite) {
	s := v.base.WithOpen(path, src, 1)
	in := s.Check(path)
	if in == nil {
		v.r.bad("no analysis", v.c.rel(path), "")
		return nil
	}
	fill := func(n syntax.Node, args []*syntax.Arg, from, to int, what, none string) *rewrite {
		now, snap := src, s
		if named := slices.IndexFunc(args, func(a *syntax.Arg) bool { return a.Name != nil || a.Spread }); named >= 0 && v.c.hash(fmt.Sprint(path, n.Pos()))%2 == 0 {
			if named > 0 {
				from = args[named-1].End()
			}
			now, snap = src[:from]+src[to:], s.WithEdited(s.File(path).Edited(from, to, ""), 2)
			what, to = what+", all of it", from
		}
		a := ide.Fill(snap, path, syntax.Span{P: int32(to), E: int32(to)})
		if a == nil || len(a.Edits) != 1 {
			v.r.skip("there is nothing to fill in", 1)
			return nil
		}
		x := &rewrite{what: what, path: path, Span: syntax.Span{P: int32(n.Pos()), E: int32(n.End())}, none: none}
		for _, edits := range a.Edits {
			x.text, x.edits = taken(now, edits, n.Pos(), n.End()+len(now)-len(src))
		}
		if slices.ContainsFunc(x.edits, func(e ide.Edit) bool { return !strings.Contains(e.New, "import ") }) {
			v.r.skip("there is nothing to fill in, but for what is around", 1)
			return nil
		}
		return x
	}
	var walk func(n syntax.Node, decl, depth int)
	walk = func(n syntax.Node, decl, depth int) {
		var x *rewrite
		switch n := n.(type) {
		case *syntax.Attr:
			return
		case *syntax.StructLit:
			if n.Type != nil && src[n.LBrace] == '{' && src[n.End()-1] == '}' {
				x = fill(n, n.Fields, int(n.LBrace)+1, n.End()-1, "a literal", "vjudge_none")
			}
		case *syntax.Call:
			if n.RParen >= 0 {
				x = fill(n, n.Args, int(n.LParen)+1, int(n.RParen), "the options of a call", "vjudge_none()")
			}
		}
		if x != nil {
			x.decl, x.depth = decl, depth
			out = append(out, x)
			depth++
		}
		syntax.Children(n, func(m syntax.Node) { walk(m, decl, depth) })
	}
	for _, d := range in.Unit.File.Decls {
		walk(d, d.Pos(), 0)
	}
	return out
}
