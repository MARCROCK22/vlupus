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
	// After each `name := value`, what is offered in a new line with one of them and a dot. And
	// what `.or!` writes in the place of each `or {}`.
	tracks["values-postfix"] = rewriting((*rewriter).postfixes)
}

// accepted returns what is between two places of a text once that an item is taken, and the
// changes of the item elsewhere.
func (v *rewriter) accepted(src string, list *ide.Completion, it ide.Choice, from, to int) (text string, edits []ide.Edit) {
	text = cmp.Or(it.Insert, it.Label)
	if it.Snippet != "" && expand(it.Snippet) != text {
		v.r.bad("the snippet and the text differ", it.Label, "%s and %s", expand(it.Snippet), text)
	}
	inside := []ide.Edit{{Span: list.Replace, New: text}}
	for _, e := range it.Edits {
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
func (v *rewriter) typed(s *cache.Snapshot, path, src string, at syntax.Span, text string, keep func(ide.Choice) bool) (now string, list *ide.Completion, found []ide.Choice) {
	now = src[:at.P] + text + src[at.E:]
	list = ide.Complete(s.WithEdited(s.File(path).Edited(at.Pos(), at.End(), text), 2), path, at.Pos()+len(text))
	if list != nil {
		for _, it := range list.Items {
			if keep(it) {
				found = append(found, it)
			}
		}
	}
	return now, list, found
}

func isPiece(it ide.Choice) bool { return it.Kind == ide.KindSnippet }

// postfixes takes one of the pieces of code that follow a value and a dot.
func (v *rewriter) postfixes(path, src string) (out []*change) {
	s := v.base.WithOpen(path, src, 1)
	in := s.Check(path)
	if in == nil {
		v.r.bad("no analysis", v.c.rel(path), "")
		return nil
	}
	take := func(decl int, at syntax.Span, before, value, none string) {
		h := v.c.hash(fmt.Sprint(path, ":", at.P))
		now, list, found := v.typed(s, path, src, at, before+value+".", isPiece)
		if len(found) == 0 {
			v.r.skip("no piece of code is offered", 1)
			return
		}
		it := found[int(h)%len(found)]
		text, edits := v.accepted(now, list, it, at.Pos(), at.Pos()+len(before+value)+1)
		if it.Label == "append!" { // the element is to be written
			_, more, fit := v.typed(s, path, src, at, text, func(it ide.Choice) bool { return it.Fits })
			if len(fit) == 0 {
				v.r.skip("nothing is known to fit in the list", 1)
				return
			}
			next, others := v.accepted(src[:at.P]+text+src[at.E:], more, fit[int(h)%min(3, len(fit))], at.Pos(), at.Pos()+len(text))
			text, edits = next, append(edits, others...)
		}
		out = append(out, &change{what: it.Label, path: path, Span: at, text: text, none: none, edits: edits, decl: decl})
	}
	for _, d := range in.Unit.File.Decls {
		var in []syntax.Node
		syntax.Walk(d, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.Attr:
				return false
			case *syntax.Block:
				for _, x := range n.Stmts {
					if x, ok := x.(*syntax.DefineStmt); ok && len(x.Vars) == 1 && len(x.Rhs) == 1 {
						end := int32(x.End())
						value := src[x.Rhs[0].Pos():x.Rhs[0].End()]
						if _, call := x.Rhs[0].(*syntax.Call); !call || v.c.hash(fmt.Sprint(path, end))%2 == 0 {
							value = src[x.Vars[0].Name.Pos():x.Vars[0].Name.End()]
						}
						take(d.Pos(), syntax.Span{P: end, E: end}, "\n", value, "\nvjudge_none")
					}
				}
			case *syntax.OrExpr:
				if !slices.ContainsFunc(in, func(m syntax.Node) bool { return m.Pos() <= n.Pos() && n.End() <= m.End() }) {
					in = append(in, n)
					at := syntax.Span{P: int32(n.X.Pos()), E: int32(n.End())}
					value := src[n.X.Pos():n.X.End()]
					take(d.Pos(), at, "", value, "vjudge_none")
				}
			}
			return true
		})
	}
	return out
}
