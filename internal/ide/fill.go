package ide

import (
	"cmp"
	"maps"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// perLine is how many entries a list can have before each of them gets its own line.
const perLine = 3

// Fill returns the change that gives all the fields that are missing in the literal around span,
// or in the options of the call: a variable with the name and the type of the field, or else the
// value that it has already. It is nil if there is nothing to give.
func Fill(s *cache.Snapshot, path string, span syntax.Span) *Action {
	v, at := near(s, path, span.Pos())
	if v == nil {
		return nil
	}
	end := at + span.End() - span.Pos()
	nodes := v.in.Unit.File.PathTo(at)
	for _, n := range nodes {
		switch n.(type) {
		case *syntax.Attr:
			return nil
		case *syntax.StringLit:
			if n.Pos() < at && at < n.End() {
				return nil
			}
		}
	}
	for i, n := range slices.Backward(nodes) {
		if n.End() < end {
			continue
		}
		var a *Action
		switch n := n.(type) {
		case *syntax.StructLit:
			a = v.fillLiteral(n, nodes[:i], at)
		case *syntax.Call:
			if int(n.LParen) < at && end <= int(n.RParen) {
				a = v.fillOptions(n, nodes[:i], at)
			}
		case *syntax.Block:
			return nil
		}
		if a != nil {
			return a
		}
	}
	return nil
}

func (v *view) fillLiteral(n *syntax.StructLit, path []syntax.Node, at int) *Action {
	src := v.in.Unit.File.Src
	if n.Type == nil || int(n.LBrace) < n.Pos() || src[n.LBrace] != '{' || src[n.End()-1] != '}' {
		return nil
	}
	if slices.ContainsFunc(n.Fields, func(a *syntax.Arg) bool { return a.Name == nil }) {
		return nil
	}
	return v.fill(v.typeOf(n), n.Fields, int(n.LBrace)+1, n.End()-1, path, at, false)
}

// typeOf returns the type of a literal: Circle for the one in Shape(Circle{}).
func (v *view) typeOf(n *syntax.StructLit) sema.Type {
	t := v.said(n)
	if n.Type != nil {
		if own, ok := sema.AsType(v.said(n.Type)); ok && v.in.World.DeclOf(v.in.Pkg, own) != v.in.World.DeclOf(v.in.Pkg, t) {
			return own
		}
	}
	return t
}

func (v *view) fillOptions(n *syntax.Call, path []syntax.Node, at int) *Action {
	ci := v.in.WrittenCall(at)
	if ci == nil || ci.Call != n || ci.Fn == nil || ci.Fn.Variadic || ci.Obj == nil || ci.Obj.Lang != "" {
		return nil
	}
	pos := 0
	for i, a := range n.Args {
		if a.Spread || a.Name == nil && pos < i {
			return nil
		}
		if a.Name == nil {
			pos++
		}
	}
	// Only the last parameter can be left to them.
	if pos != len(ci.Fn.Shown().Params)-1 {
		return nil
	}
	return v.fill(v.in.World.OptionsOf(v.in.Pkg, ci.Fn, pos), n.Args, int(n.LParen)+1, int(n.RParen), path, at, generic(v.in.World, ci.Obj))
}

// fill gives the fields of t that are not in given, which is what there is between two places. infers
// tells that V finds out from them what a generic function works with.
func (v *view) fill(t sema.Type, given []*syntax.Arg, from, to int, path []syntax.Node, at int, infers bool) *Action {
	w, pkg := v.in.World, v.in.Pkg
	n, ok := w.Under(pkg, t).(*sema.Named)
	if !ok {
		return nil
	}
	o := w.DeclOf(pkg, n)
	if o == nil || o.Kind != sema.StructObj || isUnion(o) || len(n.Args) < len(o.TypeParams()) || !sema.Known(n, v.in.TypeParamsAt(at)...) {
		return nil
	}
	have := map[string]bool{}
	for _, a := range given {
		if a.Name == nil {
			continue
		}
		if u := v.in.UseAt(a.Name.Pos()); u == nil || u.Obj == nil { // it is another struct with that name, for some flag
			return nil
		}
		have[sema.Plain(a.Name.Name)] = true
	}
	all := maps.Clone(have) // those that it will have
	vars := v.variables(path, at)
	p := v.pen(at)
	var items []string
	for _, m := range w.Fields(pkg, t) {
		if m.Obj == nil || have[m.Name] || m.Obj.HasAttr("deprecated") || !v.in.Unit.Sets(w, pkg, t, m.Obj) || v.holds(m, have, 0) {
			continue
		}
		before := *p
		value := p.missing(m, vars[m.Name], infers, o.HasAttr("heap"))
		if value == "" {
			*p = before
			continue
		}
		items = append(items, literalName(m)+": "+value)
		all[m.Name] = true
	}
	if len(items) == 0 || len(w.Needs(pkg, t, all)) > 0 { // V would still refuse it
		return nil
	}
	e := entries(v.in.Unit.File.Src, from, to, given, items)
	e.Span = v.here(e.Span)
	return &Action{Title: "Fill " + v.fmt(t), Edits: map[*cache.File][]Edit{v.file: append(p.edits(), e)}}
}

// missing writes what a literal gives to the field m, "" if it is better to leave it out. local
// is the variable with its name, and heap tells that the struct is never in the stack.
func (p *pen) missing(m sema.Member, local variable, infers, heap bool) string {
	w, pkg := p.in.World, p.in.Pkg
	if infers && !sema.Known(m.Type, p.params...) {
		return ""
	}
	_, reference := w.Under(pkg, m.Type).(*sema.Pointer)
	if local.typ != nil && (sema.Same(m.Type, local.typ) || !infers && w.Fits(pkg, m.Type, local.typ)) {
		if reference && local.lent && !heap {
			return "unsafe { " + literalName(m) + " }"
		}
		return literalName(m)
	}
	if f, ok := m.Obj.Node.(*syntax.Field); ok && f.Default != nil {
		if !constant(f.Default) {
			return ""
		}
		if nothing, ok := f.Default.(*syntax.Lit); reference || ok && nothing.Kind == syntax.KwNil { // V takes a 0 or a nil only where it is declared
			return null
		}
		return m.Obj.Unit.File.Src[f.Default.Pos():f.Default.End()]
	}
	value := p.zero(m.Type, 0)
	if infers && (value == "[]" || value == "{}" || value == "none") {
		return ""
	}
	if strings.HasPrefix(value, ".") && w.DeclOf(pkg, w.Under(pkg, m.Type)).HasAttr("flag") { // it has no name for none of them
		return ""
	}
	return value
}

// constant reports whether x is the same in any file.
func constant(x syntax.Expr) bool {
	switch x := x.(type) {
	case *syntax.Lit, *syntax.EnumVal:
		return true
	case *syntax.StringLit:
		return len(x.Parts) == 0
	case *syntax.Unary:
		return x.Op == syntax.Minus && constant(x.X)
	case *syntax.ArrayLit:
		return !slices.ContainsFunc(x.Elems, func(e syntax.Expr) bool { return !constant(e) })
	}
	return false
}

func isUnion(o *sema.Object) bool {
	d, ok := o.Node.(*syntax.StructDecl)
	return ok && d.Union
}

// holds reports whether one of the fields of m, a struct that is embedded, is in have. V takes
// either them or the struct.
func (v *view) holds(m sema.Member, have map[string]bool, depth int) bool {
	return m.Obj.Kind.IsType() && depth < 8 && slices.ContainsFunc(v.in.World.Fields(v.in.Pkg, m.Type), func(x sema.Member) bool {
		return have[x.Name] || x.Obj != nil && v.holds(x, have, depth+1)
	})
}

// variable is one that can be used at a place. lent is for a reference of who calls the function.
type variable struct {
	typ  sema.Type
	lent bool
}

// variables returns those that can be used at a place, which path leads to.
func (v *view) variables(path []syntax.Node, at int) map[string]variable {
	out := map[string]variable{}
	late := defining(path, at, 0)
	if sc := v.in.ScopeAt(at); sc != nil {
		written := v.in.WrittenLocals(at)
		sc.Visible(at, func(o *sema.Object, t sema.Type) bool {
			if o.Kind.IsType() || o.Shared() || slices.ContainsFunc(late, func(s syntax.Span) bool { return s.P <= o.Span.P && o.Span.P < s.E }) {
				return false
			}
			out[o.Name] = variable{cmp.Or(written[o.Span], t), v.lent(path, o, t)}
			return true
		})
	}
	return out
}

// lent reports whether o, of type t, is a parameter with a reference that V does not let the
// function keep: it may be of something in the stack of who calls.
func (v *view) lent(path []syntax.Node, o *sema.Object, t sema.Type) bool {
	p, ok := t.(*sema.Pointer)
	if !ok || o.Kind != sema.ParamObj || o.Mut || slices.ContainsFunc(path, func(n syntax.Node) bool {
		d, ok := n.(*syntax.FnDecl)
		_, unsafe := n.(*syntax.Unsafe)
		return unsafe || ok && d.Receiver != nil && d.Receiver.Name.Pos() == o.Span.Pos()
	}) {
		return false
	}
	n, ok := v.in.World.Under(v.in.Pkg, p.Elem).(*sema.Named)
	if !ok {
		return false
	}
	d := v.in.World.DeclOf(v.in.Pkg, n)
	return d != nil && d.Kind == sema.StructObj && !d.HasAttr("heap")
}

// entries returns the change that adds items to a list that takes up what is between two places
// of src, and has given already.
func entries(src string, from, to int, given []*syntax.Arg, items []string) Edit {
	line := src[strings.LastIndexByte(src[:from], '\n')+1 : from]
	margin := line[:len(line)-len(strings.TrimLeft(line, " \t"))]
	inside, brace := src[from:to], src[to] == '}'
	column := "\n" + margin + "\t"
	if len(given) == 0 && strings.TrimSpace(inside) == "" {
		if len(items) > perLine || strings.Contains(inside, "\n") {
			return replace(from, to, column+strings.Join(items, column)+"\n"+margin)
		}
		text := strings.Join(items, ", ")
		if brace {
			text = " " + text + " "
		}
		return replace(from, to, text)
	}
	if last := strings.LastIndexByte(inside, '\n'); last >= 0 && strings.TrimSpace(inside[last:]) == "" { // what closes it is alone
		at := from + last + 1
		margin = src[at:to] + "\t"
		return insert(at, margin+strings.Join(items, "\n"+margin)+"\n")
	}
	if len(given) == 0 { // a comment
		return insert(to, " "+strings.Join(items, ", ")+" ")
	}
	end := given[len(given)-1].End()
	if len(given)+len(items) <= perLine || strings.Contains(inside, "\n") || strings.Contains(inside, "/*") {
		after := end
		if strings.TrimSpace(src[end:to]) == "," {
			after = to
		}
		return replace(end, after, ", "+strings.Join(items, ", "))
	}
	// The ones with a name go together.
	first := slices.IndexFunc(given, func(a *syntax.Arg) bool { return a.Name != nil })
	if first < 0 {
		return replace(end, to, ","+column+strings.Join(items, column)+"\n"+margin)
	}
	var all []string
	for _, a := range given[first:] {
		all = append(all, src[a.Pos():a.End()])
	}
	if first > 0 {
		from = given[first-1].End()
		column = "," + column
	}
	return replace(from, to, column+strings.Join(append(all, items...), "\n"+margin+"\t")+"\n"+margin)
}
