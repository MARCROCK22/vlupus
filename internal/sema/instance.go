package sema

import (
	"maps"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file reads a generic function with a type in the place of each type parameter. What is
// wrong with some of the types that a constraint allows is wrong with the function.

// readAs reads the function d, whose type parameters are what bound says, and returns what is
// wrong in its body and the generic functions that it calls.
func (c *checker) readAs(d *syntax.FnDecl, bound map[string]Type) ([]Diag, []request) {
	q, e := *c, *c.env
	e.c, q.env, q.imports = &q, &e, nil
	e.given = bound
	q.unlimited = len(d.Constraints) == 0 && c.receiverLimits(d) == nil
	q.lax, q.raw, q.asks = true, nil, false
	q.info = &part{in: c.info.in, span: c.info.span, stmts: c.info.stmts}
	q.fnDecl(d)
	return slices.DeleteFunc(q.info.diags, func(g Diag) bool { return g.Severity != Error || g.Span.P < d.Body.P || g.Span.E > d.Body.E }), q.info.asks
}

// maxInstances is how many combinations of types a function is read with. If there are more, they
// are only some, as V does: those where each two type parameters are each two of their types, and
// one for each way that its $if can go.
const maxInstances = 256

// asInstances checks the body of d with the types that the constraints of its type parameters
// allow, if all have one.
func (c *checker) asInstances(d *syntax.FnDecl, r *reading) {
	if len(r.params) == 0 {
		return
	}
	options := make([][]Type, len(r.params))
	for i, p := range r.params {
		l := r.first[p]
		if l == nil || l.endless {
			return
		}
		if options[i] = l.types; l.face != nil {
			options[i] = append([]Type{l.face}, r.asked(c, p, l)...)
		}
		if len(options[i]) == 0 || slices.ContainsFunc(options[i], func(t Type) bool { return t == nil }) {
			return
		}
	}
	places := statementsIn(d.Body)
	wrong := map[syntax.Span]bool{} // where something has been said
	for _, g := range c.info.diags {
		if g.Severity == Error {
			wrong[places.around(g.Span)] = true
		}
	}
	type fault struct {
		Diag
		types []map[int]bool // of the options of each type parameter, those with it
	}
	var faults []*fault
	for _, row := range combine(options, r.ways(c, options)) {
		bound := make(map[string]Type, len(row))
		for i, p := range r.params {
			bound[p] = options[i][row[i]]
		}
		diags, _ := c.readAs(d, closed(bound))
		for _, g := range diags {
			if wrong[places.around(g.Span)] {
				continue
			}
			i := slices.IndexFunc(faults, func(f *fault) bool { return f.Span == g.Span })
			if i < 0 {
				i = len(faults)
				f := &fault{Diag: g}
				for range row {
					f.types = append(f.types, map[int]bool{})
				}
				faults = append(faults, f)
			}
			if faults[i].Msg == g.Msg {
				for j, k := range row {
					faults[i].types[j][k] = true
				}
			}
		}
	}
	for _, f := range faults {
		var when []string
		for i, p := range r.params {
			if n := len(f.types[i]); n < len(options[i]) || len(options[i]) == 1 && r.first[p].face != nil {
				when = append(when, c.when(p, r.first[p], options[i], f.types[i]))
			}
		}
		if len(when) > 0 {
			f.Msg += ", when " + strings.Join(when, " and ")
		}
		c.tell(f.Diag)
	}
}

// when says that the type parameter p is one of those of options that some has.
func (c *checker) when(p string, l *limit, options []Type, some map[int]bool) string {
	var with, without []string
	for i, t := range options {
		if name := "`" + c.fmt(t) + "`"; some[i] {
			with = append(with, name)
		} else {
			without = append(without, name)
		}
	}
	switch {
	case l.face != nil && some[0]:
		return "`" + p + "` is any type that implements `" + c.fmt(l.by) + "`"
	case len(without) == 1 && len(with) > 1:
		return "`" + p + "` is not " + without[0]
	case len(without) > 0 && len(without) < len(with):
		return "`" + p + "` is neither " + strings.Join(without[:len(without)-1], ", ") + " nor " + without[len(without)-1]
	}
	return "`" + p + "` is " + orList(with)
}

// closed returns bound where the types name none of the other type parameters: for [C Shelf[T], T
// Named], C is a Shelf[Named].
func closed(bound map[string]Type) map[string]Type {
	out := bound
	for range bound {
		if !slices.ContainsFunc(slices.Collect(maps.Values(out)), func(t Type) bool { return has(t, isParam) }) {
			break
		}
		next := make(map[string]Type, len(out))
		for p, t := range out {
			others := make(map[string]Type, len(bound))
			for o, is := range bound {
				if o != p {
					others[o] = is
				}
			}
			next[p] = subst(t, others)
		}
		out = next
	}
	return out
}

// statements are those of a function, blocks in others included.
type statements []syntax.Span

func statementsIn(b *syntax.Block) (out statements) {
	syntax.Walk(b, func(n syntax.Node) bool {
		if b, ok := n.(*syntax.Block); ok {
			for _, s := range b.Stmts {
				out = append(out, syntax.Span{P: int32(s.Pos()), E: int32(s.End())})
			}
		}
		return true
	})
	return out
}

// around returns the innermost one that holds at.
func (s statements) around(at syntax.Span) (in syntax.Span) {
	for _, x := range s {
		if x.P <= at.P && at.E <= x.E && (in.E == 0 || x.E-x.P <= in.E-in.P) {
			in = x
		}
	}
	return in
}

// tests returns the tests of the conditions of d, as they have been read, about the type
// parameter p.
func (r *reading) tests(p string) (out []typeTest) {
	for _, t := range r.conds {
		for _, all := range t.any {
			for _, one := range all {
				if one.param == p {
					out = append(out, one)
				}
			}
		}
	}
	return out
}

// asked returns the types that some $if asks the type parameter p for, of those that l allows.
func (r *reading) asked(c *checker, p string, l *limit) (out []Type) {
	for _, t := range r.tests(p) {
		for _, is := range t.types {
			if !same(is, l.face) && !slices.ContainsFunc(out, func(o Type) bool { return same(o, is) }) && c.accepts(l, is) {
				out = append(out, is)
			}
		}
	}
	return out
}

// ways puts together the options of each type parameter that no $if tells apart.
func (r *reading) ways(c *checker, options [][]Type) [][][]int {
	out := make([][][]int, len(options))
	for i, p := range r.params {
		tests := r.tests(p)
		at := map[string]int{}
		for k, t := range options[i] {
			var marks strings.Builder
			for _, one := range tests {
				is, ok := c.those(r.first[p], one)
				if ok && slices.ContainsFunc(is, func(o Type) bool { return same(o, t) }) {
					marks.WriteByte('1')
				} else {
					marks.WriteByte('0')
				}
			}
			g, ok := at[marks.String()]
			if !ok {
				g = len(out[i])
				at[marks.String()] = g
				out[i] = append(out[i], nil)
			}
			out[i][g] = append(out[i][g], k)
		}
	}
	return out
}

// combine returns which of the options to take for each type parameter, in every combination
// while there are few. Otherwise ways has groups of them.
func combine(options [][]Type, ways [][][]int) (rows [][]int) {
	all := make([][]int, len(options))
	total := 1
	for i, list := range options {
		for k := range list {
			all[i] = append(all[i], k)
		}
		total = min(total*len(list), maxInstances+1)
	}
	if total <= maxInstances {
		return every(all)
	}
	rows = some(all)
	seen := map[string]bool{}
	key := func(row []int) string {
		b := make([]byte, 0, 2*len(row))
		for _, k := range row {
			b = append(b, byte(k), byte(k>>8))
		}
		return string(b)
	}
	for _, row := range rows {
		seen[key(row)] = true
	}
	groups, paths := make([][]int, len(ways)), 1
	for i, w := range ways {
		for k := range w {
			groups[i] = append(groups[i], k)
		}
		paths = min(paths*len(w), maxInstances+1)
	}
	var more [][]int
	if paths > maxInstances { // the first type of each group stands for it
		for _, row := range some(groups) {
			for i, g := range row {
				row[i] = ways[i][g][0]
			}
			more = append(more, row)
		}
	} else {
		for _, path := range every(groups) {
			lists := make([][]int, len(path))
			for i, g := range path {
				lists[i] = ways[i][g]
			}
			more = append(more, some(lists)...)
			if len(more) > 4*maxInstances {
				break
			}
		}
	}
	for _, row := range more {
		if k := key(row); !seen[k] {
			seen[k] = true
			rows = append(rows, row)
		}
	}
	return rows
}

// some returns rows with one of each list: all of them if they are few, or else those where each
// two lists have each two of their values, or one list after the other.
func some(lists [][]int) [][]int {
	total := 1
	for _, l := range lists {
		total = min(total*len(l), maxInstances+1)
	}
	if total <= maxInstances || len(lists) < 2 {
		return every(lists)
	}
	if rows := pairs(lists); len(rows) <= maxInstances {
		return rows
	}
	first := make([]int, len(lists))
	for i, l := range lists {
		first[i] = l[0]
	}
	rows := [][]int{first}
	for i, l := range lists {
		for _, v := range l[1:] {
			row := slices.Clone(first)
			row[i] = v
			rows = append(rows, row)
		}
	}
	return rows
}

// every returns all the rows with one of each list.
func every(lists [][]int) [][]int {
	rows := [][]int{nil}
	for _, l := range lists {
		var next [][]int
		for _, row := range rows {
			for _, v := range l {
				next = append(next, append(slices.Clip(slices.Clone(row)), v))
			}
		}
		rows = next
	}
	return rows
}

// pairs returns rows where each two lists meet with each two of their values.
func pairs(lists [][]int) (rows [][]int) {
	type pair struct{ i, a, j, b int }
	left := map[pair]bool{}
	for i := range lists {
		for j := i + 1; j < len(lists); j++ {
			for _, a := range lists[i] {
				for _, b := range lists[j] {
					left[pair{i, a, j, b}] = true
				}
			}
		}
	}
	meets := func(row []int, j, v int) (n int) { // how many new ones v brings to a row
		for i, a := range row[:j] {
			if left[pair{i, a, j, v}] {
				n++
			}
		}
		return n
	}
	for _, a := range lists[0] {
		for _, b := range lists[1] {
			for first := true; first || len(rows) <= maxInstances; first = false {
				row := []int{a, b}
				fresh := meets(row, 1, b)
				for j := 2; j < len(lists); j++ {
					best, most := lists[j][len(rows)%len(lists[j])], -1
					for _, v := range lists[j] {
						if n := meets(row, j, v); n > most {
							best, most = v, n
						}
					}
					fresh += most
					row = append(row, best)
				}
				if fresh == 0 {
					break
				}
				for j := range row {
					for i := range j {
						delete(left, pair{i, row[i], j, row[j]})
					}
				}
				rows = append(rows, row)
			}
		}
	}
	return rows
}

// holds tells whether the condition of a $if is true, with a type for each type parameter.
func (c *checker) holds(x syntax.Expr) project.Truth {
	switch x := x.(type) {
	case nil:
		return project.Yes
	case *syntax.Paren:
		return c.holds(x.X)
	case *syntax.Unary:
		if x.Op == syntax.Not {
			return not(c.holds(x.X))
		}
	case *syntax.Binary:
		switch x.Op {
		case syntax.AndAnd, syntax.OrOr:
			ends := project.No // what tells by itself
			if x.Op == syntax.OrOr {
				ends = project.Yes
			}
			if a := c.holds(x.X); a == ends || a == project.Maybe {
				return a
			}
			return c.holds(x.Y)
		case syntax.KwIs, syntax.NotIs, syntax.KwIn, syntax.NotIn:
			t := typeTest{not: x.Op == syntax.NotIs || x.Op == syntax.NotIn}
			list := []syntax.Expr{x.Y}
			if a, ok := x.Y.(*syntax.ArrayLit); ok && (x.Op == syntax.KwIn || x.Op == syntax.NotIn) {
				list = a.Elems
			}
			if !c.typesIn(list, &t) {
				return project.Maybe
			}
			return c.is(c.typeAsked(x.X), t)
		}
	}
	return condTruth(x, c.w.Target)
}

func not(t project.Truth) project.Truth {
	switch t {
	case project.Yes:
		return project.No
	case project.No:
		return project.Yes
	}
	return t
}

// typeAsked returns the type that a $if asks about with x: a type, or a variable of it.
func (c *checker) typeAsked(x syntax.Expr) Type {
	id, ok := x.(*syntax.Ident)
	if f := c.field; f.name != "" && path(x) == f.name+".typ" {
		return f.t
	}
	if !ok {
		return nil
	}
	if t := c.given[id.Name]; t != nil {
		return t
	}
	if o, _ := c.local(Plain(id.Name)); o != nil {
		if t, ok := c.castOf(o.Name); ok {
			return t
		}
		return o.Type
	}
	return nil
}

// alike reports whether a and b may be the same type for V without being it: one is made of an
// alias, or is a list with a length.
func (c *checker) alike(a, b Type) bool {
	if _, fixed := b.(*Fixed); fixed {
		_, list := a.(*Array)
		return list
	}
	aliased := func(t Type) bool {
		_, o := c.declOf(t)
		return o != nil && o.Kind == AliasObj
	}
	return has(a, aliased) || has(b, aliased)
}

// is tells whether the type is holds t.
func (c *checker) is(is Type, t typeTest) project.Truth {
	if !known(is) {
		return project.Maybe
	}
	found, sure := false, true
	for _, g := range t.groups {
		in := c.inGroup(is, g)
		found, sure = found || in == project.Yes, sure && in != project.Maybe
	}
	own := c.w.unaliased(c.pkg, is)
	for _, want := range t.types {
		if !known(want) {
			return project.Maybe
		}
		if n, o := c.iface(want); o != nil {
			if _, d := c.declOf(own); !isRawPointer(own) && (d == nil || d.Kind != SumObj) {
				found = found || c.implements(n, o, is)
			}
			continue
		}
		want = c.w.unaliased(c.pkg, want)
		found = found || same(want, own)
		sure = sure && !(c.unlimited && c.alike(want, own))
	}
	switch {
	case !found && !sure:
		return project.Maybe
	case found != t.not:
		return project.Yes
	}
	return project.No
}
