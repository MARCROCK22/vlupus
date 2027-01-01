package syntax

import (
	"slices"
	"strings"
)

// What functions, interfaces and structs promise, which V checks while the program runs and
// `v verify` proves.

// atWord reports whether a word of the language that is a name elsewhere comes next.
func (p *parser) atWord(words ...string) bool {
	return p.k() == Name && slices.Contains(words, p.text(p.tok()))
}

func (p *parser) atContract() bool {
	return p.peek(1).Kind != Dot && p.atWord("requires", "ensures", "decreases", "modifies")
}

// contracts parses the conditions between a signature and its body, or those in the braces of a
// method of an interface, which end with end.
func (p *parser) contracts(end Kind) (out []*Contract) {
	if !p.atContract() {
		return nil
	}
	over := func() bool { return p.k() == end || p.k() == LBrace || p.k() == EOF || p.startsDecl() }
	word, ensured := "", false
	p.withHeader(strictHeader, func() {
		for !over() {
			before, start := p.i, p.pos()
			if p.atContract() {
				t := p.next()
				word = p.text(t)
				if ensured && (word == "requires" || word == "modifies") {
					p.errorAt(t.Pos, t.End, "`"+word+"` goes before `ensures`")
				}
				ensured = ensured || word == "ensures"
				p.skipSemis()
				if over() || p.k() == Comma || p.atContract() {
					p.errorAt(t.Pos, t.End, "expected a condition after `"+word+"`")
					continue
				}
			}
			if p.k() == Semi || p.k() == Comma {
				p.next()
				continue
			}
			c := &Contract{Word: word, X: p.expr(precLowest)}
			if p.k() == Colon {
				t := p.next()
				if over() || p.k() == Comma || p.atContract() {
					p.errorAt(t.Pos, t.End, "expected the text of the message after `:`")
				} else {
					c.Msg = p.expr(precLowest)
				}
			}
			c.Span = p.span(start)
			out = append(out, c)
			if !over() && !p.nl() && p.k() != Semi && p.k() != Comma && !p.atContract() {
				p.unexpected("the end of the line")
				p.skipLine()
			}
			if p.i == before {
				break
			}
		}
	})
	return out
}

// namesResults reports whether `(lo int, hi int)` comes next, and not `(int, int)`.
func (p *parser) namesResults() bool {
	a, b := p.peek(1), p.peek(2)
	if p.k() != LParen || p.nl() || a.Kind != Name || b.Kind != Name {
		return false
	}
	s := p.text(a)
	return s != "chan" && s != "thread" && s != "map"
}

// results parses what a function returns when each value has a name, for its contracts.
func (p *parser) results(d *FnDecl) {
	start := p.next().Pos
	t := &TupleType{}
	for p.k() != RParen && p.k() != EOF && p.k() != LBrace && !p.nl() {
		id := p.name("the name of a result")
		taken := func(o *Ident) bool { return o.Name == id.Name }
		switch {
		case id.Name == "_" || id.Name == "result" || id.Name == "requires" || id.Name == "ensures" || id.Name == "map" || isBasic(id.Name):
			p.errorAt(id.P, id.E, "`"+id.Name+"` cannot be the name of a result")
		case slices.ContainsFunc(d.Results, taken):
			p.errorAt(id.P, id.E, "there is already a result `"+id.Name+"`")
		case slices.ContainsFunc(d.Params, func(q *Param) bool { return q.Name != nil && taken(q.Name) }):
			p.errorAt(id.P, id.E, "there is already a parameter `"+id.Name+"`")
		}
		d.Results = append(d.Results, id)
		if p.k() != Name || p.nl() {
			p.unexpected("the type of `" + id.Name + "`")
			break
		}
		x := p.typ()
		if s := p.src[x.Pos():x.End()]; s != "bool" && !isInteger(s) {
			p.errorAt(int32(x.Pos()), int32(x.End()), "only a `bool` or an integer can be a result with a name")
		}
		t.Elems = append(t.Elems, x)
		if !p.got(Comma) {
			break
		}
	}
	p.want(RParen)
	t.Span = p.span(start)
	if len(d.Results) < 2 {
		p.errorAt(t.P, t.E, "only a function that returns several values gives names to them")
	}
	d.Ret = t
}

// isInteger reports whether a type is one of the integers that the processor has.
func isInteger(s string) bool {
	switch s {
	case "int", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "isize", "usize":
		return true
	}
	return false
}

// pledged looks at what a function with contracts can be.
func (p *parser) pledged(d *FnDecl) {
	has := func(word string) bool {
		return slices.ContainsFunc(d.Contracts, func(c *Contract) bool { return c.Word == word })
	}
	if len(d.Results) > 0 && !has("ensures") {
		p.errorAt(int32(d.Ret.Pos()), int32(d.Ret.End()), "the results have names only for `ensures`, which this function does not have")
	}
	if len(d.Contracts) == 0 {
		return
	}
	fail := func(msg string) { p.errorAt(d.Name.P, d.Name.E, msg) }
	measured := 0
	for _, c := range d.Contracts {
		if c.Word == "decreases" {
			if measured++; measured == 2 {
				p.errorAt(c.P, c.E, "there is only one `decreases`")
			}
		}
	}
	if has("modifies") {
		if d.Ret != nil || d.Lang != "" || len(d.TypeParams) > 0 || has("decreases") {
			fail("`modifies` is for functions that return nothing, with `requires` and `ensures`")
		}
		return
	}
	for _, a := range d.Attrs {
		switch strings.Trim(a.Text(p.src), "@[] \t") {
		case "inline", "never_panics", "total", "no_io", "no_nan":
		default:
			p.errorAt(a.P, a.E, "a function with contracts cannot have this attribute")
		}
	}
	switch {
	case d.Receiver != nil:
		fail("a method has contracts only with `modifies`")
	case d.Lang != "" || d.Static != nil:
		fail("this function cannot have contracts")
	case len(d.TypeParams) > 0:
		fail("a function with type parameters cannot have contracts")
	}
	if d.Ret != nil && d.Results == nil && !pledgeable(d.Ret) {
		p.errorAt(int32(d.Ret.Pos()), int32(d.Ret.End()), "a function with contracts returns an ordinary value, or several with names")
	}
	p.pledges(d.Params)
}

// pledges looks at the parameters of a function with contracts.
func (p *parser) pledges(list []*Param) {
	for _, q := range list {
		switch {
		case q.Name == nil || q.Name.Name == "_" || q.Mut || q.Kind != 0 || !pledgeable(q.Type):
			p.errorAt(q.P, q.E, "a function with contracts takes ordinary values, with a name each, which are not `mut`")
		case q.Name.Name == "result" || q.Name.Name == "requires" || q.Name.Name == "ensures":
			p.errorAt(q.Name.P, q.Name.E, "`"+q.Name.Name+"` has another meaning in a function with contracts")
		}
	}
}

// pledgeable reports whether contracts can talk about values of a type: not about references,
// options nor functions.
func pledgeable(x Expr) bool {
	switch x := x.(type) {
	case *PrefixType, *TupleType, *FnType, *ChanType:
		return false
	case *Ident:
		return x.Name != "voidptr" && x.Name != "charptr" && x.Name != "byteptr"
	case *Selector:
		id, ok := x.X.(*Ident)
		return !ok || id.Name != "C"
	}
	return true
}

// spec looks at a function that only contracts call.
func (p *parser) spec(d *FnDecl) {
	fail := func(n Node, msg string) { p.errorAt(int32(n.Pos()), int32(n.End()), msg) }
	switch {
	case d.Receiver != nil || d.Static != nil || d.Lang != "" || len(d.TypeParams) > 0:
		fail(d.Name, "a `spec fn` is an ordinary function, without a receiver nor type parameters")
	case d.Ret == nil || p.src[d.Ret.Pos():d.Ret.End()] != "bool":
		fail(d.Name, "a `spec fn` returns a `bool`")
	case d.Name.Name == "result" || d.Name.Name == "requires" || d.Name.Name == "ensures":
		fail(d.Name, "`"+d.Name.Name+"` cannot be the name of a `spec fn`")
	case d.Body == nil:
		fail(d.Name, "a `spec fn` needs its body")
	default:
		if len(d.Body.Stmts) == 1 {
			if r, ok := d.Body.Stmts[0].(*Return); ok && len(r.Results) == 1 {
				break
			}
		}
		fail(d.Name, "the body of a `spec fn` is only `return` and a condition")
	}
	p.pledges(d.Params)
}

// onlyMethods reports what a `spec interface` has apart from methods, or that it has none.
func (p *parser) onlyMethods(d *InterfaceDecl) {
	for _, x := range d.Embeds {
		p.errorAt(int32(x.Pos()), int32(x.End()), "a `spec interface` only has methods")
	}
	for _, f := range d.Fields {
		p.errorAt(f.P, f.E, "a `spec interface` only has methods")
	}
	if len(d.Embeds)+len(d.Fields)+len(d.Methods) == 0 {
		p.errorAt(d.Name.P, d.Name.E, "a `spec interface` needs a method")
	}
}

// invariant parses what the fields of a struct always satisfy, in the line where it ends.
// late is whether V only looks while the program runs.
func (p *parser) invariant() (x Expr, late bool) {
	if p.nl() || !p.atWord("invariant", "static_predicate", "dynamic_predicate") {
		return nil, false
	}
	late = p.text(p.next()) == "dynamic_predicate"
	return p.expr(precLowest), late
}

// bound parses one end of the range in `type Percent = int in 0..100`.
func (p *parser) bound() Expr {
	start := p.pos()
	minus := p.got(Minus)
	var x Expr
	if p.k() == Number {
		t := p.next()
		if s := p.text(t); strings.Trim(s, "0123456789") != "" || len(strings.TrimLeft(s, "0")) > 10 {
			p.errorAt(t.Pos, t.End, "expected a decimal number of 32 bits")
		}
		x = &Lit{exprNode{Span{t.Pos, t.End}}, Number, p.text(t)}
	} else {
		return p.bad("a number")
	}
	if minus {
		x = &Unary{exprNode{p.span(start)}, Minus, x}
	}
	return x
}
