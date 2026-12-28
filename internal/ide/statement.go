package ide

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// withWords is the place of what begins with a word of the language, which comes before.
const withWords = 5

// piece offers code that a function writes, under a name that shows it.
func (c *completer) piece(label string, rank int, write func(p *pen, d *draft) bool, edits ...Edit) {
	score, ok := c.fits(label, strings.ToLower(label))
	if !ok {
		return
	}
	d, p := &draft{}, c.pen(c.off)
	if !write(p, d) || p.stuck {
		return
	}
	it := &Item{Label: label, Kind: KindSnippet, Detail: strings.Join(strings.Fields(d.plain.String()), " ")}
	if it.Detail == label {
		it.Detail = ""
	}
	d.into(it)
	c.loose = append(c.loose, loose{Choice{Item: it, Edits: append(p.edits(), edits...)}, rank, score})
}

// statements offers a return with its values. After a call that may fail, it offers what to do
// then. It also finds out whether a statement begins at the place.
func (c *completer) statements() {
	line := c.src[strings.LastIndexByte(c.src[:c.start], '\n')+1 : c.start]
	rest, _, _ := strings.Cut(c.src[c.off:], "\n")
	if rest = strings.TrimSpace(rest); rest != "" && !strings.ContainsRune("}),", rune(rest[0])) {
		return
	}
	before := strings.TrimRight(line, " \t")
	if strings.HasPrefix("or", c.prefix) && len(before) < len(line) && before != "" {
		c.unhandled(c.start - (len(line) - len(before)))
	}
	if c.prefix == "" || rest != "" && rest[0] != '}' || before != "" && !strings.ContainsRune("{};", rune(before[len(before)-1])) || !c.statement() {
		return
	}
	c.begins = true // see statementWith
	if strings.HasPrefix("match", c.prefix) {
		c.matches = many
	}
	if strings.HasPrefix("return", c.prefix) {
		c.results()
	}
}

// statementWith offers the ones that a variable makes, by its type: what adds to a list, and a match
// with its branches.
func (c *completer) statementWith(o *sema.Object, t sema.Type) {
	w, pkg := c.in.World, c.in.Pkg
	switch u := w.Under(pkg, t).(type) {
	case *sema.Array:
		if o.Mut {
			c.piece(o.Name+" << ", 0, func(_ *pen, d *draft) bool { d.add(o.Spelled() + " << "); return true })
		}
	case *sema.Named:
		if c.matches == 0 {
			return
		}
		if of := w.DeclOf(pkg, u); of != nil && matchable(u, of) {
			c.matches--
			c.piece("match "+o.Name+" {}", withWords, func(p *pen, d *draft) bool { return p.match(d, o.Spelled(), of) })
		}
	}
}

// matchable reports whether a match can have a branch for each thing that t, which o declares, is.
func matchable(t *sema.Named, o *sema.Object) bool {
	return o.Kind == sema.EnumObj && !o.HasAttr("flag") || o.Kind == sema.SumObj && len(t.Args) == 0
}

// statement reports whether one begins with what is typed.
func (c *completer) statement() bool {
	for _, n := range slices.Backward(c.path) {
		if _, ok := n.(*syntax.Block); ok {
			return true
		} else if n.Pos() < c.start {
			return false
		}
	}
	return false
}

// results offers to return each thing that the function around can.
func (c *completer) results() {
	in := surroundingsOf(c.path)
	ret := c.returns(in)
	if ret == nil || in.deferred || in.lambda {
		return
	}
	give := func(what string) {
		c.piece("return "+what, withWords, func(_ *pen, d *draft) bool { d.add("return " + what); return true })
	}
	switch r := ret.(type) {
	case *sema.Result:
		if sc := c.in.ScopeAt(c.off); sc != nil {
			sc.Visible(c.off, func(o *sema.Object, t sema.Type) bool {
				if of := c.in.World.DeclOf(c.in.Pkg, t); o.Name == "err" && of != nil && of.Name == "IError" {
					give("err")
				}
				return true
			})
		}
		c.piece("return error('')", withWords, text("return error('¦')"))
		ret = r.Elem
	case *sema.Option:
		give("none")
		ret = r.Elem
	}
	if ret == sema.Void {
		return
	}
	values := []sema.Type{ret}
	if t, ok := ret.(*sema.Tuple); ok {
		values = t.Elems
	}
	p := c.pen(c.off)
	zeros := make([]string, len(values))
	for i, t := range values {
		_, named := c.in.World.Under(c.in.Pkg, t).(*sema.Named)
		if zeros[i] = p.zero(t, 0); zeros[i] == "" || zeros[i] == null && named { // V does not return nil as an interface
			return
		}
	}
	c.piece("return "+strings.Join(zeros, ", "), withWords, func(p *pen, d *draft) bool {
		d.add("return ")
		for i, t := range values {
			if i > 0 {
				d.add(", ")
			}
			d.stop(p.zero(t, 0))
		}
		return true
	})
}

// unhandled offers what to do when the value that ends at a place is not there.
func (c *completer) unhandled(end int) {
	word := end
	for word > 0 && isWord(c.src[word-1]) {
		word--
	}
	if last := c.src[end-1]; word == end && last != ')' && last != ']' || syntax.Reserved(c.src[word:end]) {
		return
	}
	v, end := near(c.s, c.file.Path, c.here(syntax.Span{P: int32(end), E: int32(end)}).Pos())
	if v == nil {
		return
	}
	path := v.in.Unit.File.PathTo(end)
	for i, n := range slices.Backward(path) {
		switch n.(type) {
		case *syntax.Ident, *syntax.Selector, *syntax.Call, *syntax.Index:
		default:
			return
		}
		t := v.in.TypeOf(n.(syntax.Expr))
		if n.End() != end || t == nil {
			continue
		}
		u := v.in.World.Under(v.in.Pkg, t)
		if x, ok := n.(*syntax.Index); ok && c.prefix != "" { // an element that is not there needs nothing, but can have it
			switch v.in.World.Under(v.in.Pkg, v.in.TypeOf(x.X)).(type) {
			case *sema.Array, *sema.Map:
				u = &sema.Option{Elem: t}
			}
		}
		switch u.(type) {
		case *sema.Option, *sema.Result:
			if _, guard := path[i-1].(*syntax.Guard); guard {
				return
			}
			_, statement := path[i-1].(*syntax.ExprStmt)
			all := c.handlers(surroundingsOf(path[:i]), u, statement)
			for i, h := range all { // in this order
				c.piece(h.before+h.value+h.after, toHandle+i-len(all), func(_ *pen, d *draft) bool { h.in(d); return true })
			}
			return
		}
	}
}
