package syntax

import (
	"cmp"
	"slices"
	"strconv"
	"strings"
)

// Parse parses V source. It always returns a tree.
func Parse(src string) *File {
	f := Heads(src)
	f.Fill()
	return f
}

// errors returns all the errors by position, those of the lexer included.
func (p *parser) errors() []Error {
	all := p.errs
	if len(p.lexed)+len(p.loose) > 0 {
		all = slices.Concat(p.lexed, p.errs, p.loose)
	}
	slices.SortStableFunc(all, func(a, b Error) int { return int(a.Pos - b.Pos) })
	return all
}

// header tells how a `{` after a type name is read. In `for x in T {` it opens
// the body, in `x := T {` a struct literal.
type header uint8

const (
	noHeader     header = iota
	ifHeader            // only when attached, or when it looks like a literal
	strictHeader        // only when attached
	branchHeader        // of a branch of a match, which has no maps either
)

// around is what an expression is inside of. It all starts again inside of brackets.
type around struct {
	hdr     header
	inEnum  bool // parsing an enum field value
	inMap   bool // parsing a map literal value
	inInit  bool // a constant or field default, which a keyword on the next line ends
	inList  bool // elements of an array literal, separated by blanks
	inIndex bool // between the brackets of an index, where a range may span lines
	inArrow bool // the operand of `<-`
	inCall  bool // the arguments of a call
}

type parser struct {
	src   string
	all   string // the text that src is a part of, if it is
	toks  []Token
	i     int
	errs  []Error
	lexed []Error // what the lexer reported, by position
	loose []Error // where V says nothing
	around
	inDecls  bool // the next block holds declarations: those of a file inside `$if`
	branch   bool // the next block is that of a branch, which ends before `else` too
	flagged  bool // the next block is that of a `$if`
	inBranch int  // the token that opens the branch of the `match`, or of the `$if`, that this is in, or 0
	casts    int  // how many are around, which V does not ask to be closed
	heads    int  // how many headers and branches this is in, for whose blocks V does not ask the `{`
	// generated is set in an `@[generated]` module, where types may have any name.
	generated bool
	// translated is set in an `@[translated]` module, which c2v writes.
	translated bool
	depth      int
	closes     []int32 // the closing token of each opening one, made on demand
	// partial is set when the tokens end before the text does. beyond is set in turn
	// when something depended on what follows.
	partial, beyond bool
	// skipped is where the bodies begin that the lexer went over, and hollow what they
	// are in the tree.
	skipped []int32
	hollow  []*Block
	types   bool // a function has declared some type
	// gap is where something is missing that no token stands for, and gapAt the token
	// that was next, plus one. What is parsed then ends there.
	gap, gapAt int32
	// How many blocks of these the statement is in, counted from its function. Those of
	// unsafe count from the last defer.
	defers, unsafes int
	left            int32    // where the last operand on the left of a statement begins
	inField         bool     // the type of a field
	names           []string // of the attributes that are being parsed
	// noCasts has the tokens after an `&` where pointerCast found none. To look again, once
	// for each level of `&A[[&A[[`, would take twice as long with each of them.
	noCasts map[int]bool
	// asWords has the conditions of `$if` that are only words for V, by their first token. What
	// such a one reads after its `{` is read once more as the body.
	asWords map[int]Expr
	// decl is the first token of the declaration, and spares how many braces close nothing
	// in the one that begins before the token sparesOf.
	decl, spares, sparesOf int
	stray                  bool // a brace closes nothing outside of the declarations, or one is missing there
	// lends is set if the brace that closes an interpolation can close a body in it that has
	// none that opens it, and open when it does.
	lends, open bool
}

const (
	maxDepth = 400
	maxChain = 20000 // operators or calls in a row
)

func (p *parser) tok() Token { return p.toks[p.i] }
func (p *parser) k() Kind    { return p.toks[p.i].Kind }
func (p *parser) nl() bool   { return p.toks[p.i].NL }
func (p *parser) pos() int32 { return p.toks[p.i].Pos }
func (p *parser) prevEnd() int32 {
	if p.i == 0 {
		return 0
	}
	return p.toks[p.i-1].End
}

func (p *parser) peek(n int) Token {
	if p.i+n < len(p.toks)-1 {
		return p.toks[p.i+n]
	}
	p.beyond = p.partial
	return p.toks[len(p.toks)-1]
}

func (p *parser) next() Token {
	t := p.toks[p.i]
	if p.i < len(p.toks)-1 {
		p.i++
	}
	return t
}

func (p *parser) text(t Token) string { return p.src[t.Pos:t.End] }

func (p *parser) got(k Kind) bool {
	if p.k() == k {
		p.next()
		return true
	}
	return false
}

func (p *parser) span(from int32) Span {
	s := Span{from, max(from, p.prevEnd())}
	if int(p.gapAt) == p.i+1 {
		s.P, s.E = min(s.P, p.gap), max(s.E, p.gap)
	}
	return s
}

// forgive notes that V goes on here, and says nothing, although something is missing or left
// over.
func (p *parser) forgive() {
	from, to := p.pos(), p.tok().End
	if p.i > 0 {
		from = p.toks[p.i-1].Pos
	}
	if p.nl() {
		to = p.prevEnd()
	}
	p.loose = append(p.loose, Error{Pos: from, End: to})
}

// skip leaves out a token as V does, which says nothing, but of a `#line` that is not between
// statements.
func (p *parser) skip() {
	if t := p.tok(); t.Kind == Hash && strings.HasPrefix(p.text(t), "#line") {
		p.errorAt(t.Pos, t.End, "`#line` goes between statements")
	}
	p.forgive()
	p.next()
}

// comma takes the one after an element, which V does not ask for.
func (p *parser) comma() {
	if !p.got(Comma) {
		p.apart()
	}
}

// apart notes that something should separate the token at the cursor from the last one.
func (p *parser) apart() {
	if p.nl() {
		return
	}
	switch p.k() {
	case Semi, RBrace, RBrack, RParen, EOF:
	default:
		p.forgive()
	}
}

// missing is the span of something that should be at a place and is not.
func (p *parser) missing(at int32) Span {
	p.forgive()
	p.gap, p.gapAt = at, int32(p.i)+1
	return Span{at, at}
}

func (p *parser) missingExpr() *BadExpr { return &BadExpr{exprNode: exprNode{p.missing(p.prevEnd())}} }

// attached reports whether no blank separates the current token from the last.
func (p *parser) attached() bool { return p.i > 0 && p.pos() == p.prevEnd() }

func (p *parser) errorAt(pos, end int32, msg string) {
	// One error per place: later ones are consequences.
	if n := len(p.errs); n > 0 && p.errs[n-1].Pos == pos {
		return
	}
	if _, found := slices.BinarySearchFunc(p.lexed, pos, func(e Error, pos int32) int { return int(e.Pos - pos) }); found {
		return
	}
	p.errs = append(p.errs, Error{pos, end, msg})
}

func (p *parser) unexpected(want string) {
	t := p.tok()
	if t.Kind == EOF || t.NL && p.i > 0 {
		// The missing piece belongs at the end of the previous line.
		e := p.prevEnd()
		p.errorAt(max(0, e-1), e, "expected "+want)
		return
	}
	p.errorAt(t.Pos, t.End, "unexpected `"+p.describe(t)+"`, expected "+want)
}

func (p *parser) describe(t Token) string {
	s := p.text(t)
	if i := strings.IndexByte(s, '\n'); i >= 0 {
		s = s[:i]
	}
	if len(s) > 30 {
		s = s[:30] + "..."
	}
	return s
}

func (p *parser) want(k Kind) bool {
	if p.got(k) {
		return true
	}
	p.unexpected("`" + k.String() + "`")
	return false
}

// mark takes a mark that V does not ask for: it only tells that one is missing at the end of
// the file, if the last line does not end.
func (p *parser) mark(k Kind) {
	switch {
	case p.got(k):
	case p.k() != EOF || p.partial || strings.IndexByte(p.src[p.prevEnd():], '\n') >= 0:
		p.forgive()
	default:
		p.want(k)
	}
}

// opens takes the brace that opens a body. V does not ask for it either, but then another is
// left over at the end.
func (p *parser) opens() bool {
	if p.got(LBrace) {
		return true
	}
	n := p.peek(1).Kind
	switch {
	case p.k() == AttrOpen && n == LBrace: // it is one of the pieces of the attribute
	case p.k() == Dollar && n != Name && !n.IsKeyword(): // V leaves out the line, and the brace in it
		p.spare() // counts them
		p.spares--
	case p.k() == KwFn && n == LBrace: // it is one of the parameters of a function without a name
		p.skip()
		p.next()
		return true
	case p.spare():
		p.spares--
	case p.lends:
		p.lends, p.open = false, true
	case p.lent():
		if p.peek(p.closing(p.inBranch-p.i)+1).Kind == Dollar { // V leaves out the brace of `$else {`
			p.spares--
		}
		p.inBranch = 0
	default:
		return p.want(LBrace)
	}
	p.forgive()
	return true
}

// borrows reports whether a body may lack the brace that opens it, as another one closes it.
func (p *parser) borrows() bool { return p.spare() || p.lends || p.lent() }

// lent reports whether a body can end with the brace of the branch that it is in, as `else`
// comes later: for V that ends the branch too.
func (p *parser) lent() bool {
	if p.inBranch == 0 {
		return false
	}
	n := p.closing(p.inBranch - p.i)
	return n >= 0 && p.elseAhead(n+1)
}

// spare reports whether there are more braces that close than those that open in the
// declaration, without those that have been given to a body already.
func (p *parser) spare() bool {
	if p.sparesOf != p.decl+1 {
		p.sparesOf, p.spares = p.decl+1, 0
		i := p.decl
		for ; i < len(p.toks) && (i < p.i || !p.border(i-p.i)); i++ {
			switch p.toks[i].Kind {
			case LBrace:
				p.spares--
			case RBrace:
				p.spares++
			}
		}
		p.beyond = p.beyond || p.partial && i == len(p.toks)
	}
	return p.spares > 0
}

// begins takes the brace before the values of an enum, or before what an interface asks for.
// V does not ask for it, nor for the one that opens a body, but then does not find its end.
func (p *parser) begins() bool {
	if p.k() == LBrace || p.k() == EOF || p.startsDecl() {
		return p.want(LBrace)
	}
	p.forgive()
	return true
}

// lineEnds reports whether the token at the cursor is in another line for V, which only ends
// one after some tokens.
func (p *parser) lineEnds() bool {
	return p.nl() && (p.i == 0 || endsLine(p.toks[p.i-1].Kind))
}

// skipLine goes to the end of the line.
func (p *parser) skipLine() {
	for p.k() != Semi && p.k() != EOF && !p.lineEnds() {
		p.pass()
	}
}

// pass goes over a token that V does not look at. If it is a brace, another one is left over.
func (p *parser) pass() {
	switch p.k() {
	case LBrace:
		p.spare() // counts them
		p.spares++
	case RBrace:
		p.spare()
		p.spares--
	}
	p.next()
}

func (p *parser) skipSemis() {
	for p.k() == Semi {
		p.next()
	}
}

// within runs f as if outside of any header, as inside brackets.
func (p *parser) within(f func()) {
	old := p.around
	p.around = around{}
	f()
	p.around = old
}

func (p *parser) withHeader(h header, f func()) {
	old, li := p.hdr, p.inList
	p.hdr, p.inList = h, false
	p.heads++
	f()
	p.heads--
	p.hdr, p.inList = old, li
}

func isTypeName(s string) bool {
	s = strings.TrimLeft(s, "_")
	return s != "" && s[0] >= 'A' && s[0] <= 'Z'
}

func (p *parser) ident() *Ident {
	t := p.next()
	return &Ident{exprNode{Span{t.Pos, t.End}}, p.text(t)}
}

// name parses a name, accepting keywords, which V allows in most name positions.
func (p *parser) name(what string) *Ident {
	if k := p.k(); k == Name || k.IsKeyword() && !p.nl() {
		return p.ident()
	}
	p.unexpected(what)
	return &Ident{exprNode{p.missing(p.prevEnd())}, ""}
}

// newName is name for a type, which cannot be called like a word of the language.
func (p *parser) newName(what string) *Ident {
	if t := p.tok(); t.Kind.IsKeyword() && !t.NL {
		p.errorAt(t.Pos, t.End, "`"+p.text(t)+"` is a word of the language, expected "+what)
	}
	return p.name(what)
}

func (p *parser) indent(off int32) int {
	i := strings.LastIndexByte(p.src[:off], '\n') + 1
	n := 0
	for i < len(p.src) && (p.src[i] == '\t' || p.src[i] == ' ') {
		i++
		n++
	}
	return n
}

// atColumn0 reports whether the current token starts its line without indentation.
func (p *parser) atColumn0() bool {
	t := p.tok()
	return t.NL && (t.Pos == 0 || p.src[t.Pos-1] == '\n')
}

// border reports whether the token that is n ahead begins a declaration, to judge by
// the word that its line starts with. What brackets are closed, or what a function
// looks like, is never looked for on the other side: one mistake would otherwise change
// how all of the file is read.
func (p *parser) border(n int) bool {
	i := p.i + n
	if i >= len(p.toks) || !p.toks[i].NL || p.toks[i].Pos > 0 && p.src[p.toks[i].Pos-1] != '\n' {
		return false
	}
	switch k := p.toks[i].Kind; k {
	case KwPub, KwModule, KwGlobal: // but not `pub:`, for the fields that come next
		k := p.toks[min(i+1, len(p.toks)-1)].Kind
		return k != Colon && k != KwMut
	default:
		return mayBorder(k)
	}
}

// mayBorder reports whether a line can begin a declaration with a word like this.
func mayBorder(k Kind) bool {
	switch k {
	case KwFn, KwStruct, KwEnum, KwUnion, KwType, KwConst, KwInterface, KwImport, AttrOpen, KwPub, KwModule, KwGlobal:
		return true
	}
	return false
}

// startsDecl reports whether the current token can only start a declaration, so
// that a block missing its brace ends before it instead of swallowing the file.
func (p *parser) startsDecl() bool {
	if !p.atColumn0() {
		return false
	}
	switch p.k() {
	case KwFn:
		n := p.peek(1).Kind
		if n == Name || n.IsKeyword() {
			return true
		}
		if n != LParen { // fn (r T) name(
			return false
		}
		depth := 0
		for j := 1; j < 60 && !p.border(j); j++ {
			switch p.peek(j).Kind {
			case LParen:
				depth++
			case RParen:
				if depth--; depth == 0 {
					n := p.peek(j + 1)
					return n.Kind == Name && !n.NL && p.peek(j+2).Kind == LParen
				}
			case EOF:
				return false
			}
		}
		return false
	case KwPub: // in a struct it may be without its colon
		switch n := p.peek(1); n.Kind {
		case KwFn, KwStruct, KwEnum, KwUnion, KwType, KwConst, KwInterface, KwGlobal, KwPub:
			return !n.NL && p.peek(2).Kind != Colon
		}
		return false
	case KwConst, KwInterface, KwImport, KwModule, KwGlobal:
		n := p.peek(1).Kind
		return n != Colon && n != KwMut && n != p.k()
	case KwStruct, KwEnum, KwUnion, KwType:
		return p.peek(1).Kind == Name
	case AttrOpen:
		return true
	case LBrack:
		return p.oldAttr()
	}
	return false
}

// oldAttr reports whether the bracket that comes next opens an attribute written as
// it was in older versions of V, [inline]. It must have the line for itself, and a
// declaration after it.
func (p *parser) oldAttr() bool {
	if p.k() != LBrack || !p.atColumn0() && (p.i == 0 || p.toks[p.i-1].Kind != Semi) {
		return false
	}
	depth := 0
	for j := range 100 {
		switch p.peek(j).Kind {
		case LBrack, AttrOpen:
			depth++
		case RBrack:
			if depth--; depth > 0 {
				continue
			}
			n := p.peek(j + 1)
			if n.Kind == Semi {
				n = p.peek(j + 2)
			} else if !n.NL {
				return false
			}
			switch n.Kind {
			case KwFn, KwPub, KwStruct, KwEnum, KwUnion, KwType, KwConst, KwInterface, AttrOpen:
				return true
			case LBrack: // one more
			default:
				return false
			}
		case LBrace, EOF:
			return false
		}
	}
	return false
}

func (p *parser) attrs() (out []*Attr) {
	names := len(p.names)
	apart := false // a `;` separates them
	for p.k() == AttrOpen || p.k() == LBrack && p.oldAttr() {
		if len(out) > 0 && !p.nl() && !apart {
			p.errorAt(p.pos(), p.tok().End, sameBrackets)
		}
		a, closed := p.attr(names)
		out = append(out, a)
		if !closed {
			break
		}
		apart = p.k() == Semi
		p.skipSemis()
	}
	p.names = p.names[:names]
	return out
}

const sameBrackets = "the attributes of a line go between the same brackets, separated by `;`"

// attr parses what is between the brackets that come next. p.names has the attributes
// that there are already, from the place names on, which none can repeat, unless it is below
// zero.
func (p *parser) attr(names int) (a *Attr, closed bool) {
	start := p.pos()
	p.next()
	a = &Attr{}
	if p.k() == RBrack {
		p.errorAt(start, p.tok().End, "there is no attribute between the brackets")
	}
	conditional := p.k() == KwIf // and all of it is the condition
	for p.k() != RBrack && p.k() != EOF {
		if p.nl() {
			if p.k() == AttrOpen { // V does not ask for the bracket before others
				a.Span = p.span(start)
				return a, true
			}
			if p.k() == RBrace || p.startsDecl() { // it is not closed yet
				p.unexpected("`]`")
				a.Span = p.span(start)
				return a, false
			}
		}
		if conditional {
			p.next()
			continue
		}
		name := p.attrName()
		if names >= 0 && !p.customAttr() && slices.Contains(p.names[names:], name) { // one that a struct declares can be there twice
			p.errorAt(p.pos(), p.pos()+int32(len(name)), "the attribute `"+name+"` is already there")
		} else if name != "" {
			p.names = append(p.names, name)
		}
		if p.customAttr() {
			a.Uses = append(a.Uses, p.attrUse())
			continue
		}
		if p.next().Kind == Semi && p.k() == RBrack {
			p.unexpected("an attribute after `;`")
		}
		if name != "" && p.k() == Dot && p.peek(1).Kind == Name {
			p.i += 2
		}
		if p.k() == LParen {
			for p.k() != RParen && p.k() != EOF && !p.startsDecl() {
				p.next()
			}
			p.got(RParen)
		} else if p.got(Colon) {
			switch p.k() {
			case RBrack, Colon, LBrack, RBrace:
				p.errorAt(p.pos(), p.tok().End, "expected a value after `:`")
			default:
				p.next()
			}
		}
	}
	p.mark(RBrack)
	a.Span = p.span(start)
	for conditional && !p.nl() && (p.k() == RBrack || p.k() == Question) { // V leaves them out
		p.skip()
	}
	return a, true
}

// attrName returns the name of the attribute that comes next, perhaps after that of its
// module, or nothing if it is not a name.
func (p *parser) attrName() string {
	if k := p.k(); k != Name && (!k.IsKeyword() || k == KwIf) {
		return ""
	}
	end := p.tok().End
	if n := p.peek(2); p.peek(1).Kind == Dot && n.Kind == Name {
		end = n.End
	}
	return p.src[p.pos():end]
}

// fieldAttrs parses the attributes of a field, or of a value of an enum, that begin in
// this line. V still takes those of older versions here: `name string [json: id]`.
func (p *parser) fieldAttrs() (out []*Attr) {
	names := len(p.names)
	for (p.k() == AttrOpen || p.k() == LBrack) && !p.nl() {
		if len(out) > 0 {
			p.errorAt(p.pos(), p.tok().End, sameBrackets)
		}
		from := names
		if p.k() == LBrack && p.peek(1).Kind == Name { // V takes them for what is generic in the type
			from = -1
		}
		a, closed := p.attr(from)
		out = append(out, a)
		if !closed {
			break
		}
	}
	p.names = p.names[:names]
	return out
}

// customAttr reports whether the name of a type comes next, perhaps after that of
// its module.
func (p *parser) customAttr() bool {
	i := 0
	for p.peek(i).Kind == Name && p.peek(i+1).Kind == Dot {
		i += 2
	}
	t := p.peek(i)
	return t.Kind == Name && isTypeName(p.text(t)) || i > 0 && t.Kind != Name
}

func (p *parser) attrUse() *StructLit {
	start := p.pos()
	var name Expr = p.ident()
	for p.k() == Dot {
		p.next()
		sel := &Selector{X: name}
		if p.k() == LParen { // V does not ask for it
			sel.Sel = &Ident{exprNode{p.missing(p.prevEnd())}, ""}
		} else {
			sel.Sel = p.name("the name of an attribute")
		}
		sel.Span = p.span(start)
		name = sel
	}
	use := &StructLit{Type: name, LBrace: p.prevEnd()}
	switch p.k() {
	case LParen:
		use.LBrace = p.next().Pos
		p.within(func() {
			for p.k() != RParen && p.k() != RBrack && p.k() != EOF && !p.startsDecl() {
				if p.got(Comma) || p.got(Semi) { // V does not ask for them
					continue
				}
				before := p.i
				use.Fields = append(use.Fields, p.arg())
				if p.i == before {
					p.next()
				}
			}
		})
		p.mark(RParen)
	case Colon:
		p.next()
		use.LBrace = p.prevEnd()
		if p.k() != RBrack && p.k() != Semi && p.k() != EOF {
			use.Fields = []*Arg{p.arg()}
		} else {
			p.unexpected("a value after `:`")
		}
	}
	use.Span = p.span(start)
	return use
}

// Declarations.

func (p *parser) file(f *File) {
	for {
		p.skipSemis()
		if p.k() == EOF {
			if (f.Module == nil || f.Module.Name.Name == "main") && p.sound(f) {
				p.whole(f)
			}
			return
		}
		before := p.i
		p.decl = p.i
		d := p.topLevel()
		if x, ok := d.(*ExprStmt); ok && !p.nl() && (f.Module == nil || f.Module.Name.Name == "main") {
			id, _ := x.X.(*Ident)
			switch k, n := p.k(), p.peek(1).Kind; k {
			case KwConst, KwGlobal, KwFn, KwStruct, KwEnum, KwInterface:
				if id != nil && (n == Name || n == Dot) {
					p.errorAt(id.P, id.E, "unexpected `"+id.Name+"` before a declaration")
				}
			}
		}
		p.apart()
		f.Decls = append(f.Decls, d)
		switch d := d.(type) {
		case *ModuleDecl:
			if f.Module == nil {
				f.Module = d
			}
		default:
			f.imports(d)
		}
		if p.i == before {
			t := p.next()
			p.stray = p.stray || t.Kind == RBrace
			p.errorAt(t.Pos, t.End, "unexpected `"+p.describe(t)+"`")
		}
	}
}

// imports adds what a declaration imports, which may be in the branches of a $if or $match.
func (f *File) imports(d Stmt) {
	switch d := d.(type) {
	case *ImportDecl:
		f.Imports = append(f.Imports, d)
	case *ComptimeIfDecl:
		for _, b := range d.If.Branches {
			for _, s := range b.Body.Stmts {
				f.imports(s)
			}
		}
	case *ExprStmt:
		if m, ok := d.X.(*Match); ok && m.Comptime {
			for _, b := range m.Branches {
				for _, s := range b.Body.Stmts {
					f.imports(s)
				}
			}
		}
	}
}

// sound reports whether nothing is wrong in the file outside of its functions.
func (p *parser) sound(f *File) bool {
	for _, e := range p.errors() {
		i, _ := slices.BinarySearchFunc(f.Decls, int(e.Pos), func(d Stmt, off int) int { return d.End() - off })
		inside := false
		if i < len(f.Decls) {
			Walk(f.Decls[i], func(n Node) bool {
				d, ok := n.(*FnDecl)
				inside = inside || ok && d.Body != nil && d.Body.P < e.Pos && e.Pos < d.Body.E
				return !ok
			})
		}
		if !inside {
			return false
		}
	}
	return true
}

// whole looks at what a file cannot have all at once. In broken code the statements may
// be those of a function that ended too early.
func (p *parser) whole(f *File) {
	var script, main bool // there are statements outside of functions, and `fn main`
	for i, d := range f.Decls {
		var name *Ident
		switch d := d.(type) {
		case *ModuleDecl, *ImportDecl, *HashStmt, *ComptimeIfDecl, *EmptyStmt, *Asm:
			continue
		case *ExprStmt:
			if m, ok := d.X.(*Match); ok && m.Comptime {
				continue
			}
			if Compiled(d.X) {
				continue
			}
		case *StructDecl:
			name = d.Name
		case *InterfaceDecl:
			name = d.Name
		case *EnumDecl:
			name = d.Name
		case *TypeDecl:
			name = d.Name
		case *ConstDecl:
			name = &Ident{exprNode: exprNode{Span{d.P, d.P + 5}}}
		case *GlobalDecl:
			name = &Ident{exprNode: exprNode{Span{d.P, d.P + 8}}}
		case *FnDecl:
			name = d.Name
			if d.Receiver != nil || d.Static != nil || d.Lang != "" {
				break
			}
			switch name.Name {
			case "main":
				main = true
			case "dump", "sizeof", "typeof", "isreftype":
				p.errorAt(name.P, name.E, "`"+name.Name+"` is a function of the language, which cannot be declared again")
			}
		}
		switch {
		case name != nil && script:
			p.errorAt(name.P, name.E, "in a file with statements outside of functions, the declarations go before them")
		case name == nil && main:
			p.errorAt(int32(d.Pos()), min(int32(d.End()), int32(lineEnd(p.src, d.Pos()))), "this file has a function `main`, which its statements belong in")
		case name == nil:
			script = script || alone(p.src, f.Decls, i)
		}
	}
}

// Compiled reports whether a statement is done while the code is compiled, as `$check()`. It can
// be anywhere among the declarations.
func Compiled(x Expr) bool {
	switch x := x.(type) {
	case *ComptimeCall:
		return x.Name.Name != "dbg"
	case *Call:
		return Compiled(x.Fn)
	case *Index:
		return Compiled(x.X)
	case *Selector:
		return Compiled(x.X)
	}
	return false
}

// alone reports whether a statement does not share its line with the one before or after
// it. Those of `cosnt a = 1` do, which may be a declaration.
func alone(src string, all []Stmt, i int) bool {
	apart := func(i int) bool {
		return i == 0 || i == len(all) || strings.ContainsAny(src[all[i-1].End():all[i].Pos()], "\n;")
	}
	return apart(i) && apart(i+1)
}

func (p *parser) topLevel() Stmt {
	start := p.pos()
	attrs := p.attrs()
	pub := false
	for p.k() == KwPub {
		p.next()
		pub = true
	}
	comptime := p.k() == Name && p.peek(1).Kind == KwFn && !p.peek(1).NL && p.text(p.tok()) == "comptime"
	if comptime {
		p.next()
	}
	switch p.k() {
	case LBrack: // for V it is an attribute
		if n := p.closing(0); n > 0 && p.peek(n+1).Kind != Dot {
			p.skip()
			p.i += n
			return &EmptyStmt{stmtNode{p.span(start)}}
		}
	case KwModule:
		if p.peek(1).Kind == Name || p.peek(1).Kind.IsKeyword() || p.peek(1).NL {
			p.next()
			m := &ModuleDecl{Attrs: attrs}
			if t := p.tok(); t.NL && t.Kind == Name {
				p.errorAt(t.Pos, t.End, "the name of a module goes in the line of `module`")
			}
			m.Name = p.name("module name")
			if p.k() == Dot && !p.nl() {
				p.unexpected("the end of the line: a module is declared without those that it is in")
				for p.k() == Dot && !p.nl() {
					p.next()
					p.got(Name)
				}
			} else if t := p.tok(); t.Kind == Name && !t.NL {
				p.errorAt(t.Pos, t.End, "a file is only of one module")
				p.next()
			}
			for _, a := range attrs {
				p.generated = p.generated || p.src[a.P:a.E] == "@[generated]"
				p.translated = p.translated || p.src[a.P:a.E] == "@[translated]"
			}
			m.Span = p.span(start)
			return m
		}
	case KwImport:
		return p.importDecl()
	case KwConst:
		return p.constDecl(start, attrs, pub)
	case KwGlobal:
		return p.globalDecl(start, attrs, pub)
	case KwEnum:
		return p.enumDecl(start, attrs, pub)
	case KwStruct, KwUnion:
		return p.structDecl(start, attrs, pub, false)
	case KwInterface:
		return p.interfaceDecl(start, attrs, pub)
	case KwType:
		return p.typeDecl(start, attrs, pub)
	case KwFn:
		d := p.fnDecl(start, attrs, pub)
		d.Comptime = comptime
		return d
	case Dollar:
		if n := p.peek(1).Kind; n == EOF || n == KwFn {
			t := p.next()
			p.errorAt(t.Pos, t.End, "expected `if` or `match` after `$`")
			if n == KwFn {
				return p.fnDecl(start, attrs, pub)
			}
			return &BadStmt{stmtNode{p.span(start)}}
		}
		if p.peek(1).Kind == KwIf {
			x := p.ifExpr(true, p.declBlock)
			return &ComptimeIfDecl{stmtNode{x.Span}, x}
		}
		if p.peek(1).Kind == KwMatch {
			x := p.matchExpr(true, p.declBlock)
			return &ExprStmt{stmtNode{x.Span}, x}
		}
	}
	if n := len(attrs); n > 0 && strings.HasPrefix(p.src[attrs[n-1].P:], "@[if ") && p.k() != EOF {
		p.forgive() // V leaves out what comes next, unless the condition is true
		p.pass()
		p.skipLine()
		return &EmptyStmt{stmtNode{p.span(start)}}
	}
	if pub {
		if p.k() == EOF {
			p.unexpected("a declaration after `pub`")
		} else { // V does not ask for it
			p.forgive()
		}
		if p.nl() {
			return &BadStmt{stmtNode{p.span(start)}}
		}
	}
	return p.stmt()
}

func (p *parser) declBlock() *Block {
	old := p.inDecls
	p.inDecls = true
	b := p.blockOf(p.topLevel)
	p.inDecls = old
	return b
}

func (p *parser) importDecl() Stmt {
	start := p.pos()
	p.next()
	d := &ImportDecl{}
	if p.nl() {
		p.unexpected("module name")
		d.Span = p.span(start)
		return d
	}
	d.Path = append(d.Path, p.name("module name"))
	for p.k() == Dot && !p.nl() {
		p.next()
		d.Path = append(d.Path, p.name("module name"))
	}
	if p.k() == KwAs && !p.nl() {
		p.next()
		d.Alias = p.name("import alias")
		if a := d.Alias; len(a.Name) > 1 && a.Name[0] == '_' {
			p.errorAt(a.P, a.E, "the alias of a module cannot begin with `_`")
		}
	}
	if p.k() == LBrace && !p.nl() {
		p.next()
		for p.k() != RBrace && p.k() != EOF && !p.startsDecl() {
			before := p.i
			if p.k() == Name || p.k().IsKeyword() {
				d.Syms = append(d.Syms, p.ident())
			}
			p.got(Comma)
			if p.i == before {
				p.unexpected("name")
				p.next()
			}
		}
		p.mark(RBrace)
	}
	if k := p.k(); !p.nl() && k != EOF && k != Semi && k != KwImport && k != RBrace {
		p.unexpected("the end of the line: each `import` takes one module")
		for !p.nl() && p.k() != EOF && p.k() != Semi {
			p.next()
		}
	}
	d.Span = p.span(start)
	return d
}

func (p *parser) constDecl(start int32, attrs []*Attr, pub bool) Stmt {
	p.next()
	d := &ConstDecl{Attrs: attrs, Pub: pub, LParen: -1}
	spec := func() {
		from := p.pos()
		s := &ConstSpec{Attrs: p.attrs()}
		if p.nameless() {
			return
		}
		s.Name = p.newName("constant name")
		if s.Lang = p.lang(&s.Name); (s.Lang != "" || p.translated) && p.k() != Assign { // const C.X int
			if !p.nl() && p.startsType() {
				s.Type = p.typ()
			}
		} else if p.k() != Assign && (p.startsExpr() || p.k() == LBrace && !p.nl()) { // V does not ask for the `=`
			p.forgive()
			s.Value = p.initExpr()
		} else if p.want(Assign) {
			s.Value = p.initExpr()
		}
		s.Span = p.span(min(from, s.Name.P))
		d.Specs = append(d.Specs, s)
	}
	if p.k() == LParen {
		d.LParen = p.next().Pos
		p.list(RParen, spec)
	} else {
		spec()
	}
	d.Span = p.span(start)
	return d
}

// nameless takes the mark that is where the name of a constant or of a variable goes. The
// declaration ends there for V, which says nothing.
func (p *parser) nameless() bool {
	if k := p.k(); k == Name || k == EOF || k.IsKeyword() || p.startsDecl() {
		return false
	}
	p.forgive()
	p.pass()
	return true
}

func (p *parser) initExpr() Expr {
	old := p.inInit
	p.inInit = true
	x := p.expr(precLowest)
	p.inInit = old
	return x
}

// list parses entries until end, always making progress.
func (p *parser) list(end Kind, entry func()) {
	for {
		p.skipSemis()
		if p.k() == end {
			p.next()
			return
		}
		if p.k() == EOF && p.open {
			p.open = false
			return
		}
		if p.k() == EOF || p.startsDecl() && p.k() != AttrOpen {
			p.unexpected("`" + end.String() + "`")
			return
		}
		before := p.i
		entry()
		if p.i == before {
			t := p.next()
			p.errorAt(t.Pos, t.End, "unexpected `"+p.describe(t)+"`")
		}
	}
}

func (p *parser) globalDecl(start int32, attrs []*Attr, pub bool) Stmt {
	p.next()
	d := &GlobalDecl{Attrs: attrs, Pub: pub, LParen: -1}
	spec := func() {
		p.attrs()
		from := p.pos()
		for p.k() == KwVolatile || p.k() == KwMut || p.k() == KwConst || p.k() == KwPub {
			p.next()
		}
		if p.nameless() {
			return
		}
		s := &GlobalSpec{Name: p.name("variable name")}
		if n := s.Name; n.Name == "array" || isBasic(n.Name) && n.Name != "byte" && n.Name != "chan" && n.Name != "thread" {
			p.errorAt(n.P, n.E, "`"+n.Name+"` is a type, and a variable cannot be called like it")
		}
		s.Lang = p.lang(&s.Name)
		for p.k() == Dot && p.attached() {
			p.next()
			s.Lang = cmp.Or(s.Lang, s.Name.Name)
			s.Name = p.name("variable name")
		}
		if !p.nl() && p.startsType() {
			s.Type = p.typ()
		} else if p.k() != Assign {
			p.unexpected("the type of the variable")
		}
		if p.got(Assign) {
			s.Value = p.initExpr()
		}
		p.attrsInline()
		s.Span = p.span(min(from, s.Name.P))
		d.Specs = append(d.Specs, s)
	}
	if p.k() == LParen {
		d.LParen = p.next().Pos
		p.list(RParen, func() {
			if k := p.k(); k != Name && k != AttrOpen && !k.IsKeyword() {
				p.forgive()
				p.pass()
				return
			}
			spec()
		})
	} else {
		spec()
	}
	d.Span = p.span(start)
	return d
}

// attrsInline parses the attributes that follow a field on its line.
func (p *parser) attrsInline() []*Attr {
	if p.k() == AttrOpen {
		return p.fieldAttrs()
	}
	return nil
}

func (p *parser) enumDecl(start int32, attrs []*Attr, pub bool) Stmt {
	p.next()
	d := &EnumDecl{Attrs: attrs, Pub: pub, Name: p.newName("enum name")}
	for p.k() == Dot && p.attached() {
		p.next()
		d.Name = p.name("enum name")
	}
	if p.got(KwAs) && p.k() != LBrace {
		d.Base = p.typ()
	}
	d.LBrace = p.pos()
	if !p.begins() {
		d.Span = p.span(start)
		return d
	}
	var field func()
	field = func() {
		if p.k() == Dollar && p.peek(1).Kind == KwIf {
			p.comptimeFields(field)
			return
		}
		from := p.pos()
		attrs := p.attrs()
		if p.k() == LBrack {
			a, _ := p.attr(len(p.names))
			attrs = append(attrs, a)
			p.skipSemis()
		}
		if p.k() == RBrace || p.k() == EOF { // there is no value after them
			return
		}
		if p.k() != Name && !p.k().IsKeyword() {
			p.skip()
			return
		}
		f := &EnumField{Attrs: attrs, Name: p.ident()}
		if !p.lineEnds() && p.got(Assign) {
			old := p.inEnum
			p.inEnum = true
			f.Value = p.initExpr()
			p.inEnum = old
		}
		f.Attrs = append(f.Attrs, p.fieldAttrs()...)
		f.Span = p.span(from)
		d.Fields = append(d.Fields, f)
		p.comma()
	}
	p.list(RBrace, field)
	d.Span = p.span(start)
	return d
}

// comptimeFields parses `$if cond { fields } $else { fields }` inside a body of
// fields. Every branch contributes its fields.
func (p *parser) comptimeFields(field func()) {
	for {
		p.next() // $
		p.next() // if or else
		if p.k() == Dollar && p.peek(1).Kind == KwIf {
			p.next()
			p.next()
		}
		if p.k() != LBrace {
			p.withHeader(strictHeader, func() { p.expr(precLowest) })
		}
		if p.opens() {
			p.list(RBrace, field)
		}
		if p.k() != Dollar || p.peek(1).Kind != KwElse {
			return
		}
	}
}

// isForeign reports whether a name is that of another language, which goes before the names
// of it.
func isForeign(name string) bool { return name == "C" || name == "JS" || name == "WASM" }

// lang returns the language that a name begins with, and what is between them: JS.Foo
// for JS.Foo.bar. The name becomes the last one.
func (p *parser) lang(name **Ident) string {
	lang := ""
	after := func() *Ident { // V does not ask for it
		for p.next(); p.k() == Dot; {
			p.skip()
		}
		if k := p.k(); k == Name || k == EOF || k.IsKeyword() || p.nl() {
			return p.name("name")
		}
		return &Ident{exprNode{p.missing(p.prevEnd())}, ""}
	}
	if isForeign((*name).Name) {
		if p.k() == Dot {
			lang = (*name).Name
			*name = after()
			for p.k() == Dot && p.attached() { // JS.Foo.bar
				lang += "." + (*name).Name
				*name = after()
			}
		}
	}
	return lang
}

// typeParams parses `[T, U Named]`, where Named is the constraint of U.
func (p *parser) typeParams() (out []*Ident, constraints []Expr) {
	if p.k() != LBrack || p.nl() {
		return nil, nil
	}
	p.next()
	for p.k() != RBrack && p.k() != EOF {
		switch p.k() {
		case Name:
			id := p.ident()
			errs := len(p.errs)
			switch {
			case len(id.Name) != 1:
				p.errorAt(id.P, id.E, "the name of a type parameter is only one letter")
			case id.Name[0] >= 'a' && id.Name[0] <= 'z':
				p.errorAt(id.P, id.E, "the name of a type parameter is a capital letter")
			case slices.ContainsFunc(out, func(o *Ident) bool { return o.Name == id.Name }):
				p.errorAt(id.P, id.E, "there is already a type parameter `"+id.Name+"`")
			case len(out) == 9:
				p.errorAt(id.P, id.E, "there can only be 9 type parameters")
			}
			out = append(out, id)
			if p.k() == Name && !p.nl() {
				constraints = append(constraints, p.typ())
			}
			if p.k() != Comma && p.k() != RBrack {
				if len(p.errs) == errs { // `fn f[Box[T]]` is one error
					p.unexpected("`,` or `]`")
				}
				for p.k() != RBrack && p.k() != EOF && !p.nl() {
					p.next()
				}
			}
		case Lifetime:
			p.next()
		default:
			if p.k() == Caret {
				p.unexpected("a type parameter")
			}
			if p.k() == LParen && p.peek(1).Kind == RBrack {
				p.skip()
				break
			}
			if p.k() == LParen || p.k() == LBrace || p.nl() {
				p.want(RBrack)
				return out, constraints
			}
			for k := p.k(); k != Comma && k != RBrack && k != LParen && k != LBrace && k != EOF && !p.nl(); k = p.k() {
				p.skip() // V looks for the next name after the comma
			}
		}
		p.got(Comma)
	}
	p.want(RBrack)
	return out, constraints
}

// structDecl parses a struct or union. Only one written as a type may lack a
// name, and then d.Name is nil.
func (p *parser) structDecl(start int32, attrs []*Attr, pub, isType bool) *StructDecl {
	d := &StructDecl{Attrs: attrs, Pub: pub, Union: p.next().Kind == KwUnion}
	if !isType {
		d.Name = p.newName("struct name")
		d.Lang = p.lang(&d.Name)
		d.TypeParams, d.Constraints = p.typeParams()
		if p.k() == Name && p.text(p.tok()) == "implements" {
			p.next()
			for {
				d.Implements = append(d.Implements, p.typ())
				if !p.got(Comma) {
					break
				}
			}
		}
	}
	d.LBrace = p.pos()
	if p.k() == LBrace || isType {
		p.opens()
		d.Fields, _ = p.fields(false, isType)
		for _, f := range d.Fields {
			if f.Name == nil && d.Lang == "C" {
				p.errorAt(f.P, f.E, "a struct of C has no embedded types")
			}
		}
	} else if d.Lang == "" {
		p.unexpected("`{`")
	}
	d.Span = p.span(start)
	return d
}

// fields parses what is between the braces of a struct or an interface. Types can be
// embedded anywhere if it is loose.
func (p *parser) fields(isInterface, loose bool) (fields []*Field, methods []*FnDecl) {
	mut, pub := false, false
	late := false // it is too late to embed a type
	nameless := loose && !isInterface
	var entry func()
	entry = func() {
		switch p.toks[p.i-1].Kind {
		case LBrace, Semi, Comma, Colon:
		default:
			p.apart()
		}
		// Access modifiers: `mut:`, `pub:`, `pub mut:`, `__global:`, `module:`.
		k, k1, k2 := p.k(), p.peek(1).Kind, p.peek(2).Kind
		if k == KwMut && isInterface { // it is for all that comes after, with a colon or without it
			p.next()
			p.got(Colon)
			mut, pub, late = true, false, true
			return
		}
		switch {
		case k == KwPub && (k1 == KwMut || k1 == Name && p.text(p.peek(1)) == "module_mut") && k2 == Colon:
			p.i += 3
			mut, pub, late = true, true, true
			return
		case k1 == Colon && (k == KwPub || k == KwMut || k == KwGlobal || k == KwModule):
			p.i += 2
			mut, pub, late = k != KwPub && k != KwModule, k == KwPub || k == KwGlobal, true
			return
		case k == KwModule && k1 == KwMut && k2 == Colon:
			p.i += 3
			mut, pub, late = true, false, true
			return
		case k == Dollar && k1 == KwIf:
			old := loose
			loose = true
			p.comptimeFields(entry)
			loose = old
			return
		case k == Dollar:
			p.skipLine()
			return
		}
		if nameless && k == AttrOpen && k1 == RBrace {
			p.skip()
			return
		}
		attrs := p.attrs()
		// Modifiers of a single field, instead of those above it: `pub mut b int`. A struct
		// without a name does not have them.
		if !nameless && p.modifiesField() {
			oldMut, oldPub := mut, pub
			defer func() { mut, pub = oldMut, oldPub }()
			pub = p.next().Kind == KwPub
			mut = !pub
			if pub && (p.k() == KwMut && p.modifiesField() || p.k() == Name && p.text(p.tok()) == "module_mut") {
				p.next()
				mut = true
			}
			late = true
			attrs = append(attrs, p.attrs()...)
		}
		if isInterface && len(attrs) > 0 {
			p.memberAttrs(attrs)
		}
		if p.k() == RBrace || p.k() == EOF { // there is no field after them
			return
		}
		from := p.pos()
		if len(attrs) > 0 {
			from = attrs[0].P
		}
		if v, t := p.peek(1), p.peek(2); p.k() == KwVolatile && (v.Kind == Name || v.Kind.IsKeyword()) && !t.NL &&
			t.Kind != Semi && t.Kind != RBrace && t.Kind != Assign && t.Kind != AttrOpen && t.Kind != EOF {
			p.next() // `volatile a int`, but not the field `volatile int`
		}
		f := &Field{Mut: mut, Pub: pub, Attrs: attrs}
		t, n := p.tok(), p.peek(1)
		named := t.Kind == Name || t.Kind.IsKeyword() && (t.Kind != KwFn || n.Kind != LParen) && (t.Kind != KwStruct || n.Kind != LBrace)
		switch {
		case isInterface && named && p.namesMethod():
			m := &FnDecl{Attrs: attrs, Pub: true, Mut: mut, Name: p.ident()}
			p.signature(m, true)
			m.Sig = p.span(from)
			m.Span = m.Sig // the attributes that follow are of the next one
			methods = append(methods, m)
			return
		case named && n.Kind == Comma && !n.NL && !isInterface: // a, b int
			first := len(fields)
			for ok := true; ok; ok = p.got(Comma) {
				if k := p.k(); k != Name && !k.IsKeyword() && k != RBrace && k != EOF {
					p.skip() // `a, , b int`
					continue
				}
				f := &Field{Mut: mut, Pub: pub, Attrs: attrs, Name: p.name("the name of a field")}
				f.Span, from = p.span(from), p.peek(1).Pos
				fields = append(fields, f)
			}
			var x Expr = p.missingExpr()
			if !p.nl() {
				x = p.typ()
				p.inlineSum(x)
			}
			attrs = append(slices.Clip(attrs), p.fieldAttrs()...)
			for _, f := range fields[first:] {
				f.Type, f.Attrs = x, attrs
			}
			last := fields[len(fields)-1]
			last.Span = p.span(last.P)
			late = true
			return
		case t.Kind == KwFn && n.Kind == LParen && !isInterface: // V takes it for the name
			p.forgive()
			f.Name = p.ident()
			f.Type = p.typ()
			late = true
		case named && p.namesField():
			f.Name = p.ident()
			if p.k() == KwMut && !nameless {
				p.errorAt(p.pos(), p.tok().End, "`mut` goes before the name of a field, or in a line `mut:` above it")
			}
			if p.k() == KwVolatile {
				f.Type = p.missingExpr()
			} else {
				p.inField = true
				f.Type = p.typ()
				p.inField = false
				p.inlineSum(f.Type)
			}
			late = true
		case named && (n.Kind == Assign || n.Kind == AttrOpen) && !n.NL:
			if late = true; t.Kind == Name && isTypeName(p.text(t)) { // `Bar = baz` embeds it too
				f.Type = p.ident()
				break
			}
			f.Name = p.ident()
			f.Type = p.missingExpr()
		case t.Kind.IsKeyword() && n.NL && n.Kind != RBrace && !endsLine(t.Kind): // V looks for its type in the next line
			f.Name = p.ident()
			if nameless && p.k() == Name {
				f.Type = p.typ()
			} else {
				f.Type = p.missingExpr()
			}
			late = true
		case t.Kind.IsKeyword() && (nameless || t.Kind == KwType || !p.startsType()):
			f.Name = p.ident()
			f.Type = p.missingExpr()
		case named:
			f.Type = p.typ()
			if s, ok := f.Type.(*Selector); ok && !loose && !isInterface && s.Sel.Name != "" && s.Sel.Name[0] >= 'a' && s.Sel.Name[0] <= 'z' {
				p.errorAt(int32(s.X.Pos()), int32(s.X.End()), "expected the name of a field, or a type to embed")
			}
			if x, ok := f.Type.(*Ident); ok && !isTypeName(x.Name) && !p.generated {
				// `count` alone: the type has not been typed yet. V takes it for an embedded
				// type, and does not look for it.
				f.Name = x
				f.Type = &BadExpr{exprNode: exprNode{Span{x.E, x.E}}}
				alone := p.nl() || p.k() == Semi || p.k() == RBrace || p.k() == EOF
				if alone && !loose && (late || len(attrs) > 0) {
					p.errorAt(x.P, x.E, "expected a type for field `"+x.Name+"`")
				}
				late = late || !alone
			} else if !loose {
				p.checkEmbed(f, fields, late)
			}
		default:
			p.skip()
			return
		}
		old := len(f.Attrs)
		if isInterface { // they have no attributes
			if p.k() == Assign && !p.nl() { // nor a value, which is reported later
				p.next()
				f.Default = p.initExpr()
			}
			f.Span = p.span(from)
			fields = append(fields, f)
			return
		}
		f.Attrs = append(f.Attrs, p.fieldAttrs()...)
		if p.k() == Assign && !p.nl() {
			if len(f.Attrs) > old {
				p.unexpected("the attributes after the default value")
			}
			p.next()
			f.Default = p.initExpr()
		}
		f.Attrs = append(f.Attrs, p.fieldAttrs()...)
		f.Span = p.span(from)
		fields = append(fields, f)
		p.got(Comma)
	}
	p.within(func() { p.list(RBrace, entry) })
	return fields, methods
}

// namesMethod reports whether the word that comes next is a method of an interface.
func (p *parser) namesMethod() bool {
	t, n := p.tok(), p.peek(1)
	return n.Kind == LParen || n.Kind == LBrack && n.Pos == t.End && !isTypeName(p.text(t)) &&
		(p.peek(2).Kind == Name || p.peek(2).Kind == Lifetime) && p.peek(3).Kind != Dot
}

// memberAttrs looks at the attributes before what comes next in an interface: there is only
// one, and only for the methods.
func (p *parser) memberAttrs(attrs []*Attr) {
	a := attrs[0]
	if p.src[a.P] != '@' { // as they were written before, which is reported already
		return
	}
	switch k := p.k(); {
	case strings.Trim(a.Text(p.src), "@[] \t") != "unsafe":
		p.errorAt(a.P, a.E, "the only attribute that the members of an interface can have is `@[unsafe]`")
	case len(attrs) > 1:
		p.errorAt(attrs[1].P, attrs[1].E, "a method of an interface has only the attribute `@[unsafe]`")
	case k != Name && !k.IsKeyword() || !p.namesMethod():
		p.errorAt(a.P, a.E, "`@[unsafe]` goes before a method: the other members of an interface do not have it")
	}
}

// endsLine reports whether V ends the line after such a token.
func endsLine(k Kind) bool {
	switch k {
	case Name, Number, String, Rune, Lifetime, RParen, RBrack, RBrace, Not, Question, Hash,
		KwBreak, KwContinue, KwNil, KwNone, KwReturn, KwTrue, KwFalse:
		return true
	}
	return false
}

// modifiesField reports whether the `pub` or `mut` that comes next is not the name of a
// field, or of a type, but what the field after it is.
func (p *parser) modifiesField() bool {
	k, a, b := p.k(), p.peek(1), p.peek(2)
	if k != KwPub && k != KwMut {
		return false
	}
	switch a.Kind {
	case Colon, KwMut, AttrOpen:
		return true
	case Name:
		switch s := p.text(a); s {
		case "map":
			if b.Kind == LBrack {
				return false
			}
		case "chan", "thread":
			if !b.NL && p.startsTypeAt(2) {
				return false
			}
		}
	case KwFn, KwTypeOf:
		if b.Kind == LParen {
			return false
		}
	case KwStruct, KwUnion:
		if b.Kind == LBrace {
			return false
		}
	case KwShared, KwAtomic:
		if p.startsTypeAt(2) {
			return false
		}
	default:
		if !a.Kind.IsKeyword() {
			return false
		}
	}
	switch b.Kind {
	case Semi, RBrace, Assign, AttrOpen, Dot, EOF:
		return false
	case LBrack: // pub Box[int]
		return p.typeAfterBrackets(2)
	}
	return !b.NL || a.Kind.IsKeyword() && !endsLine(a.Kind)
}

// namesField reports whether the word that comes next is the name of a field, with its
// type after it, and not an embedded type.
func (p *parser) namesField() bool {
	t, n := p.tok(), p.peek(1)
	switch n.Kind {
	case RBrace, Dot, AttrOpen, Semi, Assign, Comma, EOF:
		return false
	case LBrack:
		if n.NL || !isTypeName(p.text(t)) {
			break
		}
		// `Data [8]u8`, but not `Box[int]` nor `Size [json: size]`
		return p.typeAfterBrackets(1)
	}
	return !n.NL
}

const noAttributes = "an embedded type has no attributes before it"

// checkEmbed looks at where the type f is embedded, after some fields.
func (p *parser) checkEmbed(f *Field, before []*Field, late bool) {
	at := Span{int32(f.Type.Pos()), int32(f.Type.End())}
	short := func(s string) string {
		if i := strings.LastIndexByte(s, '.'); i >= 0 && !strings.Contains(s, "[") {
			return s[i+1:]
		}
		return s
	}
	last := &Field{}
	if n := len(before); n > 0 {
		last = before[n-1]
	}
	switch {
	case !late && last.Name == nil && len(last.Attrs) > 0: // `mod.Bar @[skip]`: for V they are of what follows
		p.errorAt(last.Attrs[0].P, last.Attrs[0].E, noAttributes)
	case len(f.Attrs) > 0:
		p.errorAt(f.Attrs[0].P, f.Attrs[0].E, noAttributes)
	case p.k() == LBrack && !p.nl():
		p.errorAt(p.pos(), p.tok().End, noAttributes)
	case late:
		p.errorAt(at.P, at.E, "embedded types go at the beginning of a struct")
	default:
		for _, o := range before {
			if short(p.src[o.Type.Pos():o.Type.End()]) == short(at.Text(p.src)) {
				p.errorAt(at.P, at.E, "there is already a type `"+short(at.Text(p.src))+"` embedded here")
				return
			}
		}
	}
}

func (p *parser) interfaceDecl(start int32, attrs []*Attr, pub bool) Stmt {
	p.next()
	d := &InterfaceDecl{Attrs: attrs, Pub: pub, Name: p.newName("interface name")}
	d.Lang = p.lang(&d.Name)
	p.longName(d.Name)
	d.TypeParams, d.Constraints = p.typeParams()
	d.LBrace = p.pos()
	if p.begins() {
		fields, methods := p.fields(true, true)
		d.Methods = methods
		for i, m := range methods {
			if len(m.TypeParams) > 0 && len(d.TypeParams) == 0 {
				p.errorAt(m.TypeParams[0].P-1, m.TypeParams[0].E, "a method with type parameters needs that the interface has them too")
			}
			if slices.ContainsFunc(methods[:i], func(o *FnDecl) bool { return o.Name.Name == m.Name.Name }) {
				p.errorAt(m.Name.P, m.Name.E, "there is already a method `"+m.Name.Name+"` in this interface")
			}
		}
		for _, f := range fields {
			if f.Name == nil {
				d.Embeds = append(d.Embeds, f.Type)
			} else {
				d.Fields = append(d.Fields, f)
			}
		}
	}
	d.Span = p.span(start)
	return d
}

// longName reports a type called like the parameters of generic types.
func (p *parser) longName(id *Ident) {
	if len(id.Name) == 1 && isTypeName(id.Name) {
		p.errorAt(id.P, id.E, "names of only one capital letter are for type parameters")
	}
}

func (p *parser) typeDecl(start int32, attrs []*Attr, pub bool) Stmt {
	p.next()
	d := &TypeDecl{Attrs: attrs, Pub: pub, Name: p.newName("type name")}
	if s := d.Name.Name; (s == "C" || s == "JS") && p.k() == Name && !p.nl() { // V does not ask for the dot
		d.Lang, d.Name = s, p.ident()
	} else {
		d.Lang = p.lang(&d.Name)
	}
	d.TypeParams, d.Constraints = p.typeParams()
	if p.want(Assign) {
		if p.k() == Assign { // V leaves out the line
			d.Variants = append(d.Variants, p.missingExpr())
			p.skipLine()
			d.Span = p.span(start)
			return d
		}
		p.got(Pipe)
		for {
			v := p.typ()
			if p.k() == LParen && !p.nl() { // named variant: Circle(f64)
				p.next()
				call := &Call{Fn: v, LParen: p.prevEnd() - 1}
				p.within(func() {
					for p.k() != RParen && p.k() != EOF && !p.nl() {
						from := p.pos()
						t := p.typ()
						call.Args = append(call.Args, &Arg{Span: p.span(from), X: t})
						if !p.got(Comma) {
							break
						}
					}
				})
				p.want(RParen)
				call.RParen = p.prevEnd() - 1
				call.Span = p.span(int32(v.Pos()))
				v = call
			}
			d.Variants = append(d.Variants, v)
			if !p.got(Pipe) {
				break
			}
		}
		p.variants(d)
	}
	d.Span = p.span(start)
	return d
}

// variants looks at what a type cannot be made of.
func (p *parser) variants(d *TypeDecl) {
	fail := func(x Expr, msg string) { p.errorAt(int32(x.Pos()), int32(x.End()), msg) }
	if len(d.Variants) == 1 && !d.Named() {
		switch x := d.Variants[0].(type) {
		case *Ident:
			if d.Lang == "" && x.Name == d.Name.Name {
				fail(x, "a type cannot be another name for itself")
			}
		case *FnType:
			p.fnAlias(d, x)
		}
		return
	}
	if d.Lang == "" {
		p.longName(d.Name)
	}
	for i, v := range d.Variants {
		call, payload := v.(*Call)
		if payload {
			v = call.Fn
		}
		if !d.Named() {
			if x, ok := v.(*Lit); ok && x.Kind == KwNone {
				fail(v, "`none` cannot be one of the types of a sum type")
			}
			continue
		}
		id, _ := v.(*Ident)
		same := func(o Expr) bool {
			if c, ok := o.(*Call); ok {
				o = c.Fn
			}
			q, ok := o.(*Ident)
			return ok && q.Name == id.Name
		}
		switch {
		case id == nil || !isTypeName(id.Name):
			fail(v, "the variants of this type have names, which begin with a capital letter: `Value(int)`")
		case payload && len(call.Args) == 0:
			fail(call, "a variant that holds nothing goes without parentheses")
		case payload && len(call.Args) > 1:
			fail(call, "a variant holds only one type")
		case slices.ContainsFunc(d.Variants[:i], same):
			fail(v, "there is already a variant `"+id.Name+"`")
		}
	}
}

// fnAlias looks at what the type of a function cannot name: itself, or a type parameter
// that is not declared.
func (p *parser) fnAlias(d *TypeDecl, t *FnType) {
	Walk(t, func(n Node) bool {
		switch n := n.(type) {
		case *Selector:
			return false
		case *Param:
			if n.Name != nil {
				Walk(n.Type, func(n Node) bool { return p.fnAliasName(d, t, n) })
				return false
			}
		}
		return p.fnAliasName(d, t, n)
	})
}

func (p *parser) fnAliasName(d *TypeDecl, t *FnType, n Node) bool {
	id, ok := n.(*Ident)
	switch {
	case !ok:
		_, qualified := n.(*Selector)
		return !qualified
	case id.Name == d.Name.Name:
		if len(t.Params) > 0 { // V does not look into one without parameters
			p.errorAt(id.P, id.E, "the type of a function cannot have itself inside")
		}
	case len(d.TypeParams) == 0 && len(id.Name) == 1 && isTypeName(id.Name):
		p.errorAt(d.Name.P, d.Name.E, "this type needs its type parameters: `"+d.Name.Name+"["+id.Name+"]`")
	}
	return false
}

func (p *parser) fnDecl(start int32, attrs []*Attr, pub bool) *FnDecl {
	sig := p.pos()
	p.next()
	d := &FnDecl{Attrs: attrs, Pub: pub}
	if p.got(LParen) {
		p.within(func() {
			p.skipSemis()
			if p.k() == RParen || p.k() == EOF || p.k() == LBrace || p.k() == RBrace || p.startsDecl() {
				p.unexpected("a receiver")
			} else {
				if p.k() == LParen {
					p.unexpected("the name of a receiver")
				}
				d.Receiver = p.param(false, true)
			}
		})
		p.mark(RParen)
		if p.k() == RParen {
			p.skip()
		}
	}
	if k := p.k(); d.Receiver != nil && k >= Not && k <= Dec {
		d.Name = p.ident()
		switch k {
		case Ne, Gt, Le, Ge:
			p.errorAt(d.Name.P, d.Name.E, "V makes `!=`, `>`, `<=` and `>=` from `==` and `<`, so they cannot be declared")
		case Pipe, Caret:
			p.errorAt(d.Name.P, d.Name.E, "`"+d.Name.Name+"` cannot be declared for a type")
		}
	} else if d.Receiver != nil && k == LBrack && p.peek(1).Kind == RBrack {
		from := p.pos()
		p.i += 2
		p.got(Assign)
		s := p.span(from)
		d.Name = &Ident{exprNode{s}, s.Text(p.src)}
	} else {
		d.Name = p.fnName()
		d.Lang = p.lang(&d.Name)
		if d.Lang == "" && p.k() == Dot { // fn Type.name()
			if d.Receiver != nil && d.Name.Name != "" {
				p.errorAt(d.Name.P, d.Name.E, "a function that is called on a type has no receiver")
			}
			p.next()
			d.Static = d.Name
			d.Name = p.name("function name")
		}
	}
	if p.k() == LBrack && p.attached() {
		d.TypeParams, d.Constraints = p.typeParams()
	}
	p.signature(d, false)
	d.Sig = p.span(sig)
	p.checkParams(d.Params, d.Lang)
	for _, a := range d.Attrs {
		if s, ok := strings.CutPrefix(p.src[a.P:a.E], "@[export"); ok && s != "" && !isIdent(s[0]) && (d.Lang != "" || len(d.TypeParams) > 0) {
			p.errorAt(a.P, a.E, "only a function of V without type parameters can be exported")
		}
	}
	if a, ok := d.Ret.(*ArrayType); ok {
		id, named := a.Len.(*Ident)
		if _, missing := a.Elem.(*BadExpr); missing && named && slices.ContainsFunc(d.TypeParams, func(t *Ident) bool { return t.Name == id.Name }) {
			p.errorAt(a.P, a.E, "a type parameter goes without brackets here: `"+id.Name+"`")
		}
	}
	for t := d.Ret; t != nil; {
		x, ok := t.(*PrefixType)
		if q, isTuple := t.(*TupleType); isTuple && len(q.Elems) == 1 {
			t = q.Elems[0]
			continue
		}
		if ok && x.Op == KwMut {
			if _, isBad := x.X.(*BadExpr); !isBad {
				p.errorAt(x.P, x.P+3, "what a function returns is never `mut`")
			}
		}
		if !ok || x.X == nil || x.Op != Question && x.Op != Not {
			break
		}
		t = x.X
	}
	if p.k() == LBrack && !p.lineEnds() {
		p.unexpected("`{`")
	}
	d.Contracts = p.contracts()
	if p.k() == LBrace && (!p.nl() || d.Lang == "") {
		if lang, _, _ := strings.Cut(d.Lang, "."); lang == "C" || lang == "JS" {
			p.errorAt(p.pos(), p.tok().End, "a function of "+lang+" is declared without its body")
		}
		for _, q := range d.Params {
			switch q.Type.(type) { // V takes the first mark of any other for a name
			case *Ident, *Selector:
				if q.Name == nil && d.Lang == "" && isLetter(p.src[q.P]) {
					p.errorAt(q.P, q.E, "a function with a body needs the names of its parameters")
				}
			case *BadExpr:
				if q.Name != nil && q.Name.Name != "" && !q.Mut && q.Kind == 0 && d.Lang == "" {
					p.errorAt(q.Name.P, q.Name.E, "expected the type of `"+q.Name.Name+"`")
				}
			}
		}
		if d.Body = p.hollowed(); d.Body == nil {
			outer, defers := p.types, p.defers
			p.types, p.defers = false, 0
			p.within(func() { d.Body = p.block() })
			d.Body.Types = p.types
			p.types, p.defers = p.types || outer, defers
		}
	}
	d.Span = p.span(start)
	return d
}

const notMut = "a parameter for any number of values cannot be `mut`, `shared` or `atomic`"

// fnName parses the name of a function, which V does not ask for.
func (p *parser) fnName() *Ident {
	if k := p.k(); k == Name || k == LBrace || k == EOF || k.IsKeyword() && !p.nl() || p.startsDecl() {
		return p.name("function name")
	}
	return &Ident{exprNode{p.missing(p.prevEnd())}, ""}
}

// checkParams looks at the parameters of a function that is not only a type.
func (p *parser) checkParams(list []*Param, lang string) {
	for _, q := range list {
		if q.Name != nil && q.Name.Name == "sql" {
			p.errorAt(q.Name.P, q.Name.E, "`sql` is a word of the language, expected a name")
		}
		x := q.Type
		if t, ok := x.(*PrefixType); ok { // `A &)`
			x = t.X
		}
		if _, isBad := x.(*BadExpr); q.Name != nil && lang == "" && !isBad && q.Name.Name[0] >= 'A' && q.Name.Name[0] <= 'Z' {
			p.errorAt(q.Name.P, q.Name.E, "the name of a parameter cannot begin with a capital letter")
		}
		t, ok := q.Type.(*PrefixType)
		if !ok || t.Op != Ellipsis || t.P >= q.E { // `a` of `a, b ...int`
			continue
		}
		if q.Mut {
			p.errorAt(q.P, q.E, notMut)
		} else if q.Name != nil && strings.HasPrefix(strings.TrimLeft(p.src[q.E:], " \t\r\n"), ",") {
			p.errorAt(q.Name.P, q.Name.E, "only the last parameter can take any number of values")
		}
	}
}

func (p *parser) atContract() bool {
	if p.k() != Name || p.peek(1).Kind == Dot {
		return false
	}
	switch p.text(p.tok()) {
	case "requires", "ensures", "decreases", "modifies":
		return true
	}
	return false
}

// contracts parses the conditions between a signature and its body.
func (p *parser) contracts() (out []Expr) {
	if !p.atContract() {
		return nil
	}
	p.withHeader(strictHeader, func() {
		for p.k() != LBrace && p.k() != EOF && !p.startsDecl() {
			before := p.i
			if p.atContract() {
				p.next()
			} else if p.k() == Semi || p.k() == Comma {
				p.next()
			} else {
				out = append(out, p.expr(precLowest))
			}
			if p.i == before {
				break
			}
		}
	})
	return out
}

func (p *parser) signature(d *FnDecl, method bool) {
	if p.k() == LBrack {
		d.TypeParams, d.Constraints = p.typeParams()
	}
	if p.k() != LParen && !p.closesParams() {
		n := p.beforeParams()
		if p.k() == RBrack && p.peek(1).Kind == LParen {
			n = 1
		}
		if n == 0 || method {
			p.unexpected("`(`")
			return
		}
		p.forgive()
		p.i += n
	}
	d.Params = p.params(d.Lang == "", method, true)
	if p.k() == LBrack && !p.nl() && p.peek(1).NL && !p.typeAfterBrackets(0) {
		p.unexpected("`{`")
	}
	if d.Ret = p.result(); !method {
		p.inlineSum(d.Ret)
	}
}

// closesParams reports whether what comes next are parameters without their `(`, which V
// does not ask for.
func (p *parser) closesParams() bool {
	for j := 0; !p.nl() && !p.border(j); j++ {
		switch p.peek(j).Kind {
		case RParen:
			return true
		case LParen, LBrack:
			end := p.closing(j)
			if end < 0 {
				return false
			}
			j = end
		case LBrace, RBrace, Assign, EOF:
			return false
		}
	}
	return false
}

// beforeParams returns how many tokens are before the parameters of a function without a body
// that comes next, or 0. V takes them for parameters too, and does not look for their types.
func (p *parser) beforeParams() (n int) {
	for j := 0; ; j++ {
		switch t := p.peek(j); {
		case t.NL || t.Kind == EOF || t.Kind == Semi:
			return n
		case t.Kind == LBrace:
			return 0
		case t.Kind == LParen && n == 0:
			n = j
		}
	}
}

// inlineSum refuses the other types of `A | B` after the first one, where V only takes one.
func (p *parser) inlineSum(first Expr) {
	if p.k() != Pipe || p.nl() || first == nil {
		return
	}
	p.errorAt(p.pos(), p.tok().End, "several types go in one of their own: `type Name = A | B`")
	for p.got(Pipe) {
		p.typ()
	}
}

// result parses an optional return type on the current line.
func (p *parser) result() Expr {
	if n := p.peek(1); p.k() == KwMut && !p.nl() && (n.NL || n.Kind == LBrace) {
		p.skip()
	}
	if !p.nl() && p.startsType() && !p.atContract() {
		return p.typ()
	}
	return nil
}

// params parses `(a, b int, c string)`. The parameters have names for sure if it is
// named: otherwise `(int, b string)` begins with a type. V only asks for the commas before
// the names of those of functions, not in types nor in the methods of interfaces.
// In a declaration `thread int` is a parameter called `thread`.
func (p *parser) params(named, isType, decl bool) (out []*Param) {
	if p.k() == LParen && p.peek(1).Kind == LParen && (p.closing(0) < 0 || isType && p.namesParam(2)) { // V takes one more
		p.skip()
		if t := p.peek(2); named && !isType && p.peek(1).Kind == Name && t.Kind == Name { // for the name of a parameter
			p.errorAt(t.Pos, t.End, "unexpected `"+p.text(t)+"`, expected `,`")
		}
	}
	open := p.i
	if !p.got(LParen) {
		p.forgive()
	}
	p.within(func() {
		for {
			p.skipSemis()
			if isType && (p.k() == LBrace || p.k() == RBrace) && p.closed(open) {
				p.forgive()
				p.pass()
				continue
			}
			if isType && p.k() == Amp && p.namesParam(1) { // `& a B`
				p.skip()
			}
			if p.k() == RParen || p.k() == EOF || (p.k() == LBrace || p.k() == RBrace) && p.peek(1).Kind != RParen || p.startsDecl() || p.startsForeign() {
				break
			}
			before := p.i
			if (!named || isType) && p.k() == Comma {
				if p.skip(); !isType { // what comes next is a type for sure
					x := p.typ()
					out = append(out, &Param{Span: Span{int32(x.Pos()), int32(x.End())}, Type: x})
					p.got(Comma)
				}
				continue
			}
			if named && !isType && p.beforeType() {
				q := &Param{Name: p.ident()}
				p.skip()
				q.Type = p.typ()
				q.Span = p.span(q.Name.P)
				out = append(out, q)
				p.got(Comma)
				continue
			}
			q := p.param(isType, decl)
			out = append(out, q)
			// V does not look at what follows `...T` nor the types of C.
			spread, _ := q.Type.(*PrefixType)
			whole := isType || q.Name != nil || named && (spread == nil || spread.Op != Ellipsis)
			switch p.k() {
			case Comma:
				p.next()
			case Name:
				if !p.nl() && !isType && whole {
					p.unexpected("`,` or `)`")
				}
			case Pipe:
				if !isType && whole {
					p.inlineSum(q.Type)
				}
				p.got(Comma)
			case Assign:
				if whole {
					p.errorAt(p.pos(), p.tok().End, "a parameter has no default value")
					if p.next(); p.k() != Comma && p.k() != RParen && p.k() != EOF {
						p.expr(precLowest)
					}
				}
				p.got(Comma)
			}
			if p.i == before { // it is not a parameter
				p.skip()
			}
		}
	})
	if p.startsForeign() { // V takes it for more parameters, up to its parenthesis
		p.forgive()
	} else {
		p.want(RParen)
	}
	// In `a, b int` the names without a type share the next one.
	for i := len(out) - 2; i >= 0; i-- {
		q := out[i]
		x, ok := q.Type.(*Ident)
		if q.Name == nil && ok && !isTypeName(x.Name) && out[i+1].Name != nil && (named || !isBasic(x.Name)) {
			q.Name, q.Type = x, out[i+1].Type
		}
	}
	return out
}

// startsForeign reports whether a line comes next that declares a function of another
// language.
func (p *parser) startsForeign() bool {
	return p.k() == KwFn && p.nl() && p.peek(2).Kind == Dot && isForeign(p.text(p.peek(1)))
}

// namesParam reports whether the name of a parameter comes n ahead, with its type after it.
func (p *parser) namesParam(n int) bool {
	if p.peek(n).Kind == KwMut {
		n++
	}
	t := p.peek(n + 1)
	return p.peek(n).Kind == Name && p.startsTypeAt(n+1) && !t.NL && (t.Kind != LBrack || t.Pos > p.peek(n).End)
}

// beforeType reports whether a name comes next and then its type, with a comma between them.
func (p *parser) beforeType() bool {
	if k := p.k(); k != Name && !k.IsKeyword() || p.peek(1).Kind != Comma {
		return false
	}
	switch p.peek(2).Kind {
	case LBrack, Amp, AndAnd, Question:
		return true
	}
	return false
}

func isBasic(name string) bool {
	switch name {
	case "int", "i8", "i16", "i32", "i64", "isize", "u8", "u16", "u32", "u64", "usize", "f32",
		"f64", "bool", "string", "rune", "voidptr", "byteptr", "charptr", "char", "byte", "any",
		"map", "chan", "thread", "uint", "i128", "u128":
		return true
	}
	return false
}

func (p *parser) param(isType, decl bool) *Param {
	from := p.pos()
	q := &Param{}
	for {
		if k := p.k(); (k == KwMut || k == KwShared || k == KwAtomic || k == KwStatic || k == KwVolatile) &&
			p.peek(1).Kind != Comma && p.peek(1).Kind != RParen {
			// `shared T` without a name is a type.
			if n := p.peek(2).Kind; k == KwShared && (n == Comma || n == RParen) {
				break
			}
			// In `shared []T` it is the name.
			if n := p.peek(1); k == KwShared && (n.Kind == LBrack || n.Kind == Amp || n.Kind == Question ||
				p.peek(2).Kind == LBrack && p.peek(2).Pos == n.End || // shared map[K]V
				p.peek(2).Kind == Amp && p.peek(3).Kind == RParen) { // shared T &, that V takes for a type
				break
			}
			q.Mut = q.Mut || k != KwVolatile
			if k == KwShared || k == KwAtomic {
				q.Kind = k
			}
			p.next()
			continue
		}
		break
	}
	if n := p.peek(1); p.k() == Ellipsis && n.Kind == Name && !isBasic(p.text(n)) && p.startsTypeAt(2) { // fn C.f(...values voidptr)
		start := p.pos()
		p.next()
		q.Name = p.ident()
		x := p.typ()
		q.Type = &PrefixType{exprNode{p.span(start)}, Ellipsis, x}
		q.Span = p.span(from)
		return q
	}
	t, n := p.tok(), p.peek(1)
	if !isType && t.Kind != Name && !t.Kind.IsKeyword() && (!p.startsType() || t.Kind == Dollar && n.Kind != Name) { // V takes any mark for the name
		p.skip()
	}
	if !isType && t.Kind.IsKeyword() && t.Kind != KwFn && t.Kind != KwStruct && n.Kind == Comma && p.k() == t.Kind { // `module, a int`
		q.Type = p.ident()
		q.Span = p.span(from)
		return q
	}
	named := t.Kind == Name || t.Kind.IsKeyword() && t.Kind != KwFn && t.Kind != KwStruct && t.Kind != KwNone
	if named {
		s := p.text(t)
		switch {
		case n.Kind == Comma || n.Kind == RParen || n.Kind == EOF || n.Kind == Dot || n.Kind == LBrace:
			named = false
		case n.Kind == LBrack && n.Pos == t.End:
			named = false
		case s == "chan" && n.Kind != KwFn, s == "thread" && !q.Mut:
			named = decl
		}
	}
	if named {
		q.Name = p.ident()
		if k := p.k(); (k == KwMut || k == KwShared || k == KwAtomic) && !p.nl() { // V takes `a mut T` too
			q.Mut = true
			if k != KwMut {
				q.Kind = k
			}
			p.skip()
		}
	}
	q.Type = p.typ()
	if isType && !decl && !named && !p.nl() && p.startsType() { // V takes the type before for the name
		p.forgive()
		q.Type = p.typ()
	}
	q.Span = p.span(from)
	return q
}

// Types.

func (p *parser) startsType() bool { return p.startsTypeAt(0) }

func (p *parser) startsTypeAt(n int) bool {
	switch p.peek(n).Kind {
	case Name, Amp, AndAnd, Question, Not, LBrack, LParen, Ellipsis, Dollar, Star, Lifetime,
		KwFn, KwStruct, KwShared, KwAtomic, KwTypeOf, KwNone, KwUnion, KwVolatile, KwMut, KwType:
		return true
	}
	return false
}

func (p *parser) typ() Expr {
	p.depth++
	x := p.anyType()
	p.depth-- // not in a defer, which these functions are called too often for
	return x
}

func (p *parser) anyType() Expr {
	start := p.pos()
	if p.depth > maxDepth {
		return p.bad("a simpler type")
	}
	switch k := p.k(); k {
	case Lifetime:
		p.next()
		return p.typ()
	case Amp, Star, Ellipsis, KwShared, KwAtomic, KwVolatile, KwMut:
		p.next()
		for k == Ellipsis && p.k() == Ellipsis { // V takes only one of them
			p.skip()
		}
		if k == Ellipsis && (p.k() == RParen || p.k() == Comma) { // fn C.printf(...)
			return &PrefixType{exprNode{p.span(start)}, k, nil}
		}
		if k == Amp && p.inField && p.k() == LBrack && p.peek(1).Kind == RBrack {
			p.errorAt(start, p.peek(1).End, "an array is already a reference, so this is `[]` without the `&`")
		}
		x := p.typ()
		return &PrefixType{exprNode{p.span(start)}, k, x}
	case AndAnd:
		p.next()
		x := p.typ()
		s := p.span(start)
		return &PrefixType{exprNode{s}, Amp, &PrefixType{exprNode{Span{start + 1, s.E}}, Amp, x}}
	case Question, Not:
		p.next()
		if p.nl() || !p.startsType() {
			return &PrefixType{exprNode{p.span(start)}, k, nil}
		}
		x := p.typ()
		return &PrefixType{exprNode{p.span(start)}, k, x}
	case LBrack:
		p.next()
		var n Expr
		if p.k() == DotDot { // [..]T counts its elements
			from := p.next().Pos
			n = &Range{exprNode: exprNode{p.span(from)}}
		} else if p.k() != RBrack {
			p.within(func() { n = p.expr(precLowest) })
		}
		p.mark(RBrack)
		if p.nl() {
			return &ArrayType{exprNode: exprNode{p.span(start)}, Len: n, Elem: p.missingExpr()}
		}
		a := &ArrayType{Len: n, Elem: p.typ()}
		p.packed(a, start)
		a.Span = p.span(start)
		return a
	case LParen:
		p.next()
		t := &TupleType{}
		if p.startsType() {
			t.Elems = append(t.Elems, p.typ())
		}
		for p.got(Comma) && p.k() != RParen {
			t.Elems = append(t.Elems, p.typ())
		}
		p.mark(RParen)
		t.Span = p.span(start)
		return t
	case KwFn:
		p.next()
		for p.k() == KwFn {
			p.skip()
		}
		if p.k() == LBrack {
			p.typeParams()
		}
		if p.k() == Name && !p.nl() && p.peek(1).Kind == LParen { // V takes it for the type of a parameter `fn`
			p.skip()
		}
		t := &FnType{}
		if p.k() == LParen {
			t.Params = p.params(false, true, false)
			for _, q := range t.Params {
				if x, ok := q.Type.(*PrefixType); ok && x.Op == Ellipsis && strings.HasPrefix(p.src[q.P:], "mut") {
					p.errorAt(q.P, q.E, notMut)
				}
			}
			t.Ret = p.result()
		}
		t.Span = p.span(start)
		return t
	case KwStruct, KwUnion:
		if p.peek(1).Kind != LBrace && (p.inField || !p.spare()) { // V knows nothing more of it
			p.next()
			return p.missingExpr()
		}
		d := p.structDecl(start, nil, false, true)
		return &StructType{exprNode{d.Span}, d, d.Union}
	case Dollar:
		if p.inField { // V does not know them here
			return p.missingExpr()
		}
		p.next()
		t := &ComptimeType{Name: p.name("a compile-time type")}
		if p.k() == LParen && p.attached() { // $comptime(f(x))
			p.next()
			p.within(func() {
				for p.k() != RParen && p.k() != EOF && !p.startsDecl() {
					t.Args = append(t.Args, p.expr(precLowest))
					if !p.got(Comma) {
						break
					}
				}
			})
			p.mark(RParen)
		}
		t.Span = p.span(start)
		return t
	case KwNone, KwNil:
		t := p.next()
		return &Lit{exprNode{Span{t.Pos, t.End}}, k, p.text(t)}
	case KwTypeOf:
		x := p.builtinExpr()
		return p.typePath(x)
	case String: // C types spelled as text
		return p.stringLit()
	}
	if p.k() != Name { // for V it is a type without a name
		return p.missingExpr()
	}
	id := p.ident()
	switch id.Name {
	case "map":
		if p.k() == LBrack && p.attached() {
			p.next()
			m := &MapType{}
			m.Key = p.typ()
			p.mark(RBrack)
			if !p.nl() && p.startsType() {
				m.Val = p.typ()
			} else {
				p.unexpected("a value type")
				m.Val = p.missingExpr()
			}
			m.Span = p.span(start)
			return m
		}
	case "chan", "thread":
		if !p.nl() && !p.attached() && p.startsType() && (p.k() != LParen || id.Name == "thread") {
			el := p.typ()
			return &ChanType{exprNode{p.span(start)}, el, id.Name == "thread"}
		}
		return &ChanType{exprNode{p.span(start)}, nil, id.Name == "thread"}
	}
	if isBasic(id.Name) && p.k() == LBrack { // [2]int[1, 2]
		return id
	}
	return p.typePath(id)
}

// packed parses what makes an array keep its numbers one after another, without the bits that
// they do not use: [8]u7{packed: true}, or []u7{len: 8, packed: true}, which is the same type.
func (p *parser) packed(a *ArrayType, start int32) {
	if p.k() != LBrace || p.nl() {
		return
	}
	n, is, i := a.Len, false, 1
	for ; p.peek(i).Kind != RBrace; i += 3 {
		if i > 1 && (p.peek(i).Kind == Comma || p.peek(i).Kind == Semi) {
			i++
			if p.peek(i).Kind == RBrace {
				break
			}
		}
		if p.peek(i).Kind != Name || p.peek(i+1).Kind != Colon {
			return
		}
		switch v := p.peek(i + 2); p.text(p.peek(i)) {
		case "packed":
			if is || v.Kind != KwTrue {
				return
			}
			is = true
		case "len":
			if n != nil || v.Kind != Number {
				return
			}
			n = &Lit{exprNode{Span{v.Pos, v.End}}, Number, p.text(v)}
		default:
			return
		}
	}
	if !is || n == nil {
		return
	}
	a.Len, a.Packed = n, true
	p.i += i
	p.next()
	count, _ := n.(*Lit)
	elem, _ := a.Elem.(*Ident)
	switch {
	case count == nil || strings.Trim(count.Text, "0123456789") != "" || count.Text[0] == '0':
		p.errorAt(start, p.prevEnd(), "the length of a packed array is a number, written in decimal and greater than 0")
	case elem == nil || !hasWidth(elem.Name):
		p.errorAt(start, p.prevEnd(), "a packed array holds integers whose name tells how many bits they have, as `u7`")
	}
}

// hasWidth reports whether name is that of an integer with some number of bits, as i32 or u7.
func hasWidth(name string) bool {
	return len(name) > 1 && len(name) < 7 && (name[0] == 'i' || name[0] == 'u') && name[1] != '0' && strings.Trim(name[1:], "0123456789") == ""
}

// typePath parses the rest of mod.Type[Args].
func (p *parser) typePath(x Expr) Expr {
	start := int32(x.Pos())
	for {
		switch {
		case p.k() == Dot && !p.nl():
			p.next()
			for p.k() == Dot {
				p.skip()
			}
			if p.k() != Name || p.nl() && !isTypeName(p.text(p.tok())) {
				if id, ok := x.(*Ident); p.k() == Name && !(ok && isForeign(id.Name)) { // of what is in the next line, but V takes it for the type
					p.unexpected("a type name")
				}
				id := &Ident{exprNode{p.missing(p.prevEnd())}, ""}
				x = &Selector{exprNode{p.span(start)}, x, id}
				if p.k() == LBrack && p.attached() { // mod.[int], where the name comes later
					continue
				}
				return x
			}
			sel := p.ident()
			x = &Selector{exprNode{p.span(start)}, x, sel}
		case p.k() == LBrack && p.attached() && p.peek(1).Kind != KwIf && // [2]T[if a { b } else { c }] is a value
			(p.peek(1).Kind != RBrack || !p.typeAfterBrackets(0)): // the key of map[T[]int is not closed
			p.next()
			ix := &Index{X: x}
			for p.k() != RBrack && p.k() != EOF {
				if p.k() == Lifetime {
					p.next()
				} else if k := p.k(); k == Number || k == String || k == Rune {
					ix.Args = append(ix.Args, p.expr(precLowest))
				} else if !p.startsType() {
					break
				} else {
					ix.Args = append(ix.Args, p.typ())
				}
				if !p.got(Comma) {
					break
				}
				for p.k() == Comma {
					p.skip()
				}
			}
			p.mark(RBrack)
			ix.Span = p.span(start)
			x = ix
		default:
			return x
		}
	}
}

func (p *parser) bad(want string) *BadExpr {
	p.unexpected(want)
	e := p.prevEnd()
	if t := p.tok(); !t.NL && t.Kind != EOF {
		e = t.Pos
	}
	return &BadExpr{exprNode: exprNode{p.missing(e)}}
}

// Statements.

func (p *parser) block() *Block { return p.blockOf(p.stmt) }

func (p *parser) blockOf(stmt func() Stmt) *Block {
	b := &Block{RBrace: -1}
	b.P = p.pos()
	decls, branch, flagged := p.inDecls, p.branch, p.flagged // only for this block, not for those inside it
	p.inDecls, p.branch, p.flagged = false, false, false
	if p.k() != LBrace {
		b.P = p.prevEnd()
		if int(p.gapAt) == p.i+1 { // something else is missing before it
			b.P = max(b.P, p.gap)
		}
		b.E = b.P
	}
	at := p.i
	ends := branch && p.k() != LBrace && p.elseAhead(0) // before `else`, without a brace
	if ends {
		p.forgive()
	} else if !p.opens() {
		return b
	}
	inBranch, casts := p.inBranch, p.casts
	if p.casts = 0; ends {
		p.inBranch = 0
	} else if (branch || flagged) && p.i > at {
		p.inBranch = at
	}
	p.within(func() {
		for {
			p.skipSemis()
			if p.k() == RBrace {
				b.RBrace = p.pos()
				p.next()
				return
			}
			if branch && p.k() == KwElse {
				return
			}
			if p.k() == EOF && p.open {
				p.open = false
				return
			}
			if p.k() == EOF || !decls && p.startsDecl() {
				p.stray = p.stray || decls // perhaps the lexer took its end for that of a function
				p.errorAt(b.P, b.P+1, "this `{` is never closed")
				return
			}
			before := p.i
			b.Stmts = append(b.Stmts, stmt())
			if p.apart(); p.i == before {
				t := p.next()
				p.errorAt(t.Pos, t.End, "unexpected `"+p.describe(t)+"`")
			}
		}
	})
	p.inBranch, p.casts = inBranch, casts
	b.Span = p.span(b.P)
	return b
}

func (p *parser) stmt() Stmt {
	p.depth++
	s := p.anyStmt()
	p.depth--
	return s
}

func (p *parser) anyStmt() Stmt {
	start := p.pos()
	if p.depth > maxDepth {
		p.unexpected("simpler code")
		p.next()
		return &BadStmt{stmtNode{p.span(start)}}
	}
	n := p.peek(1)
	switch k := p.k(); k {
	case Semi:
		p.next()
		return &EmptyStmt{stmtNode{p.span(start)}}
	case AttrOpen:
		p.attrs()
		return p.stmt()
	case Hash:
		p.checkDirective()
		p.next()
		return &HashStmt{stmtNode{p.span(start)}}
	case KwReturn:
		if p.defers > 0 {
			p.errorAt(start, p.tok().End, "`defer` runs when the function has already returned, so it cannot return")
		}
		p.next()
		r := &Return{}
		if k := p.k(); k != RBrace && k != Semi && (!p.nl() || k != EOF && p.indent(p.pos()) > p.indent(start)) {
			r.Results = p.exprList()
		}
		r.Span = p.span(start)
		return r
	case KwGo, KwSpawn:
		if n.Kind == Define {
			p.errorAt(start, p.tok().End, "`"+p.text(p.tok())+"` is a word of the language, expected the name of a variable")
			lhs := []Expr{p.ident()}
			p.next()
			rhs := p.exprList()
			vars, _ := p.bindings(lhs, len(rhs))
			return &DefineStmt{stmtNode{p.span(start)}, vars, rhs}
		}
	case KwFor:
		return p.forStmt(nil)
	case KwBreak, KwContinue, KwGoto:
		p.next()
		b := &Branch{Kind: k}
		if p.k() == Name && !p.nl() {
			b.Label = p.ident()
		}
		b.Span = p.span(start)
		return b
	case KwDefer:
		if p.defers > 0 {
			p.errorAt(start, p.tok().End, "a `defer` cannot be inside of another one")
		}
		p.next()
		d := &Defer{}
		if p.k() == LParen { // defer(fn) { }
			p.next()
			if t := p.tok(); !p.got(KwFn) && p.k() != RParen {
				p.errorAt(t.Pos, t.End, "a `defer` runs at the end of its block, or of the function with `defer(fn)`")
			}
			for p.k() != RParen && p.k() != EOF && p.k() != LBrace {
				p.next()
			}
			p.mark(RParen)
		}
		unsafes := p.unsafes
		p.defers, p.unsafes = p.defers+1, 0
		d.Body = p.block()
		p.defers, p.unsafes = p.defers-1, unsafes
		d.Span = p.span(start)
		return d
	case KwAssert:
		p.next()
		a := &Assert{X: p.expr(precLowest)}
		if p.got(Comma) {
			a.Msg = p.expr(precLowest)
		} else {
			switch p.k() {
			case Semi, RBrace, EOF, KwReturn, KwBreak, KwContinue, DotDot:
			default:
				if !p.nl() && p.toks[p.i-1].Kind != DotDot { // V takes any mark for the end of a range
					p.unexpected("`,`")
				}
			}
		}
		a.Span = p.span(start)
		return a
	case KwAsm:
		return p.asmStmt()
	case KwFn:
		if n.Kind == Name && !n.NL {
			return p.fnDecl(start, nil, false)
		}
	case KwConst:
		return p.constDecl(start, nil, false)
	case KwStruct:
		p.types = true
		return p.structDecl(start, nil, false, false)
	case KwEnum:
		if n.Kind == Name {
			p.types = true
			return p.enumDecl(start, nil, false)
		}
	case KwType:
		if n.Kind == Name && p.peek(2).Kind == Assign {
			p.types = true
			return p.typeDecl(start, nil, false)
		}
	case KwImport:
		if n.Kind == Name && !n.NL {
			return p.importDecl()
		}
	case Dollar:
		if n.Kind == KwFor {
			p.next()
			return p.forStmt(nil)
		}
	case LBrace:
		if !p.looksMapLit() {
			return p.block()
		}
	case Name:
		if n.Kind == Colon && !n.NL {
			id := p.ident()
			p.next()
			if p.k() == KwFor {
				return p.forStmt(id)
			}
			return &LabelStmt{stmtNode{p.span(start)}, id}
		}
	}
	s := p.simpleStmt(true)
	p.attrsInline() // a = b @[freed]
	return s
}

// looksMapLit tells the map literal `{'a': 1}` from a block.
func (p *parser) looksMapLit() bool {
	a, b := p.peek(1), p.peek(2)
	switch a.Kind {
	case String, Number, Rune:
		return b.Kind == Colon
	case Name:
		return b.Kind == Colon && p.peek(3).Kind != KwFor && !p.peek(3).NL
	case Dot:
		return p.peek(3).Kind == Colon
	case Ellipsis:
		return true
	}
	return false
}

func (p *parser) exprList() (out []Expr) {
	for {
		out = append(out, p.expr(precLowest))
		if p.k() != Comma {
			return out
		}
		p.next()
	}
}

// simpleStmt parses an expression, assignment or definition.
func (p *parser) simpleStmt(appends bool) Stmt {
	start, first, let := p.pos(), p.k(), len(p.loose)
	var lhs []Expr
	for {
		lhs = append(lhs, p.lhsExpr(appends && len(lhs) == 0))
		if p.k() != Comma {
			break
		}
		p.next()
		if p.nl() && p.k() == RBrace {
			break
		}
	}
	if appends && len(lhs) == 1 && p.k() == Name && !p.nl() {
		line, _, _ := strings.Cut(p.src[p.pos():], "\n")
		if id := name(lhs[0]); id != nil && strings.Contains(line, ":=") {
			p.errorAt(id.P, id.E, "unexpected `"+id.Name+"` before another name")
		}
	}
	op := p.k()
	if !op.IsAssign() || p.nl() {
		if len(lhs) == 1 {
			if op == RParen && appends && !ownStatement(first) {
				p.ended(let, "the end of the statement")
			}
			return &ExprStmt{stmtNode{p.span(start)}, lhs[0]}
		}
		// A bare list is the value of a block: `{ a, b }`.
		return &Return{stmtNode{p.span(start)}, lhs}
	}
	if len(lhs) > 1 && op != Define && op != Assign {
		p.unexpected("`=` or `:=`")
	}
	p.next()
	rhs := p.exprList()
	if p.k().IsAssign() {
		p.ended(let, "the end of the statement")
	}
	if op == Define {
		if vars, ok := p.bindings(lhs, len(rhs)); ok {
			return &DefineStmt{stmtNode{p.span(start)}, vars, rhs}
		}
	}
	return &AssignStmt{stmtNode{p.span(start)}, op, lhs, rhs}
}

// ended refuses the token at the cursor if it is in the line of a statement that has ended. It is
// not sure if something else was let go in it, that is how many there were when it began.
func (p *parser) ended(let int, want string) {
	if len(p.loose) == let && !p.nl() && endsLine(p.toks[p.i-1].Kind) {
		p.unexpected(want)
	}
}

// ownStatement reports whether what begins with k is a statement of its own for V, which then
// does not look at what comes after it.
func ownStatement(k Kind) bool {
	switch k {
	case KwIf, KwMatch, KwUnsafe, KwLock, KwRLock, KwSelect, KwGo, KwSpawn, Dollar:
		return true
	}
	return false
}

// name returns the name that x is, perhaps with `mut` before it, or nil.
func name(x Expr) *Ident {
	for {
		m, ok := x.(*MutExpr)
		if !ok {
			id, _ := x.(*Ident)
			return id
		}
		x = m.X
	}
}

func (p *parser) lhsExpr(appends bool) Expr {
	start := p.pos()
	if p.k() == KwShared && p.peek(1).Kind == KwShared && p.peek(2).Kind != Define { // a variable called `shared`
		p.skip()
	}
	switch k := p.k(); k {
	case KwMut, KwShared, KwStatic, KwVolatile, KwAtomic:
		if n := p.peek(1).Kind; k != KwMut && !(n == Name || n == KwMut || n.IsKeyword() && n != KwIn && n != KwIs) {
			break
		}
		mod := p.next()
		if t := p.tok(); appends && t.Kind == Name && k != KwStatic && k != KwVolatile && p.text(t) == "_" {
			p.errorAt(mod.Pos, mod.End, "`_` keeps nothing, so it cannot be `"+k.String()+"`")
		}
		x := p.lhsExpr(false)
		return &MutExpr{exprNode{p.span(start)}, k, x}
	}
	p.left = start
	return p.exprFrom(p.unary(), precLowest, appends)
}

// bindings returns what a declaration with some values gives names to.
func (p *parser) bindings(lhs []Expr, values int) ([]*Binding, bool) {
	out := make([]*Binding, 0, len(lhs))
	for _, x := range lhs {
		b := &Binding{Span: Span{int32(x.Pos()), int32(x.End())}}
		for {
			m, ok := x.(*MutExpr)
			if !ok {
				break
			}
			if m.Kind == KwMut {
				b.Mut = true
			} else {
				b.Kind = m.Kind
			}
			x = m.X
		}
		id, ok := x.(*Ident)
		if !ok {
			at := Span{int32(x.Pos()), int32(x.End())}
			if _, isBad := x.(*BadExpr); isBad {
			} else if len(lhs) > 1 && values == 1 { // V does not look at them
				p.loose = append(p.loose, Error{Pos: at.P, End: at.E})
			} else {
				p.errorAt(at.P, at.E, "expected a name on the left of `:=`")
			}
			return nil, false
		}
		b.Name = id
		out = append(out, b)
	}
	return out, true
}

func (p *parser) binding() *Binding {
	b := &Binding{}
	start := p.pos()
	for (p.k() == KwMut || p.k() == KwShared || p.k() == KwAtomic) &&
		(p.peek(1).Kind == Name || p.peek(1).Kind.IsKeyword() && p.peek(1).Kind != KwIn) {
		if k := p.next().Kind; k == KwMut {
			b.Mut = true
		} else {
			b.Kind = k
		}
	}
	b.Name = p.name("a variable name")
	b.Span = p.span(start)
	return b
}

// bindingsBefore reports whether the tokens from the current one are a list of
// names followed by end.
func (p *parser) bindingsBefore(end Kind) bool {
	for j := 0; ; {
		for k := p.peek(j).Kind; (k == KwMut || k == KwShared || k == KwAtomic) &&
			p.peek(j+1).Kind != end && p.peek(j+1).Kind != Comma; k = p.peek(j).Kind {
			j++
		}
		if k := p.peek(j).Kind; k != Name && !k.IsKeyword() {
			return false
		}
		j++
		if k := p.peek(j).Kind; k == end {
			return true
		} else if k != Comma {
			return false
		}
		j++
	}
}

func (p *parser) bindingList() (out []*Binding) {
	for {
		out = append(out, p.binding())
		if !p.got(Comma) {
			return out
		}
	}
}

// checkForIn looks at what a loop goes through and at the names that it gives.
func (p *parser) checkForIn(f *ForIn) {
	if f.Comptime {
		if at := int32(f.X.Pos()); p.src[at:f.X.End()] != "" && p.src[at] == '$' {
			p.errorAt(at, at+1, "the type that `$for` goes through is written without `$`")
		} else if s, ok := f.X.(*Selector); ok {
			switch s.Sel.Name {
			case "methods", "fields", "values", "variants", "attributes", "params", "":
			default:
				p.errorAt(s.Sel.P, s.Sel.E, "`$for` goes through `methods`, `fields`, `values`, `variants`, `attributes` or `params`")
			}
		}
		return
	}
	r, isRange := f.X.(*Range)
	if i := slices.IndexFunc(f.Vars, func(v *Binding) bool { return v.Mut }); isRange && i >= 0 {
		p.errorAt(f.Vars[i].P, f.Vars[i].E, "the variable of a range cannot be `mut`")
	} else if isRange && len(f.Vars) == 2 {
		p.errorAt(f.Vars[0].P, f.Vars[0].E, "a range has no index: write `for i in a..b`")
	}
	if isRange && r.Lo != nil && r.Hi != nil {
		if i := strings.Index(p.src[r.Lo.End():r.Hi.Pos()], "..."); i >= 0 {
			at := int32(r.Lo.End() + i)
			p.errorAt(at, at+3, "a loop goes through `a..b`, without b; only `match` has `a...b`")
		}
	}
	if len(f.Vars) == 2 && f.Vars[0].Mut && !isRange {
		p.errorAt(f.Vars[0].P, f.Vars[0].E, "the index of an array, or the key of a map, cannot be `mut`")
	}
}

func (p *parser) forStmt(label *Ident) Stmt {
	start := p.pos()
	comptime := p.i > 0 && p.toks[p.i-1].Kind == Dollar
	if comptime {
		start = p.prevEnd() - 1
	}
	if label != nil {
		start = label.P
	}
	p.next()
	if comptime && p.k() == KwFor || (p.k() == RParen || p.k() == RBrack) && p.peek(1).Kind == LBrace {
		p.skip()
	}
	unnamed := comptime && p.k() == KwIn
	if n := p.peek(1); unnamed || p.bindingsBefore(KwIn) || comptime && p.k() == Name && (n.Kind == Name || n.Kind == String) && !n.NL {
		f := &ForIn{Label: label, Comptime: comptime}
		if unnamed {
			at := p.missing(p.prevEnd())
			f.Vars = []*Binding{{Span: at, Name: &Ident{exprNode{at}, "_"}}}
		} else {
			f.Vars = p.bindingList()
		}
		if !p.got(KwIn) { // `$for` does without it
			p.forgive()
		}
		p.withHeader(strictHeader, func() {
			if p.k() == KwMut {
				p.next()
			}
			f.X = p.expr(precLowest)
		})
		p.checkForIn(f)
		f.Body = p.block()
		f.Span = p.span(start)
		return f
	}
	f := &For{Label: label}
	if p.k() != LBrace {
		p.withHeader(strictHeader, func() {
			var first Stmt
			if p.k() != Semi {
				first = p.simpleStmt(false)
			}
			_, isExpr := first.(*ExprStmt)
			if _, isList := first.(*Return); isList {
				f.Init = first
				return
			}
			if semi := p.got(Semi); semi || !isExpr && p.startsExpr() { // V does not ask for it
				f.Init = first
				if !semi {
					p.forgive()
				}
				if p.k() != Semi && p.k() != LBrace {
					f.Cond = p.expr(precLowest)
				}
				if !p.got(Semi) {
					p.forgive()
				}
				if p.k() != LBrace {
					f.Post = p.simpleStmt(false)
					if d, ok := f.Post.(*DefineStmt); ok {
						p.errorAt(d.P, d.E, "what a loop does after each time cannot declare a variable")
					}
				}
				return
			}
			if isExpr && p.nl() && p.headerFollows() { // V does nothing with the first, nor after each time
				f.Init = first
				f.Cond = p.expr(precLowest)
				if p.k() == RParen {
					p.skip()
				}
			} else if isExpr {
				f.Cond = first.(*ExprStmt).X
			} else {
				f.Init = first
				p.unexpected("`;`")
			}
		})
	}
	if m, ok := f.Cond.(*Match); ok {
		p.errorAt(m.P, m.P+int32(len("match")), "a loop cannot go over a `match`")
		if p.k() != LBrace {
			f.Body = &Block{Span: Span{m.E, m.E}, RBrace: -1}
			f.Span = p.span(start)
			return f
		}
	}
	_, isList := f.Init.(*Return)
	alone := isList || f.Cond != nil && f.Init == nil && f.Post == nil
	if alone && p.k() != LBrace && !p.spare() && (!p.lineEnds() || p.k() == RBrace || p.k() == EOF || p.callsFollow()) {
		f.Body = &Block{Span: p.missing(p.prevEnd()), RBrace: -1} // V forgets the loop
	} else {
		f.Body = p.block()
	}
	f.Span = p.span(start)
	return f
}

// headerFollows reports whether what a loop has before its body goes on in this line, as in
// `for a\n(b) {` and `for (a\nb) {`.
func (p *parser) headerFollows() bool {
	for n, depth := 0, 0; ; n++ {
		switch t := p.peek(n); {
		case t.Kind == LBrace && n > 0 && depth <= 0:
			return true
		case t.NL && n > 0, t.Kind == EOF, t.Kind == LBrace, t.Kind.IsKeyword(), t.Kind == Define, t.Kind == Assign:
			return false
		case t.Kind == LParen, t.Kind == LBrack:
			depth++
		case t.Kind == RParen, t.Kind == RBrack:
			depth--
		}
	}
}

// callsFollow reports whether the next two lines are calls. V takes them for the rest of
// what a loop has before its body.
func (p *parser) callsFollow() bool {
	n := 0
	for range 2 {
		for p.peek(n).Kind == Name && p.peek(n+1).Kind == Dot {
			n += 2
		}
		if p.peek(n).Kind != Name || p.peek(n+1).Kind != LParen {
			return false
		}
		end := p.closing(n + 1)
		if end < 0 || !p.peek(end+1).NL {
			return false
		}
		n = end + 1
	}
	return true
}

func (p *parser) asmStmt() Stmt {
	start := p.pos()
	p.next()
	for !p.nl() && p.k() != LBrace && p.k() != EOF {
		p.next()
	}
	s := &Asm{}
	part := 0 // the code, what it writes, what it reads, and what it spoils
	writes, end := 0, 0
	var code []*Ident
	named := map[string]bool{}
	s.Body, _ = p.skipBraces(func() bool {
		switch {
		case p.k() == Semi:
			switch part++; part {
			case 1:
				writes = p.i + 1
			case 2:
				end = p.i
			}
		case p.k() == Name && part == 0:
			code = append(code, p.ident())
			return true
		case p.k() == LParen && (part == 1 || part == 2):
			p.next()
			if p.k() == RParen {
				return false
			}
			p.within(func() { s.Args = append(s.Args, p.expr(precLowest)) })
			if id, ok := s.Args[len(s.Args)-1].(*Ident); ok && p.peek(1).Kind != KwAs {
				named[id.Name] = true
			}
			return true
		}
		return false
	})
	if part == 1 {
		end = p.i
	}
	if part > 0 {
		s.Out = min(p.asmOutputs(p.toks[writes:end]), len(s.Args))
	}
	s.Names = slices.DeleteFunc(code, func(id *Ident) bool { return !named[id.Name] })
	s.Span = p.span(start)
	return s
}

// asmOutputs counts the values in what an asm block writes. V reads there one
// `[name] "=r" (x) as name` after another, and stops at the first that is not written so.
func (p *parser) asmOutputs(toks []Token) (n int) {
	for i := 0; i < len(toks); n++ {
		if toks[i].Kind == LBrack {
			for i < len(toks) && toks[i].Kind != RBrack {
				i++
			}
			i++
		}
		for from := i; i < len(toks) && toks[i].Kind != LParen; i++ { // "=r"
			if i > from && toks[i].Pos > toks[i-1].End || strings.ContainsAny(p.text(toks[i]), " (") {
				return n
			}
		}
		depth := 0
		for ; i < len(toks); i++ {
			switch toks[i].Kind {
			case LParen:
				depth++
			case RParen:
				depth--
			}
			if depth == 0 {
				break
			}
		}
		if i >= len(toks) {
			return n
		}
		if i++; i < len(toks) && toks[i].Kind == KwAs {
			i += 2
		}
	}
	return n
}

// skipBraces skips a balanced { ... } whose contents are not V. take is called before
// each token that is not in other braces, and tells if it has gone past it. It returns
// where they are, and where those inside of them are.
func (p *parser) skipBraces(take func() bool) (all Span, inside []Span) {
	start := p.pos()
	if !p.want(LBrace) {
		return Span{start, start}, nil
	}
	open := []int32{start}
	for len(open) > 0 && p.k() != EOF && !p.startsDecl() {
		if len(open) == 1 && take != nil && take() {
			continue
		}
		switch t := p.next(); t.Kind {
		case LBrace:
			open = append(open, t.Pos)
		case RBrace:
			last := len(open) - 1
			if last > 0 {
				inside = append(inside, Span{open[last], t.End})
			}
			open = open[:last]
		}
	}
	return p.span(start), inside
}

// checkDirective looks at a line such as `#flag -lm`.
func (p *parser) checkDirective() {
	t := p.tok()
	text := p.text(t)[1:]
	name, rest := text, ""
	if i := strings.IndexAny(text, " \t"); i >= 0 {
		name, rest = text[:i], strings.TrimSpace(text[i:])
	}
	switch {
	case strings.HasPrefix(name, "!") && t.Pos > 0:
		p.errorAt(t.Pos, t.End, "the program that runs a script goes in its first line")
	case name == "flag" && rest == "":
		p.errorAt(t.Pos, t.End, "expected the flags for the compiler of C after `#flag`")
	case name == "line":
		if !t.NL {
			p.errorAt(t.Pos, t.End, "`#line` goes in a line of its own")
		} else if msg := lineDirective(rest); msg != "" {
			p.errorAt(t.Pos, t.End, "in `#line`, "+msg)
		}
	}
}

// lineDirective tells what is wrong in `42 "file.v"`, which `#line` takes.
func lineDirective(s string) string {
	number, file, _ := strings.Cut(strings.ReplaceAll(s, "\t", " "), " ")
	if n, err := strconv.ParseInt(number, 10, 32); err != nil || n <= 0 || !isDigit(number[0]) {
		return "expected the number of a line, from 1 on"
	}
	file = strings.TrimSpace(file)
	if file == "" || strings.HasPrefix(file, "//") {
		return ""
	}
	if file[0] != '"' && file[0] != '\'' {
		return "the name of the file goes between quotes"
	}
	end, ok := stringEnd(file, 0, file[0], 'c', 0)
	if rest := strings.TrimSpace(file[min(end, len(file)):]); !ok || end < 3 {
		return "expected the name of a file"
	} else if rest != "" && !strings.HasPrefix(rest, "//") {
		return "there is something after the name of the file"
	}
	return ""
}
