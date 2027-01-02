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
	inSql   bool // only the tokens of a block of sql, which has no errors of its own
	inDecls bool // the next block holds declarations: those of a file inside `$if`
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
	inSpec          bool     // the methods of a `spec interface`, which have contracts
	names           []string // of the attributes that are being parsed
	// noCasts has the tokens after an `&` where pointerCast found none. To look again, once
	// for each level of `&A[[&A[[`, would take twice as long with each of them.
	noCasts map[int]bool
	stray   bool // a brace closes nothing outside of the declarations, or one is missing there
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

// skip leaves out a token that has no place here.
func (p *parser) skip() {
	t := p.next()
	if t.Kind == Hash && strings.HasPrefix(p.text(t), "#line") {
		p.errorAt(t.Pos, t.End, "`#line` goes between statements")
		return
	}
	p.errorAt(t.Pos, t.End, "unexpected `"+p.describe(t)+"`")
}

// joined refuses the token at the cursor if V ends the line before it, where the code goes on.
func (p *parser) joined() {
	if t := p.tok(); p.lineEnds() && t.Kind != EOF {
		p.errorAt(t.Pos, t.End, "a line cannot begin with this `"+p.describe(t)+"`")
	}
}

// gotMut takes a `mut`, and refuses another one after it.
func (p *parser) gotMut() bool {
	if !p.got(KwMut) {
		return false
	}
	for p.k() == KwMut && !p.nl() {
		p.skip()
	}
	return true
}

// strayDollar refuses the `$` of `if$ a`, which goes before the word.
func (p *parser) strayDollar() {
	if t := p.tok(); t.Kind == Dollar && !t.NL && p.peek(1).Pos > t.End {
		p.errorAt(t.Pos, t.End, "this `$` goes before the `"+p.describe(p.toks[p.i-1])+"`")
		p.next()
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

// wantHere is want for what cannot be in another line.
func (p *parser) wantHere(k Kind) bool {
	if p.k() == k {
		p.joined()
	}
	return p.want(k)
}

// lineEnds reports whether the token at the cursor is in another line for V, which only ends
// one after some tokens.
func (p *parser) lineEnds() bool {
	return p.nl() && (p.i == 0 || endsLine(p.toks[p.i-1].Kind))
}

// skipLine goes to the end of the line.
func (p *parser) skipLine() {
	for p.k() != Semi && p.k() != EOF && !p.nl() {
		p.next()
	}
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
	f()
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
	if t := p.tok(); t.Kind == Dollar && p.peek(1).Kind == KwIf {
		p.errorAt(t.Pos, t.End, "the condition of an attribute has no `$`: `@[if linux]`")
		p.next()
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
		if t := p.tok(); t.Kind == LBrack || t.Kind == Colon {
			p.errorAt(t.Pos, t.End, "unexpected `"+p.describe(t)+"`, expected the name of an attribute")
		} else if name := p.text(t); t.Kind == Name && name[0] == '@' {
			p.errorAt(t.Pos, t.End, "the `@` of an attribute is before its bracket: `@["+name[1:]+"]`")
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
			var given []string // names of what is between the parentheses
			for p.k() != RParen && p.k() != EOF && !p.startsDecl() {
				if t := p.tok(); t.Kind == Name && p.peek(1).Kind == Colon {
					if slices.Contains(given, p.text(t)) {
						p.errorAt(t.Pos, t.End, "`"+p.text(t)+"` is already there")
					}
					given = append(given, p.text(t))
				}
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
	p.joined()
	p.want(RBrack)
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
			if from = -1; p.attached() {
				p.errorAt(p.pos(), p.tok().End, "expected `@` before the `[` of an attribute")
			}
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
		sel.Sel = p.name("the name of an attribute")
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
		p.want(RParen)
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
			if !p.sound(f) {
				return
			}
			if f.Module == nil || f.Module.Name.Name == "main" {
				p.whole(f)
			} else {
				p.besides(flat(f.Decls))
			}
			return
		}
		before := p.i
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
		if m, ok := d.(*ModuleDecl); ok && slices.ContainsFunc(f.Decls, func(d Stmt) bool {
			switch d.(type) {
			case *HashStmt, *EmptyStmt:
				return false
			}
			return true
		}) {
			at := m.Name.P - int32(len("module ")) // without its attributes
			p.errorAt(max(at, m.P), m.Name.E, "the module of a file is declared before everything else")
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
		if e.Msg == "" {
			continue
		}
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

// flat returns the declarations of a file with those in the branches of its `$if` and `$match`.
func flat(all []Stmt) (out []Stmt) {
	for _, d := range all {
		switch d := d.(type) {
		case *ComptimeIfDecl:
			for _, b := range d.If.Branches {
				out = append(out, flat(b.Body.Stmts)...)
			}
			continue
		case *ExprStmt:
			if m, ok := d.X.(*Match); ok && m.Comptime {
				for _, b := range m.Branches {
					out = append(out, flat(b.Body.Stmts)...)
				}
				continue
			}
		}
		out = append(out, d)
	}
	return out
}

// whole looks at what a file cannot have all at once. In broken code the statements may
// be those of a function that ended too early.
func (p *parser) whole(f *File) {
	all := flat(f.Decls)
	script := false   // there are statements outside of functions
	var beside Stmt   // the first one that is in the line of something else
	last := int32(-1) // where the line ends of the last one that is wrong
	main := slices.ContainsFunc(all, func(d Stmt) bool {
		fn, ok := d.(*FnDecl)
		return ok && fn.Receiver == nil && fn.Static == nil && fn.Lang == "" && fn.Name.Name == "main"
	})
	for i, d := range all {
		var name *Ident
		switch d := d.(type) {
		case *ModuleDecl, *ImportDecl, *HashStmt, *EmptyStmt, *Asm:
			continue
		case *ExprStmt:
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
			case "dump", "sizeof", "typeof", "isreftype":
				p.errorAt(name.P, name.E, "`"+name.Name+"` is a function of the language, which cannot be declared again")
			}
		}
		switch {
		case name != nil && script:
			p.errorAt(name.P, name.E, "in a file with statements outside of functions, the declarations go before them")
		case name != nil && beside != nil:
			p.errorAt(int32(beside.Pos()), min(int32(beside.End()), int32(lineEnd(p.src, beside.Pos()))), "a statement outside of functions goes after all the declarations")
			beside = nil
		case name != nil:
		case main && int32(d.Pos()) > last:
			last = int32(lineEnd(p.src, d.Pos()))
			msg := "this file has a function `main`, which its statements belong in"
			if x, ok := d.(*ExprStmt); ok && i+1 < len(all) && all[i+1].Pos() < int(last) {
				if id, ok := x.X.(*Ident); ok { // `strut Foo {`
					msg = "unexpected `" + id.Name + "`, expected a declaration"
				}
			}
			p.errorAt(int32(d.Pos()), min(int32(d.End()), last), msg)
		case main:
		case alone(p.src, all, i):
			script = true
		case beside == nil:
			beside = d
		}
	}
	if beside != nil && !main {
		p.besides(all)
	}
}

// besides reports a value that is in the line of another statement outside of functions, where it does nothing.
func (p *parser) besides(all []Stmt) {
	for i, next := range all[min(1, len(all)):] {
		if id := called(all[i]); id != nil && !apart(p.src, all, i+1) {
			if _, ok := next.(*Block); ok { // `main() {`
				p.errorAt(id.P, id.E, "expected `fn` before `"+id.Name+"`, which has a body")
				return
			}
		}
		if !apart(p.src, all, i+1) && (isValue(all[i]) || isValue(next) && apart(p.src, all, i+2)) {
			at, _ := slices.BinarySearchFunc(p.toks, next.Pos(), func(t Token, pos int) int { return int(t.Pos) - pos })
			t := p.toks[at]
			p.errorAt(t.Pos, t.End, "unexpected `"+p.describe(t)+"`, expected the end of the line")
			return
		}
	}
}

// called returns the name of what s calls, if that is all of it.
func called(s Stmt) *Ident {
	if x, ok := s.(*ExprStmt); ok {
		if c, ok := x.X.(*Call); ok {
			id, _ := c.Fn.(*Ident)
			return id
		}
	}
	return nil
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
	return apart(src, all, i) && apart(src, all, i+1)
}

// apart reports whether the statement i is not in the line of the one before.
func apart(src string, all []Stmt, i int) bool {
	return i == 0 || i == len(all) || strings.ContainsAny(src[all[i-1].End():all[i].Pos()], "\n;")
}

func (p *parser) topLevel() Stmt {
	start := p.pos()
	attrs := p.attrs()
	pub := false
	for p.k() == KwPub {
		if pub {
			p.skip()
			continue
		}
		p.next()
		pub = true
	}
	comptime := p.peek(1).Kind == KwFn && !p.peek(1).NL && p.atWord("comptime")
	spec := (p.peek(1).Kind == KwFn || p.peek(1).Kind == KwInterface) && p.atWord("spec")
	if comptime || spec {
		if t := p.next(); spec && pub {
			p.errorAt(t.Pos, t.End, "what is only for contracts is never `pub`")
		}
	}
	switch p.k() {
	case LBrack: // for V it is an attribute
		if n := p.closing(0); n > 0 && p.peek(n+1).Kind != Dot {
			p.forgive()
			p.i += n + 1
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
			if strings.HasPrefix(m.Name.Name, "@") {
				p.errorAt(m.Name.P, m.Name.E, "the name of a module has no `@`")
			}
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
		p.inSpec = spec
		d := p.interfaceDecl(start, attrs, pub)
		d.Spec, p.inSpec = spec, false
		if spec && (len(attrs) > 0 || len(d.TypeParams) > 0) {
			p.errorAt(d.Name.P, d.Name.E, "a `spec interface` has no attributes nor type parameters")
		}
		if spec {
			p.onlyMethods(d)
		}
		return d
	case KwType:
		return p.typeDecl(start, attrs, pub)
	case KwFn:
		comptime = comptime || slices.ContainsFunc(attrs, p.isComptime)
		d := p.fnDecl(start, attrs, pub)
		if d.Spec = spec; spec {
			p.spec(d)
		}
		if d.Comptime = comptime; !comptime && d.Ret != nil && p.src[d.Ret.Pos():d.Ret.End()] == "type" {
			p.errorAt(int32(d.Ret.Pos()), int32(d.Ret.End()), "only a `comptime fn` gives back a type")
		}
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
		p.next()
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
		if p.k() == RBrace {
			p.unexpected("the name of what to import")
		}
		for p.k() != RBrace && p.k() != EOF && !p.startsDecl() {
			if p.k() != Name && !p.k().IsKeyword() {
				p.unexpected("name")
				p.next()
				continue
			}
			d.Syms = append(d.Syms, p.ident())
			p.got(Comma)
		}
		p.want(RBrace)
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
		s.Name = p.newName("constant name")
		if of := s.Name.Name; p.k() == Dot && of != "" && 'A' <= of[0] && of[0] <= 'Z' && !isForeign(of) { // const User.max = 1
			p.next()
			s.Static, s.Name = s.Name, p.name("constant name")
		}
		if s.Lang = p.lang(&s.Name); (s.Lang != "" || p.translated) && p.k() != Assign { // const C.X int
			if !p.nl() && p.startsType() {
				s.Type = p.typ()
			}
		} else if p.joined(); p.want(Assign) || p.startsExpr() {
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
		s := &GlobalSpec{Name: p.name("variable name")}
		if n := s.Name; n.Name == "array" || isBasic(n.Name) && n.Name != "byte" && n.Name != "chan" && n.Name != "thread" {
			p.errorAt(n.P, n.E, "`"+n.Name+"` is a type, and a variable cannot be called like it")
		}
		s.Lang = p.lang(&s.Name)
		for p.k() == Dot && p.attached() {
			of := s.Name
			p.next()
			s.Lang = cmp.Or(s.Lang, of.Name)
			if s.Name = p.name("variable name"); of.Name != "" && 'A' <= of.Name[0] && of.Name[0] <= 'Z' && !isForeign(of.Name) {
				p.errorAt(of.P, s.Name.E, "only a constant can belong to a type: write the name of the variable alone")
			}
		}
		if !p.nl() && p.startsType() {
			s.Type = p.restOfType()
		} else if p.k() != Assign || p.nl() {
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
		p.list(RParen, spec)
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
	if p.k() == KwAs {
		p.joined()
		if p.next(); p.k() == LBrace {
			p.unexpected("the type of its numbers after `as`")
		} else {
			d.Base = p.typ()
		}
	}
	d.LBrace = p.pos()
	if !p.want(LBrace) {
		d.Span = p.span(start)
		return d
	}
	var field func()
	field = func() {
		if p.k() == Dollar && p.peek(1).Kind == KwIf {
			d.Choice = true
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
		f := &EnumField{Attrs: attrs, Name: p.ident(), Comma: -1}
		if !p.lineEnds() && p.got(Assign) {
			old := p.inEnum
			p.inEnum = true
			f.Value = p.initExpr()
			p.inEnum = old
		}
		f.Attrs = append(f.Attrs, p.fieldAttrs()...)
		f.Span = p.span(from)
		d.Fields = append(d.Fields, f)
		if p.k() == Comma {
			f.Comma = p.pos()
			p.next()
		}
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
		if p.want(LBrace) {
			p.list(RBrace, field)
		}
		if p.k() != Dollar || p.peek(1).Kind != KwElse {
			return
		}
	}
}

// isForeign reports whether a name is that of another language, which goes before the names
// of it.
func isForeign(name string) bool {
	return name == "C" || name == "JS" || name == "WASM" || name == "WASI"
}

// lang returns the language that a name begins with, and what is between them: JS.Foo
// for JS.Foo.bar. The name becomes the last one.
func (p *parser) lang(name **Ident) string {
	lang := ""
	after := func() *Ident {
		for p.next(); p.k() == Dot; {
			p.skip()
		}
		return p.name("name")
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
				if t := p.tok(); p.text(t) == id.Name {
					p.errorAt(t.Pos, t.End, "`"+id.Name+"` is the type parameter itself, and not what it has to be")
				}
				constraints = append(constraints, p.typ())
			}
			p.joined()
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
			if p.k() == LParen || p.k() == LBrace || p.nl() {
				p.want(RBrack)
				return out, constraints
			}
			p.unexpected("a type parameter")
			for k := p.k(); k != Comma && k != RBrack && k != LParen && k != LBrace && k != EOF && !p.nl(); k = p.k() {
				p.next()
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
		p.want(LBrace)
		d.Fields, _ = p.fields(false, isType)
		for _, f := range d.Fields {
			if f.Name == nil && d.Lang == "C" {
				p.errorAt(f.P, f.E, "a struct of C has no embedded types")
			}
		}
	} else if d.Lang == "" {
		p.unexpected("`{`")
	}
	if !isType {
		d.Invariant, d.Late = p.invariant()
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
			p.next()
			p.unexpected("`if`")
			p.skipLine()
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
		if n := p.peek(1); p.k() == Amp && n.Kind == Name && !n.NL && isTypeName(p.text(n)) { // `&Foo` embeds Foo
			p.next()
		}
		t, n := p.tok(), p.peek(1)
		named := t.Kind == Name || t.Kind.IsKeyword() && (t.Kind != KwFn || n.Kind != LParen) && (t.Kind != KwStruct || n.Kind != LBrace)
		switch {
		case isInterface && named && p.namesMethod():
			m := &FnDecl{Attrs: attrs, Pub: true, Mut: mut, Name: p.ident()}
			p.signature(m, true)
			for id, ok := m.Ret.(*Ident); ok && p.k() == LParen && !p.nl(); id, ok = m.Ret.(*Ident) { // a() b()
				p.errorAt(id.P, id.E, "each method of an interface goes in its own line")
				m.Ret, m.Sig = nil, Span{from, id.P}
				m.Span = m.Sig
				methods = append(methods, m)
				from = id.P
				m = &FnDecl{Pub: true, Mut: mut, Name: id}
				p.signature(m, true)
			}
			m.Sig = p.span(from)
			if p.inSpec && (p.k() != LBrace || p.nl()) {
				p.errorAt(m.Name.P, m.Name.E, "each method of a `spec interface` says what it promises: `"+m.Name.Name+"(...) { requires ... }`")
			} else if p.inSpec {
				p.next()
				if m.Contracts = p.contracts(RBrace); m.Contracts == nil {
					p.unexpected("`requires` or `ensures`")
				}
				p.want(RBrace)
			}
			m.Span = p.span(from) // the attributes that follow are of the next one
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
			p.inField = true
			x := p.typ()
			p.inField = false
			p.inlineSum(x)
			attrs = append(slices.Clip(attrs), p.fieldAttrs()...)
			for _, f := range fields[first:] {
				f.Type, f.Attrs = x, attrs
			}
			last := fields[len(fields)-1]
			last.Span = p.span(last.P)
			late = true
			return
		case t.Kind == KwFn && n.Kind == LParen && !isInterface:
			p.errorAt(t.Pos, t.End, "expected the name of the field before its type")
			f.Name = &Ident{exprNode{p.missing(p.pos())}, ""}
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
				f.Type = p.restOfType()
				p.inField = false
				if t, ok := f.Type.(*TupleType); ok && len(t.Elems) != 1 && !isInterface {
					p.errorAt(t.P, t.E, "a field has one value: expected one type")
				}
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
			p.errorAt(f.Name.P, f.Name.E, "expected a type for field `"+f.Name.Name+"`")
		case t.Kind.IsKeyword() && (n.NL || nameless || t.Kind == KwType || !p.startsType()):
			f.Name = p.ident()
			f.Type = p.missingExpr()
			p.errorAt(f.Name.P, f.Name.E, "expected a type for field `"+f.Name.Name+"`")
			late = true
		case named:
			f.Type = p.typ()
			if s, ok := f.Type.(*Selector); ok && !loose && !isInterface && s.Sel.Name != "" && s.Sel.Name[0] >= 'a' && s.Sel.Name[0] <= 'z' {
				p.errorAt(int32(s.X.Pos()), int32(s.X.End()), "expected the name of a field, or a type to embed")
			}
			if x, ok := f.Type.(*Ident); ok && !isTypeName(x.Name) && !p.generated {
				// `count` alone: the type has not been typed yet. V takes it for an embedded
				// type, which does not exist.
				f.Name = x
				f.Type = &BadExpr{exprNode: exprNode{Span{x.E, x.E}}}
				alone := p.nl() || p.k() == Semi || p.k() == RBrace || p.k() == EOF
				if isBasic(x.Name) || hasWidth(x.Name) || x.Name == "array" {
					if (late || x.Name != "array") && !isInterface { // V takes the first ones, which nothing can ask for
						p.errorAt(x.P, x.E, "expected the name of the field before its type")
					}
				} else if alone {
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
		KwBreak, KwContinue, KwNil, KwNone, KwReturn, KwTrue, KwFalse, KwModule, KwType:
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

func (p *parser) interfaceDecl(start int32, attrs []*Attr, pub bool) *InterfaceDecl {
	p.next()
	d := &InterfaceDecl{Attrs: attrs, Pub: pub, Name: p.newName("interface name")}
	d.Lang = p.lang(&d.Name)
	p.longName(d.Name)
	d.TypeParams, d.Constraints = p.typeParams()
	d.LBrace = p.pos()
	if p.want(LBrace) {
		fields, methods := p.fields(true, true)
		d.Methods = methods
		for i, m := range methods {
			if len(m.TypeParams) > 0 && len(d.TypeParams) == 0 {
				p.errorAt(m.TypeParams[0].P-1, m.TypeParams[0].E, "a method with type parameters needs that the interface has them too")
			} else if len(m.TypeParams) > 0 && slices.ContainsFunc(d.TypeParams, func(t *Ident) bool { return t.Name == m.TypeParams[0].Name }) {
				p.errorAt(m.TypeParams[0].P-1, m.TypeParams[0].E, "the interface has `"+m.TypeParams[0].Name+"` already: its methods go without it")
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
	p.joined()
	d := &TypeDecl{Attrs: attrs, Pub: pub, Name: p.newName("type name")}
	if s := d.Name.Name; (s == "C" || s == "JS") && p.k() == Name && !p.nl() { // V does not ask for the dot
		d.Lang, d.Name = s, p.ident()
	} else {
		d.Lang = p.lang(&d.Name)
	}
	d.TypeParams, d.Constraints = p.typeParams()
	p.joined()
	if p.want(Assign) {
		p.got(Pipe)
		if d.Distinct = p.atWord("distinct") && p.peek(1).Kind == Name; d.Distinct {
			p.next()
		}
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
		if p.got(KwIn) {
			d.Low = p.bound()
			if p.want(DotDot) {
				d.High = p.bound()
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
	first := p.src[d.Variants[0].Pos():d.Variants[0].End()]
	switch {
	case d.Distinct && (len(d.Variants) > 1 || d.Named() || d.Low != nil || len(d.TypeParams) > 0 || !isInteger(first) && first != "f32" && first != "f64"):
		fail(d.Variants[0], "only the types of numbers can be `distinct`")
		return
	case d.Low != nil && (len(d.Variants) > 1 || first != "int" || len(d.TypeParams) > 0):
		fail(d.Variants[0], "only `int` can have a range: `type "+d.Name.Name+" = int in 0..100`")
		return
	}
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
		if d.Lang != "" {
			fail(v, "a type of "+d.Lang+" has no variants with names")
			return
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
				t := d.Receiver.Type
				for of, ok := t.(*PrefixType); ok; of, ok = t.(*PrefixType) {
					t = of.X
				}
				if ix, ok := t.(*Index); ok && strings.Contains(p.src[ix.P:ix.E], "\n") {
					p.errorAt(ix.E-1, ix.E, "the type of a receiver goes in one line")
				}
			}
		})
		if k := p.peek(1).Kind; p.want(RParen) && (k == Name || k == LBrack || k >= Not && k <= Dec) {
			p.joined()
		}
	}
	isOp := false
	if k := p.k(); d.Receiver != nil && k >= Not && k <= Dec {
		d.Name, isOp = p.ident(), true
		switch k {
		case Ne, Gt, Le, Ge:
			p.errorAt(d.Name.P, d.Name.E, "V makes `!=`, `>`, `<=` and `>=` from `==` and `<`, so they cannot be declared")
		case Plus, Minus, Star, Slash, Percent, Power, Eq, Lt:
		default:
			p.errorAt(d.Name.P, d.Name.E, "`"+d.Name.Name+"` cannot be declared for a type")
		}
	} else if d.Receiver != nil && k == LBrack && p.peek(1).Kind == RBrack {
		from := p.pos()
		p.i += 2
		p.got(Assign)
		s := p.span(from)
		d.Name = &Ident{exprNode{s}, s.Text(p.src)}
	} else {
		d.Name = p.name("function name")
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
	if _, ok := d.Ret.(*StructType); ok && d.Lang == "" && p.k() != LBrace {
		p.unexpected("the body of the function")
	}
	d.Contracts = p.contracts(LBrace)
	p.pledged(d)
	if p.k() == LBrace && (!p.nl() || d.Lang == "") {
		if isOp {
			p.joined()
		}
		if lang, _, _ := strings.Cut(d.Lang, "."); lang == "C" || lang == "JS" {
			p.errorAt(p.pos(), p.tok().End, "a function of "+lang+" is declared without its body")
		}
		for _, q := range d.Params {
			switch {
			case d.Lang != "":
			case q.Name == nil && q.typed() && !q.takesAny():
				p.errorAt(q.P, q.E, needsNames)
			case q.Name != nil && int(q.P) < q.Type.Pos() && p.src[q.Type.Pos():q.Type.End()] == "...":
				p.errorAt(int32(q.Type.Pos()), int32(q.Type.End()), "expected a type after `...`")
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

// typed reports whether a type is written for the parameter, which `...` has not.
func (q *Param) typed() bool {
	switch x := q.Type.(type) {
	case *BadExpr:
		return false
	case *PrefixType:
		return x.Op != Ellipsis || x.X != nil
	}
	return true
}

// takesAny reports whether the type is `...T` or `?T`: V takes a parameter without a name then.
func (q *Param) takesAny() bool {
	x, ok := q.Type.(*PrefixType)
	return ok && (x.Op == Ellipsis || x.Op == Question)
}

const needsNames = "a function with a body needs the names of its parameters"

const notMut = "a parameter for any number of values cannot be `mut`, `shared` or `atomic`"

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

func (p *parser) signature(d *FnDecl, method bool) {
	if p.k() == LBrack {
		d.TypeParams, d.Constraints = p.typeParams()
	}
	if p.k() != LParen && !p.closesParams() {
		p.unexpected("`(`")
		return
	}
	p.joined()
	d.Params = p.params(d.Lang == "", method, true)
	if p.k() == LBrack && !p.nl() && p.peek(1).NL && !p.typeAfterBrackets(0) {
		p.unexpected("`{`")
	}
	if !method && p.namesResults() {
		p.results(d)
	} else if d.Ret = p.result(); !method {
		p.inlineSum(d.Ret)
	}
}

// closesParams reports whether what comes next are parameters without their `(`.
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
	if t := p.tok(); t.Kind == KwType && !t.NL { // of a `comptime fn`
		p.next()
		return &BadExpr{exprNode: exprNode{Span{t.Pos, t.End}}}
	}
	if !p.nl() && p.startsType() && !p.atContract() {
		return p.outcome(true)
	}
	return nil
}

// params parses `(a, b int, c string)`. The parameters have names for sure if it is
// named: otherwise `(int, b string)` begins with a type. V only asks for the commas before
// the names of those of functions, not in types nor in the methods of interfaces.
// In a declaration `thread int` is a parameter called `thread`.
func (p *parser) params(named, isType, decl bool) (out []*Param) {
	p.want(LParen)
	p.within(func() {
		for {
			if isType {
				p.skipSemis()
			}
			for p.k() == Semi {
				p.skip()
			}
			if p.k() == RParen || p.k() == EOF || (p.k() == LBrace || p.k() == RBrace) && p.peek(1).Kind != RParen || p.startsDecl() || p.startsForeign() {
				break
			}
			before := p.i
			if p.k() == Comma {
				p.skip()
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
				if !isType {
					p.joined()
				}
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
	p.want(RParen)
	// In `a, b int` the names without a type share the next one, but not in a type.
	for i := len(out) - 2; i >= 0 && !isType; i-- {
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
			if q.Mut && p.toks[p.i-1].Kind == k {
				p.skip()
				continue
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
		x := p.restOfType()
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
	named := t.Kind == Name || t.Kind.IsKeyword() && t.Kind != KwFn && t.Kind != KwStruct && t.Kind != KwUnion && t.Kind != KwNone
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
			p.next()
		}
	}
	if named && !isType {
		q.Type = p.restOfType()
	} else {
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

// outcome parses what a function gives back, or a thread, which may be only whether it fails.
func (p *parser) outcome(fails bool) Expr {
	if k, n := p.k(), p.peek(1); fails && (k == Question || k == Not) && (n.NL || !p.startsTypeAt(1)) {
		t := p.next()
		return &PrefixType{exprNode{Span{t.Pos, t.End}}, k, nil}
	}
	return p.typ()
}

// restOfType parses a type, or the rest of one, that has to be in the line of what is before it.
func (p *parser) restOfType() Expr {
	if p.lineEnds() {
		return p.bad("a type")
	}
	x := p.typ()
	if t, ok := x.(*ComptimeType); ok && p.toks[p.i-1].Kind != RParen {
		p.errorAt(t.Name.P, t.Name.E, "expected what gives the type: `$comptime(f())`")
	}
	return x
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
		if t := p.next(); k == Star {
			p.errorAt(t.Pos, t.End, "a reference to a type is written with `&`")
		} else if k == KwVolatile && !p.inField {
			p.errorAt(t.Pos, t.End, "only a field can be `volatile`")
		}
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
		x := p.restOfType()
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
		p.joined()
		p.want(RBrack)
		a := &ArrayType{Len: n, Elem: p.restOfType()}
		p.packed(a, start)
		a.Span = p.span(start)
		return a
	case LParen:
		p.next()
		t := &TupleType{}
		if p.startsType() {
			t.Elems = append(t.Elems, p.typ())
		} else if p.k() == Comma {
			p.unexpected("a type")
		}
		for p.k() == Comma {
			p.joined()
			if p.next(); p.k() == RParen {
				p.unexpected("a type after the comma")
				break
			}
			t.Elems = append(t.Elems, p.typ())
		}
		p.want(RParen)
		t.Span = p.span(start)
		return t
	case KwFn:
		p.next()
		for p.k() == KwFn {
			p.skip()
		}
		if p.k() == Name && !p.nl() && p.peek(1).Kind == LParen {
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
		} else {
			p.unexpected("`(`")
		}
		t.Span = p.span(start)
		return t
	case KwStruct, KwUnion:
		if p.peek(1).Kind != LBrace {
			p.next()
			return p.bad("`{`")
		}
		d := p.structDecl(start, nil, false, true)
		return &StructType{exprNode{d.Span}, d, d.Union}
	case Dollar:
		p.next()
		t := &ComptimeType{Name: p.name("a compile-time type")}
		if n := p.closing(0); p.k() == LBrack && p.attached() && n > 0 && p.peek(n+1).Kind == LParen { // $pair[int, string]()
			p.next()
			for ok := true; ok; ok = p.got(Comma) {
				t.Types = append(t.Types, p.typ())
			}
			p.want(RBrack)
		} else if n > 0 && p.k() == LBrack && p.attached() {
			p.errorAt(t.Name.P, t.Name.E, "`$"+t.Name.Name+"` is a function: write `()` after the types")
		}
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
			p.want(RParen)
		}
		t.Span = p.span(start)
		return t
	case KwNone, KwNil:
		t := p.next()
		return &Lit{exprNode{Span{t.Pos, t.End}}, k, p.text(t)}
	case KwTypeOf:
		x := p.builtinExpr()
		return p.typePath(x)
	}
	if p.k() != Name {
		return p.bad("a type")
	}
	id := p.ident()
	switch id.Name {
	case "map":
		if p.k() == LBrack && p.attached() {
			p.next()
			m := &MapType{}
			m.Key = p.typ()
			p.joined()
			p.want(RBrack)
			m.Val = p.restOfType()
			m.Span = p.span(start)
			return m
		}
	case "chan", "thread":
		if !p.nl() && !p.attached() && p.startsType() && (p.k() != LParen || id.Name == "thread") {
			el := p.outcome(id.Name == "thread")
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
	default:
		n, err := strconv.Atoi(count.Text)
		if bits, _ := strconv.Atoi(elem.Name[1:]); err != nil || n > 2147483640/bits {
			p.errorAt(start, p.prevEnd(), "a packed array has at most 2147483640 bits")
		}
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
				at := p.prevEnd()
				p.errorAt(at-1, at, "expected a type name")
				id := &Ident{exprNode{p.missing(p.prevEnd())}, ""}
				x = &Selector{exprNode{p.span(start)}, x, id}
				if p.k() == LBrack && p.attached() { // mod.[int], where the name comes later
					continue
				}
				return x
			}
			sel := p.ident()
			x = &Selector{exprNode{p.span(start)}, x, sel}
		case p.k() == LBrack && p.attached() && p.peek(1).Kind != KwIf: // [2]T[if a { b } else { c }] is a value
			p.next()
			ix := &Index{X: x}
			if p.k() == RBrack {
				p.unexpected("a type")
			}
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
			p.want(RBrack)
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
	decls := p.inDecls // only for this block, not for those inside it
	p.inDecls = false
	if p.k() != LBrace {
		b.P = p.prevEnd()
		if int(p.gapAt) == p.i+1 { // something else is missing before it
			b.P = max(b.P, p.gap)
		}
		b.E = b.P
	}
	if !p.want(LBrace) {
		return b
	}
	p.within(func() {
		beside := false // the statement that comes is in the line of the one before
		for {
			p.skipSemis()
			if p.k() == RBrace {
				b.RBrace = p.pos()
				p.next()
				return
			}
			if p.k() == EOF || !decls && p.startsDecl() {
				p.stray = p.stray || decls // perhaps the lexer took its end for that of a function
				p.errorAt(b.P, b.P+1, "this `{` is never closed")
				return
			}
			b.Stmts = append(b.Stmts, p.oneOf(stmt, &beside))
		}
	})
	b.Span = p.span(b.P)
	return b
}

// oneOf parses a statement of a block. beside tells that it is in the line of the one before, and
// then whether the next one is in that of this one, which V does not mind unless one of them is
// only a value. Nor does it mind a block there, which nobody writes on purpose.
func (p *parser) oneOf(stmt func() Stmt, beside *bool) Stmt {
	before, errs := p.i, len(p.errs)
	s := stmt()
	if p.i == before {
		p.skip()
	}
	k := p.k()
	ends := p.nl() || k == Semi || k == EOF
	if len(p.errs) == errs && isValue(s) {
		if !ends && k != RBrace {
			p.unexpected("the end of the line")
		} else if t := p.toks[before]; *beside && ends && t.Kind != KwReturn { // `{ a := 1 a }` gives a
			p.errorAt(t.Pos, t.End, "unexpected `"+p.describe(t)+"`, expected the end of the line")
		}
	} else if len(p.errs) == errs && !ends && (k == LBrace || p.toks[before].NL && p.follows(s)) { // `f() {`, which has half of what it is
		p.unexpected("the end of the line")
	}
	*beside = !ends
	return s
}

// follows reports whether a call comes next in the line of s, which gives a name to another: `a := b c(d)`, that V takes for two
// statements.
func (p *parser) follows(s Stmt) bool {
	var x Expr
	switch s := s.(type) {
	case *DefineStmt:
		x = s.Rhs[len(s.Rhs)-1]
	case *AssignStmt:
		x = s.Rhs[len(s.Rhs)-1]
	}
	switch x.(type) {
	case *Ident, *Selector:
		if p.k() != Name {
			return false
		}
		i := 1
		for p.peek(i).Kind == Dot && p.peek(i+1).Kind == Name && !p.peek(i).NL {
			i += 2
		}
		return p.peek(i).Kind == LParen && !p.peek(i).NL
	}
	return false
}

// isValue reports whether s is only a value, which does nothing by itself, or gives some back.
func isValue(s Stmt) bool {
	x, ok := s.(*ExprStmt)
	if !ok {
		_, returns := s.(*Return)
		return returns
	}
	switch x := x.X.(type) {
	case *Binary:
		return x.Op != Shl && x.Op != Arrow
	case *Unary:
		return x.Op != Arrow
	case *Ident, *MutExpr, *Lit, *Selector, *Index, *Paren, *EnumVal, *ArrayLit, *AsExpr:
		return true
	}
	return false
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
		if k := p.k(); k != RBrace && k != Semi && (!p.nl() || k != EOF && p.indent(p.pos()) > int(start)-strings.LastIndexByte(p.src[:start], '\n')-1) {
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
		} else if k == KwGoto {
			p.unexpected("the name of a label")
		}
		b.Span = p.span(start)
		switch p.k() {
		case Semi, RBrace, RParen, EOF:
		default:
			if !p.nl() {
				p.unexpected("the end of the line")
			}
		}
		return b
	case KwDefer:
		if p.defers > 0 {
			p.errorAt(start, p.tok().End, "a `defer` cannot be inside of another one")
		}
		p.next()
		d := &Defer{}
		if p.k() == LParen { // defer(fn) { }
			p.next()
			if t := p.tok(); p.got(KwFn) {
				d.Fn = true
			} else if p.k() != RParen {
				p.errorAt(t.Pos, t.End, "a `defer` runs at the end of its block, or of the function with `defer(fn)`")
			}
			for p.k() != RParen && p.k() != EOF && p.k() != LBrace {
				p.next()
			}
			p.want(RParen)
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
			case Semi, RBrace, EOF, KwReturn, KwBreak, KwContinue:
			default:
				if !p.nl() {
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
	switch s.(type) {
	case *DefineStmt, *AssignStmt:
		p.attrsOfAssign()
	}
	return s
}

// isComptime reports whether a has `comptime`, which is the same as the word before `fn`.
func (p *parser) isComptime(a *Attr) bool {
	for name := range strings.SplitSeq(strings.Trim(p.src[a.P:a.E], "@[]"), ";") {
		if strings.TrimSpace(name) == "comptime" {
			return true
		}
	}
	return false
}

// attrsOfAssign parses what can be after an assignment: a = b @[freed]
func (p *parser) attrsOfAssign() {
	for _, a := range p.attrsInline() {
		if text := strings.Trim(p.src[a.P:a.E], "@[] "); strings.Contains(text, ";") {
			p.errorAt(a.P, a.E, "an assignment has one attribute at most")
		} else if name, _, valued := strings.Cut(text, ":"); valued && strings.TrimSpace(name) == "freed" {
			p.errorAt(a.P, a.E, "`freed` takes no value")
		}
	}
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
		p.joined()
		p.next()
	}
}

// simpleStmt parses an expression, assignment or definition.
func (p *parser) simpleStmt(appends bool) Stmt {
	start, first, let := p.pos(), p.k(), len(p.loose)
	if first == Ellipsis && appends {
		p.errorAt(start, p.tok().End, "`...` goes before what a function is given")
	}
	var lhs []Expr
	for {
		lhs = append(lhs, p.lhsExpr(appends && len(lhs) == 0))
		if p.k() != Comma {
			break
		}
		p.joined()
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
		if p.peek(2).Kind == Name {
			p.skip()
		} else {
			p.forgive()
			p.next()
		}
	}
	switch k := p.k(); k {
	case KwMut, KwShared, KwStatic, KwVolatile, KwAtomic:
		if n := p.peek(1).Kind; k != KwMut && !(n == Name || n == KwMut || n.IsKeyword() && n != KwIn && n != KwIs) {
			break
		}
		mod := p.next()
		if t := p.tok(); k == KwShared && t.NL && t.Kind == Name {
			p.errorAt(t.Pos, t.End, "a line cannot begin with this `"+p.describe(t)+"`")
		}
		if t := p.tok(); appends && t.Kind == Name && k != KwStatic && k != KwVolatile && p.text(t) == "_" {
			p.errorAt(mod.Pos, mod.End, "`_` keeps nothing, so it cannot be `"+k.String()+"`")
		}
		if k == KwMut && p.k() == KwMut && !p.nl() {
			p.skip()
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
		if p.gotMut() {
			b.Mut = true
		} else {
			b.Kind = p.next().Kind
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
		if p.k() != Comma {
			return out
		}
		p.joined()
		p.next()
	}
}

// checkForIn looks at what a loop goes through and at the names that it gives.
func (p *parser) checkForIn(f *ForIn) {
	if f.Comptime {
		if len(f.Vars) > 1 {
			p.errorAt(f.Vars[1].P, f.Vars[1].E, "a `$for` has only one variable")
		}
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
	if len(f.Vars) > 2 {
		p.errorAt(f.Vars[2].P, f.Vars[2].E, "a `for` has two variables at most")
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
	if comptime || p.bindingsBefore(KwIn) {
		f := &ForIn{Label: label, Comptime: comptime}
		f.Vars = p.bindingList()
		for _, v := range f.Vars {
			switch v.Name.Name {
			case "mut":
				p.errorAt(v.P, v.E, "the name of a variable is missing after `mut`")
			case "atomic":
				p.errorAt(v.P, v.E, "`atomic` is a word of V: give the variable another name")
			}
			if v.Kind == KwShared {
				p.errorAt(v.P, v.P+int32(len("shared")), "the variable of a loop cannot be `shared`")
			}
		}
		if len(f.Vars) == 1 { // V goes on after two
			p.wantHere(KwIn)
		} else {
			p.want(KwIn)
		}
		p.withHeader(strictHeader, func() {
			f.X = p.expr(precLowest)
		})
		p.checkForIn(f)
		if comptime && p.k() == LBrace {
			p.joined()
		}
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
			if d, ok := first.(*DefineStmt); ok && len(d.Vars) == 1 && d.Vars[0].Mut { // V takes it with more of them
				p.errorAt(d.Vars[0].P, d.Vars[0].P+int32(len("mut")), "the variable of this loop can change already: leave the `mut` out")
			}
			if d, ok := first.(*DefineStmt); ok && d.Vars[0].Kind == KwShared { // V leaves the word out
				p.errorAt(d.Vars[0].P, d.Vars[0].P+int32(len("shared")), "the variable of a loop cannot be `shared`")
			} else if ok && (d.Vars[0].Kind == KwAtomic || d.Vars[0].Kind == KwVolatile) {
				p.errorAt(d.Vars[0].P, d.Vars[0].P+int32(len(d.Vars[0].Kind.String())), "the variable of a loop cannot be `"+d.Vars[0].Kind.String()+"`")
			}
			if _, isList := first.(*Return); isList {
				f.Init = first
				p.unexpected("`in`")
				return
			}
			if p.joined(); p.k() == Semi || !isExpr && p.startsExpr() {
				f.Init, f.Parts = first, true
				p.want(Semi)
				if p.k() != Semi && p.k() != LBrace {
					f.Cond = p.expr(precLowest)
				}
				p.joined()
				p.want(Semi)
				if p.k() != LBrace {
					f.Post = p.simpleStmt(false)
					if d, ok := f.Post.(*DefineStmt); ok {
						p.errorAt(d.P, d.E, "what a loop does after each time cannot declare a variable")
					}
				}
				return
			}
			if isExpr {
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
	f.Body = p.block()
	f.Span = p.span(start)
	return f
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
	case name == "flag" && halfFlag(rest):
		p.errorAt(t.Pos, t.End, "the last flag is not finished")
	case name == "include" || name == "insert" || name == "preinclude" || name == "postinclude":
		if msg := included(name, rest); msg != "" {
			p.errorAt(t.Pos, t.End, msg)
		}
	case name == "flag" && strings.Contains(rest, "`"):
		p.errorAt(t.Pos, t.End, "V runs no command for the flags of `#flag`: write them, or use `#pkgconfig`")
	case name == "line":
		if !t.NL {
			p.errorAt(t.Pos, t.End, "`#line` goes in a line of its own")
		} else if msg := lineDirective(rest); msg != "" {
			p.errorAt(t.Pos, t.End, "in `#line`, "+msg)
		}
	}
}

// halfFlag reports whether the flags s end with one that lacks what it is for, as in `-lm -`.
func halfFlag(s string) bool {
	switch s[strings.LastIndexAny(s, " \t")+1:] {
	case "-", "--", "-l", "-L", "-I", "-D", "-framework", "-isystem", "-include":
		return true
	}
	return false
}

// included tells what is wrong in `<stdlib.h>`, which `#include` takes.
func included(name, s string) string {
	if i := strings.IndexAny(s, " \t"); i > 0 && s[0] != '<' && s[0] != '"' { // #include linux <a.h>
		s = strings.TrimSpace(s[i:])
	}
	if s == "" {
		return "expected the file after `#" + name + "`, as in `#" + name + " <stdlib.h>`"
	}
	end := 0
	switch {
	case s[0] == '<':
		end = strings.IndexByte(s, '>')
	case s[0] == '"':
		end = strings.IndexByte(s[1:], '"') + 1
	case s[0] == '@' || s[0] == '$' || s[0] >= 'A' && s[0] <= 'Z': // V or C puts the name there
		return ""
	default:
		return "the file of `#" + name + "` goes between `<` and `>`, or between quotes"
	}
	file := ""
	if end > 0 {
		file = s[1:end]
	}
	switch rest := strings.TrimSpace(s[max(end, 0)+1:]); {
	case end <= 0:
		return "the name of this file is never closed"
	case file == "" || strings.HasPrefix(file, "<"):
		return "expected the name of a file"
	case rest != "" && rest[0] != '#' && !strings.HasPrefix(rest, "//") && !strings.HasPrefix(rest, "/*"):
		return "there is something after the name of the file"
	}
	return ""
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
