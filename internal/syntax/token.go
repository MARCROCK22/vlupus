// Package syntax implements an error-tolerant lexer and parser for V.
//
// It never fails: any input yields a File whose tree covers the source, plus a
// list of errors. The tree is immutable once Parse returns, so it can be shared
// between goroutines without locking.
package syntax

// Kind is the lexical class of a token.
type Kind uint8

const (
	EOF Kind = iota
	Unknown
	Name     // identifiers, including @FILE and escaped keywords such as @type
	Number   // 1, 0xff, 1.5e3
	String   // the whole literal, interpolations included
	Rune     // `a`
	Lifetime // 'a or ^a in a type
	Hash     // #include <x.h>, up to the end of the line

	// Punctuation.
	LParen
	RParen
	LBrack
	HashLBrack // #[
	AttrOpen   // @[
	RBrack
	LBrace
	RBrace
	Comma
	Semi
	Colon
	Dot
	DotDot
	Ellipsis
	Question
	Dollar

	// Operators.
	Not
	Tilde
	Plus
	Minus
	Star
	Slash
	Percent
	Power
	Amp
	Pipe
	Caret
	Shl
	Shr
	UShr
	AndAnd
	OrOr
	Eq
	Ne
	Lt
	Le
	Gt
	Ge
	NotIn
	NotIs
	Arrow
	Inc
	Dec

	// Assignment operators.
	Assign
	Define
	PlusAssign
	MinusAssign
	StarAssign
	SlashAssign
	PercentAssign
	PowerAssign
	AmpAssign
	PipeAssign
	CaretAssign
	ShlAssign
	ShrAssign
	UShrAssign
	AndAssign
	OrAssign

	keywordStart
	KwAs
	KwAsm
	KwAssert
	KwAtomic
	KwBreak
	KwConst
	KwContinue
	KwDefer
	KwDump
	KwElse
	KwEnum
	KwFalse
	KwFn
	KwFor
	KwGlobal
	KwGo
	KwGoto
	KwIf
	KwImport
	KwIn
	KwInterface
	KwIs
	KwIsRefType
	KwLikely
	KwLock
	KwMatch
	KwModule
	KwMut
	KwNil
	KwNone
	KwOffsetOf
	KwOr
	KwPub
	KwReturn
	KwRLock
	KwSelect
	KwShared
	KwSizeOf
	KwSpawn
	KwStatic
	KwStruct
	KwTrue
	KwType
	KwTypeOf
	KwUnion
	KwUnlikely
	KwUnsafe
	KwVolatile
	keywordEnd
)

var kindText = [...]string{
	EOF: "end of file", Unknown: "unknown character", Name: "name", Number: "number", String: "string",
	Rune: "rune", Lifetime: "lifetime", Hash: "#", LParen: "(", RParen: ")", LBrack: "[", HashLBrack: "#[",
	AttrOpen: "@[", RBrack: "]", LBrace: "{", RBrace: "}", Comma: ",", Semi: ";", Colon: ":", Dot: ".",
	DotDot: "..", Ellipsis: "...", Question: "?", Dollar: "$", Not: "!", Tilde: "~", Plus: "+", Minus: "-",
	Star: "*", Slash: "/", Percent: "%", Power: "**", Amp: "&", Pipe: "|", Caret: "^", Shl: "<<", Shr: ">>",
	UShr: ">>>", AndAnd: "&&", OrOr: "||", Eq: "==", Ne: "!=", Lt: "<", Le: "<=", Gt: ">", Ge: ">=",
	NotIn: "!in", NotIs: "!is", Arrow: "<-", Inc: "++", Dec: "--", Assign: "=", Define: ":=",
	PlusAssign: "+=", MinusAssign: "-=", StarAssign: "*=", SlashAssign: "/=", PercentAssign: "%=",
	PowerAssign: "**=", AmpAssign: "&=", PipeAssign: "|=", CaretAssign: "^=", ShlAssign: "<<=",
	ShrAssign: ">>=", UShrAssign: ">>>=", AndAssign: "&&=", OrAssign: "||=",
	KwAs: "as", KwAsm: "asm", KwAssert: "assert", KwAtomic: "atomic", KwBreak: "break", KwConst: "const",
	KwContinue: "continue", KwDefer: "defer", KwDump: "dump", KwElse: "else", KwEnum: "enum",
	KwFalse: "false", KwFn: "fn", KwFor: "for", KwGlobal: "__global", KwGo: "go", KwGoto: "goto", KwIf: "if",
	KwImport: "import", KwIn: "in", KwInterface: "interface", KwIs: "is", KwIsRefType: "isreftype",
	KwLikely: "_likely_", KwLock: "lock", KwMatch: "match", KwModule: "module", KwMut: "mut", KwNil: "nil",
	KwNone: "none", KwOffsetOf: "__offsetof", KwOr: "or", KwPub: "pub", KwReturn: "return",
	KwRLock: "rlock", KwSelect: "select", KwShared: "shared", KwSizeOf: "sizeof", KwSpawn: "spawn",
	KwStatic: "static", KwStruct: "struct", KwTrue: "true", KwType: "type", KwTypeOf: "typeof",
	KwUnion: "union", KwUnlikely: "_unlikely_", KwUnsafe: "unsafe", KwVolatile: "volatile", keywordEnd: "",
}

// String returns the spelling of k, or a description for variable tokens.
func (k Kind) String() string { return kindText[k] }

// IsKeyword reports whether k is a reserved word.
func (k Kind) IsKeyword() bool { return k > keywordStart && k < keywordEnd }

// IsAssign reports whether k is an assignment operator, := included.
func (k Kind) IsAssign() bool { return k >= Assign && k <= OrAssign }

var keywords = func() map[string]Kind {
	m := make(map[string]Kind, keywordEnd-keywordStart)
	for k := keywordStart + 1; k < keywordEnd; k++ {
		m[kindText[k]] = k
	}
	return m
}()

// Reserved reports whether a word is one of the language, which a name can only be with an
// @ before it.
func Reserved(word string) bool { return keywords[word] != 0 }

// lengths has those of the keywords that begin with each byte, as bits. Most names are
// told from them without looking in the map.
var lengths = func() (t [256]uint32) {
	for word := range keywords {
		t[word[0]] |= 1 << len(word)
	}
	return t
}()

// keyword returns the reserved word that a word is, 0 if it is none.
func keyword(word string) Kind {
	if lengths[word[0]]>>len(word)&1 == 0 {
		return 0
	}
	return keywords[word]
}

// Keywords returns the spelling of every reserved word.
func Keywords() []string {
	out := make([]string, 0, len(keywords))
	for k := keywordStart + 1; k < keywordEnd; k++ {
		out = append(out, kindText[k])
	}
	return out
}

// Binary operator precedence, from the V language reference, Appendix II.
const (
	precLowest = iota
	precOr
	precAnd
	precCompare
	precSum
	precProduct
	precPower
)

func (k Kind) precedence() int {
	switch k {
	case OrOr:
		return precOr
	case AndAnd:
		return precAnd
	case Eq, Ne, Lt, Le, Gt, Ge, KwIn, NotIn, KwIs, NotIs:
		return precCompare
	case Plus, Minus, Pipe, Caret:
		return precSum
	case Star, Slash, Percent, Amp, Shl, Shr, UShr:
		return precProduct
	case Power:
		return precPower
	}
	return precLowest
}

// Token is a lexical element. Offsets are bytes into the source.
type Token struct {
	Pos, End int32
	Kind     Kind
	NL       bool // a line break separates this token from the previous one
}

// Comment is a line or block comment.
type Comment struct{ Pos, End int32 }

// Error is a syntax error.
type Error struct {
	Pos, End int32
	Msg      string // empty where V goes on, although something is missing or left over
}
