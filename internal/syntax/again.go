package syntax

import (
	"slices"
	"strings"
)

// Enclosing returns the function of the file whose body holds everything between from
// and to, if it can be parsed by itself: nothing outside of it depends on how its body
// is written. It returns nil if there is none.
func (f *File) Enclosing(from, to int) *FnDecl {
	i, _ := slices.BinarySearchFunc(f.Decls, from, func(d Stmt, off int) int { return d.End() - off })
	if i == len(f.Decls) {
		return nil
	}
	d, ok := f.Decls[i].(*FnDecl)
	if !ok || d.Body == nil || d.Body.RBrace != d.E-1 || from <= int(d.Body.P) || to > int(d.Body.RBrace) {
		return nil
	}
	// It has to begin a line with a word that the parser never looks beyond, and end one.
	if d.P > 0 && f.Src[d.P-1] != '\n' || int(d.E) < len(f.Src) && f.Src[d.E] != '\n' && f.Src[d.E] != '\r' {
		return nil
	}
	if s := d.Text(f.Src); !strings.HasPrefix(s, "fn") && !strings.HasPrefix(s, "pub") && !strings.HasPrefix(s, "@[") {
		return nil
	}
	// A string without an end may find it in what is written below.
	if f.Open >= 0 && f.Open < d.P || f.Module != nil && f.Module.P > d.P {
		return nil
	}
	if n := len(f.Imports); n > 0 && f.Imports[n-1].P > d.P {
		return nil
	}
	for _, e := range f.Errors {
		if d.P <= e.Pos && e.Pos <= d.Body.P || e.Pos == d.Body.RBrace {
			return nil // in the head, or perhaps of what follows
		}
	}
	for _, c := range f.Comments {
		if d.P <= c.Pos && c.Pos < d.E && special(f.Src[c.Pos:c.End]) {
			return nil
		}
	}
	return d
}

// special reports whether a comment says something about all of the file.
func special(comment string) bool { return strings.Contains(comment, "vtest build:") }

// Again parses d, which Enclosing returned, after an edit inside of its body. In src,
// the new text of the file, it goes from from to to. The result has only the function,
// and the module and the imports of f. It is nil if the edit changes how the rest of
// the file is read: then all of it has to be parsed.
func (f *File) Again(d *FnDecl, src string, from, to int) *File {
	l := &lexer{src: src, off: from, toks: make([]Token, 0, (to-from)/4+16), open: -1}
	after := 0
	l.run(from, func() bool {
		if l.off < to {
			return false
		}
		after++
		return after > 4 // more than what the parser looks at when it is done
	})
	p := &parser{src: src, toks: l.toks, lexed: l.errs, generated: f.Generated, partial: after > 4}
	n, ok := p.topLevel().(*FnDecl)
	if !ok || l.open >= 0 && int(l.open) < to || p.beyond || p.partial && p.k() == EOF {
		return nil
	}
	if n.Span != (Span{int32(from), int32(to)}) || n.Body == nil || n.Body.RBrace != n.E-1 || n.Body.P-n.P != d.Body.P-d.P || n.Sig.E-n.P != d.Sig.E-d.P {
		return nil
	}
	errs := p.errors()
	errs = errs[:len(errs)-count(errs, func(e Error) bool { return e.Pos >= n.E })]
	for _, e := range errs {
		if e.Pos <= n.Body.P || e.Pos >= n.Body.RBrace {
			return nil
		}
	}
	comments := l.comments[:len(l.comments)-count(l.comments, func(c Comment) bool { return c.Pos >= n.E })]
	for _, c := range comments {
		if special(src[c.Pos:c.End]) {
			return nil
		}
	}
	return &File{Src: src, Module: f.Module, Imports: f.Imports, Decls: []Stmt{n}, Comments: comments, Errors: errs, Open: -1, Generated: f.Generated}
}

func count[T any](list []T, is func(T) bool) (n int) {
	for _, x := range list {
		if is(x) {
			n++
		}
	}
	return n
}
