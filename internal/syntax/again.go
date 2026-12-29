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
	if rest := f.Src[d.E:]; d.P > 0 && f.Src[d.P-1] != '\n' || rest != "" && rest[0] != '\n' && !strings.HasPrefix(rest, "\r\n") {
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
	f.Fill()
	for _, e := range f.rest().errors {
		if d.P <= e.Pos && e.Pos <= d.Body.P || e.Pos == d.Body.RBrace {
			return nil // in the head, or perhaps of what follows
		}
	}
	for _, c := range f.Comments() {
		if d.P <= c.Pos && c.Pos < d.E && special(f.Src[c.Pos:c.End]) {
			return nil
		}
	}
	return d
}

// special reports whether a comment says something about all of the file.
func special(comment string) bool { return strings.Contains(comment, "vtest build:") }

// words change how the parser reads something in any other place of the file.
var words = []string{"sql", "dynamic"}

// mentions reports whether the file has one of the words.
func (p *parser) mentions(word string) bool {
	return strings.Contains(p.src, word) || strings.Contains(p.all, word)
}

// Again parses d, which Enclosing returned, after an edit inside of its body. text is
// what the function is now, and the places in the result begin with it. The result has
// only the function, and the module and the imports of f. It is nil if the edit changes
// how the rest of the file is read: then all of it has to be parsed.
func (f *File) Again(d *FnDecl, text string) *File {
	to := len(text)
	for _, word := range words {
		if strings.Contains(text, word) != strings.Contains(d.Text(f.Src), word) {
			return nil // the file may have it now, or not any more
		}
	}
	rest, more := f.after(int(d.E))
	l := newLexer(text+rest, 0, to/4)
	defer l.free()
	l.run(0, func() bool { return false })
	p := &parser{src: l.src, all: f.Src, toks: l.toks, lexed: l.errs, generated: f.Generated, translated: f.Translated, partial: more}
	n, ok := p.topLevel().(*FnDecl)
	if !ok || l.open >= 0 && int(l.open) < to || p.beyond || p.partial && p.k() == EOF {
		return nil
	}
	if n.Span != (Span{0, int32(to)}) || n.Body == nil || n.Body.RBrace != n.E-1 || n.Body.P != d.Body.P-d.P || n.Sig.E != d.Sig.E-d.P {
		return nil
	}
	errs := p.errors()
	errs = errs[:len(errs)-count(errs, func(e Error) bool { return e.Pos >= n.E })]
	for _, e := range errs {
		if e.Pos <= n.Body.P || e.Pos >= n.Body.RBrace {
			return nil
		}
	}
	if was := f.inside != nil || plain(d.Text(f.Src), n.Body.P); plain(text, n.Body.P) != was {
		return nil // Heads would read the other functions in the other way
	}
	comments := l.comments[:len(l.comments)-count(l.comments, func(c Comment) bool { return c.Pos >= n.E })]
	for _, c := range comments {
		if special(text[c.Pos:c.End]) {
			return nil
		}
	}
	return &File{Src: text, Module: f.Module, Imports: f.Imports, Decls: []Stmt{n}, Open: -1, Generated: f.Generated,
		Translated: f.Translated, comments: comments, errors: errs}
}

// plain reports whether Heads finds the end of a function without a doubt, so that it does not
// have to parse all of the file at once. The text ends with its body, which opens at a place that
// is the same before an edit and after it.
func plain(text string, open int32) bool {
	if end, ok := bodyEnd(text, int(open)+1); ok {
		return end == len(text)-1
	}
	l := newLexer(text, 0, len(text)/4)
	l.skips = skipsFunctions
	l.run(0, func() bool { return false })
	_, sure := l.file()
	return sure
}

// after returns the text of the first tokens after off, more than what the parser looks
// at when it is done with a function, and whether there are others after them.
func (f *File) after(off int) (text string, more bool) {
	l := newLexer(f.Src, off, 8)
	defer l.free()
	n, end := 0, off
	l.run(off, func() bool {
		n = len(l.toks)
		if n > 0 {
			end = int(l.toks[n-1].End)
		}
		return n == 5
	})
	if n < 5 {
		return f.Src[off:], false
	}
	return f.Src[off:end], true
}

func count[T any](list []T, is func(T) bool) (n int) {
	for _, x := range list {
		if is(x) {
			n++
		}
	}
	return n
}
