package main

import (
	"bytes"
	"context"
	"encoding/json"
	"reflect"
	"slices"
	"sort"
	"strings"
	"sync"
	"unicode/utf16"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// expected has what the server should say of a snapshot: the functions of internal/ide are
// asked here, and what they say is put in the words of the protocol again, without the
// ways that the server has to be fast.
type expected struct {
	snap  *cache.Snapshot
	roots []string
	open  map[string]int32 // the versions of the files that the editor has open, by path
	pages sync.Map         // *cache.File to *page
	uses  sync.Map         // *sema.Object to a function that returns where it is named
}

// page finds places of a text.
type page struct {
	src    string
	starts []int // of the lines
}

func newPage(src string) *page {
	p := &page{src: src, starts: []int{0}}
	for i := range len(src) {
		if src[i] == '\n' {
			p.starts = append(p.starts, i+1)
		}
	}
	return p
}

func (p *page) position(off int) lsp.Position {
	line := sort.SearchInts(p.starts, off+1) - 1
	col := 0
	for _, r := range p.src[p.starts[line]:off] {
		col += utf16.RuneLen(r)
	}
	return lsp.Position{Line: uint32(line), Character: uint32(col)}
}

func (p *page) span(sp syntax.Span) lsp.Range {
	return lsp.Range{Start: p.position(sp.Pos()), End: p.position(sp.End())}
}

func (a *expected) page(f *cache.File) *page {
	if p, ok := a.pages.Load(f); ok {
		return p.(*page)
	}
	p, _ := a.pages.LoadOrStore(f, newPage(f.Text()))
	return p.(*page)
}

func (a *expected) problems(path string) []lsp.Diagnostic {
	out := []lsp.Diagnostic{}
	for _, d := range ide.Diagnostics(a.snap, path) {
		out = append(out, a.problem(path, d))
	}
	return out
}

func (a *expected) problem(path string, d sema.Diag) lsp.Diagnostic {
	out := lsp.Diagnostic{Range: a.page(a.snap.File(path)).span(d.Span), Severity: int(d.Severity), Code: d.Code, Source: "vlupus", Message: d.Msg}
	if strings.HasPrefix(d.Code, "unused") {
		out.Tags = []int{1}
	} else if d.Code == "deprecated" {
		out.Tags = []int{2}
	}
	return out
}

func (a *expected) hover(path string, off int) any {
	h := ide.Hover(a.snap, path, off)
	if h == nil {
		return nil
	}
	text := "```v\n" + h.Code + "\n```"
	if h.Doc != "" {
		text += "\n\n" + h.Doc
	}
	return lsp.Hover{Contents: lsp.MarkupContent{Kind: "markdown", Value: text}, Range: a.page(a.snap.File(path)).span(h.Span)}
}

func (a *expected) locations(list []ide.Location) any {
	out := []lsp.Location{}
	for _, l := range list {
		out = append(out, lsp.Location{URI: uriOf(l.File.Path), Range: a.page(l.File).span(l.Span)})
	}
	return out
}

func (a *expected) highlights(path string, off int) any {
	out := []lsp.DocumentHighlight{}
	for _, r := range ide.Highlight(a.snap, path, off) {
		h := lsp.DocumentHighlight{Range: a.page(r.File).span(r.Span), Kind: 2}
		if r.Def {
			h.Kind = 3
		}
		out = append(out, h)
	}
	return out
}

// renameable returns either the answer or the error of textDocument/prepareRename. The
// server can also take for good a name that something else holds, if it takes long to know.
func (a *expected) renameable(q *asked, path string, off int) any {
	span, name, err := ide.Renameable(context.Background(), a.snap, a.roots, path, off)
	if err != nil && q.err == nil {
		over, cancel := context.WithCancel(context.Background())
		cancel()
		span, name, err = ide.Renameable(over, a.snap, a.roots, path, off)
	}
	if err != nil {
		return err
	}
	return lsp.PrepareRenameResult{Range: a.page(a.snap.File(path)).span(span), Placeholder: name}
}

func (a *expected) signature(path string, off int) any {
	s := ide.SignatureHelp(a.snap, path, off)
	if s == nil {
		return nil
	}
	info := lsp.SignatureInformation{Label: s.Label, Parameters: []lsp.ParameterInformation{}}
	if s.Doc != "" {
		info.Documentation = &lsp.MarkupContent{Kind: "markdown", Value: s.Doc}
	}
	label := newPage(s.Label)
	for _, q := range s.Params {
		info.Parameters = append(info.Parameters, lsp.ParameterInformation{Label: [2]int{int(label.position(q[0]).Character), int(label.position(q[1]).Character)}})
	}
	return lsp.SignatureHelp{Signatures: []lsp.SignatureInformation{info}, ActiveParameter: s.Active}
}

// completion returns the list with a number that the server chooses.
func (a *expected) completion(path string, off int, number uint64) any {
	list := ide.Complete(a.snap, path, off)
	if list == nil {
		return nil
	}
	page := a.page(a.snap.File(path))
	typed := page.span(list.Replace)
	out := lsp.CompletionList{IsIncomplete: list.Partial, Items: []lsp.CompletionItem{}}
	for i, it := range list.Items {
		item := lsp.CompletionItem{
			Label: it.Label, Kind: int(it.Kind), Detail: it.Detail, SortText: string([]byte{byte('0' + i/1000%10), byte('0' + i/100%10), byte('0' + i/10%10), byte('0' + i%10)}),
			TextEdit: &lsp.TextEdit{Range: typed, NewText: it.Label}, Data: &lsp.ItemData{List: number, Item: i},
		}
		switch {
		case list.Bare && it.Snippet != "":
		case it.Snippet != "":
			item.InsertTextFormat, item.TextEdit.NewText = 2, it.Snippet
		case it.Insert != "":
			item.TextEdit.NewText = it.Insert
		}
		for _, e := range it.Edits {
			item.AdditionalTextEdits = append(item.AdditionalTextEdits, lsp.TextEdit{Range: page.span(e.Span), NewText: e.New})
		}
		out.Items = append(out.Items, item)
	}
	return out
}

func (a *expected) symbols(path string) any {
	page := a.page(a.snap.File(path))
	var list func([]ide.Symbol) []lsp.DocumentSymbol
	list = func(symbols []ide.Symbol) []lsp.DocumentSymbol {
		out := []lsp.DocumentSymbol{}
		for _, s := range symbols {
			out = append(out, lsp.DocumentSymbol{
				Name: s.Name, Detail: s.Detail, Kind: int(s.Kind), Range: page.span(s.Span.Union(s.NameSpan)), SelectionRange: page.span(s.NameSpan), Children: list(s.Children),
			})
		}
		return out
	}
	return list(ide.Symbols(a.snap.File(path)))
}

func (a *expected) tokens(path string) any {
	page := a.page(a.snap.File(path))
	out := lsp.SemanticTokens{Data: []uint32{}}
	var last lsp.Position
	for _, t := range ide.Tokens(a.snap, path) {
		r := page.span(t.Span)
		if r.Start.Line != r.End.Line {
			continue
		}
		col := r.Start.Character
		if r.Start.Line == last.Line {
			col -= last.Character
		}
		out.Data = append(out.Data, r.Start.Line-last.Line, col, r.End.Character-r.Start.Character, uint32(t.Type), uint32(t.Mods))
		last = r.Start
	}
	return out
}

func (a *expected) folds(path string) any {
	page := a.page(a.snap.File(path))
	out := []lsp.FoldingRange{}
	seen := map[uint32]bool{}
	for _, fold := range ide.Folds(a.snap.File(path)) {
		r := page.span(fold.Span)
		from, to := r.Start.Line, r.End.Line
		if fold.Kind == "" && to > from { // the line of the closing brace is left
			to--
		}
		if to > from && !seen[from] {
			seen[from] = true
			out = append(out, lsp.FoldingRange{StartLine: from, EndLine: to, Kind: fold.Kind})
		}
	}
	return out
}

func (a *expected) hints(path string) any {
	f := a.snap.File(path)
	out := []lsp.InlayHint{}
	for _, h := range ide.Hints(a.snap, path, syntax.Span{E: int32(len(f.Text()))}) {
		out = append(out, lsp.InlayHint{Position: a.page(f).position(h.At), Label: h.Text, Kind: 1, PaddingLeft: true})
	}
	return out
}

// fixes returns the code actions for a stretch of a file, or only those that organize its
// imports.
func (a *expected) fixes(path string, span syntax.Span, imports bool) any {
	out := []lsp.CodeAction{}
	add := func(kind string, x ide.Action) {
		action := lsp.CodeAction{Title: x.Title, Kind: kind, IsPreferred: x.Preferred, Edit: &lsp.WorkspaceEdit{}}
		for _, d := range x.Solves {
			action.Diagnostics = append(action.Diagnostics, a.problem(path, d))
		}
		for f, edits := range x.Edits {
			d := lsp.TextDocumentEdit{Edits: []lsp.TextEdit{}}
			d.TextDocument.URI = uriOf(f.Path)
			if v, ok := a.open[f.Path]; ok {
				d.TextDocument.Version = &v
			}
			for _, e := range edits {
				d.Edits = append(d.Edits, lsp.TextEdit{Range: a.page(f).span(e.Span), NewText: e.New})
			}
			action.Edit.DocumentChanges = append(action.Edit.DocumentChanges, d)
		}
		slices.SortFunc(action.Edit.DocumentChanges, func(x, y lsp.TextDocumentEdit) int {
			return strings.Compare(x.TextDocument.URI, y.TextDocument.URI)
		})
		out = append(out, action)
	}
	if !imports {
		for _, x := range ide.Fixes(context.Background(), a.snap, a.roots, path, span) {
			add("quickfix", x)
		}
		if x := ide.Fill(a.snap, path, span); x != nil {
			add("refactor.rewrite", *x)
		}
	}
	if x := ide.OrganizeImports(context.Background(), a.snap, a.roots, path); x != nil {
		add("source.organizeImports", *x)
	}
	return out
}

// same reports whether raw is what encoding/json writes for want, or means the same. If
// not it shows both from where they differ.
func same(raw json.RawMessage, want any) (difference string) {
	text := encode(want)
	if bytes.Equal(raw, text) {
		return ""
	}
	var x, y any
	if err := json.Unmarshal(raw, &x); err != nil {
		return "it is not JSON: " + err.Error()
	}
	if err := json.Unmarshal(text, &y); err != nil {
		return "the judge does not write JSON: " + err.Error()
	}
	if reflect.DeepEqual(x, y) {
		return ""
	}
	i := 0
	for i < min(len(raw), len(text)) && raw[i] == text[i] {
		i++
	}
	from := max(0, i-60)
	return "got ..." + string(raw[from:min(len(raw), i+900)]) + " want ..." + string(text[from:min(len(text), i+900)])
}

// listNumber returns the number that the server gave to a list of completions.
func listNumber(raw json.RawMessage) (n uint64) {
	_, rest, _ := bytes.Cut(raw, []byte(`"data":{"list":`))
	for _, c := range rest[:min(len(rest), 20)] {
		if c < '0' || c > '9' {
			break
		}
		n = n*10 + uint64(c-'0')
	}
	return n
}
