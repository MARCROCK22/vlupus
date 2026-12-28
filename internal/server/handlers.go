package server

import (
	"context"
	"encoding/json"
	"iter"
	"maps"
	"path/filepath"
	"slices"
	"strings"
	"unicode/utf16"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// call is one request with the state it is answered from.
type call struct {
	s      *Server
	m      *lsp.Message
	answer handler
	ctx    context.Context
	cancel context.CancelFunc
	snap   *cache.Snapshot
	roots  []string
	hurry  bool // the goroutine that reads is waiting for the answer
	late   bool // and it should not
}

// slow is for the handlers of quick requests to call before anything that can take long.
// If it returns true they have to return, whatever it is, and they will run again where
// nobody waits for them.
func (c *call) slow() bool {
	c.late = c.hurry
	return c.late
}

type handler func(*call, json.RawMessage) (any, error)

var handlers = map[string]handler{
	"textDocument/hover":               handle(hover),
	"textDocument/definition":          handle(definition),
	"textDocument/typeDefinition":      handle(typeDefinition),
	"textDocument/implementation":      handle(implementation),
	"textDocument/references":          handle(references),
	"textDocument/documentHighlight":   handle(highlight),
	"textDocument/completion":          handle(complete),
	"completionItem/resolve":           handle(resolve),
	"textDocument/signatureHelp":       handle(signature),
	"textDocument/documentSymbol":      handle(documentSymbols),
	"workspace/symbol":                 handle(workspaceSymbols),
	"textDocument/prepareRename":       handle(prepareRename),
	"textDocument/rename":              handle(rename),
	"textDocument/codeAction":          handle(codeActions),
	"textDocument/formatting":          handle(formatting),
	"textDocument/foldingRange":        handle(folding),
	"textDocument/semanticTokens/full": handle(semanticTokens),
	"textDocument/inlayHint":           handle(inlayHints),
}

// quick has the requests that most times take less than to start a goroutine. Their
// handlers must call slow when it is not so.
var quick = map[string]bool{
	"textDocument/hover":             true,
	"textDocument/definition":        true,
	"textDocument/typeDefinition":    true,
	"textDocument/documentHighlight": true,
	"textDocument/signatureHelp":     true,
	"textDocument/documentSymbol":    true,
}

func handle[P any](f func(*call, *P) (any, error)) handler {
	return func(c *call, raw json.RawMessage) (any, error) {
		p, err := lsp.Decode[P](raw)
		if err != nil {
			return nil, &lsp.Error{Code: lsp.InvalidParams, Message: err.Error()}
		}
		return f(c, p)
	}
}

// file returns the file of a request, nil if it is not V code or cannot be read.
func (c *call) file(uri string) *cache.File {
	path, ok := c.s.path(uri)
	if !ok || !cache.IsSource(path) {
		return nil
	}
	return c.snap.File(path)
}

// fresh returns an error if one of the files was edited after the request was made.
// Changes computed for its old text would spoil the new one.
func (c *call) fresh(files iter.Seq[*cache.File]) error {
	c.s.mu.Lock()
	now := c.s.snap
	c.s.mu.Unlock()
	for f := range files {
		if !now.Holds(f) {
			return &lsp.Error{Code: lsp.ContentModified, Message: filepath.Base(f.Path) + " was edited in the meantime"}
		}
	}
	return nil
}

// at returns the file and offset of a request.
func (c *call) at(p *lsp.TextDocumentPositionParams) (path string, off int, ok bool) {
	f := c.file(p.TextDocument.URI)
	if f == nil {
		return "", 0, false
	}
	if !c.snap.Checked(f.Path) && c.slow() {
		return "", 0, false
	}
	return f.Path, f.Lines().Offset(p.Position.Line, p.Position.Character), true
}

func hover(c *call, p *lsp.TextDocumentPositionParams) (any, error) {
	path, off, ok := c.at(p)
	if !ok {
		return nil, nil
	}
	h := ide.Hover(c.snap, path, off)
	if h == nil {
		return nil, nil
	}
	text := "```v\n" + h.Code + "\n```"
	if h.Doc != "" {
		text += "\n\n" + h.Doc
	}
	return &lsp.Hover{Contents: lsp.MarkupContent{Kind: "markdown", Value: text}, Range: rangeOf(c.snap.File(path), h.Span)}, nil
}

func (c *call) locations(list []ide.Location) (any, error) {
	out := make([]lsp.Location, len(list))
	var file *cache.File
	var uri string
	var at text.Cursor
	for i, l := range list { // those of a file come together, and in order
		if l.File != file {
			file, uri, at = l.File, c.s.uri(l.File.Path), l.File.Lines().Cursor()
		}
		out[i] = lsp.Location{URI: uri, Range: rangeAt(&at, l.Span)}
	}
	return out, nil
}

func definition(c *call, p *lsp.TextDocumentPositionParams) (any, error) {
	path, off, ok := c.at(p)
	if !ok {
		return nil, nil
	}
	return c.locations(ide.Definition(c.snap, path, off))
}

func typeDefinition(c *call, p *lsp.TextDocumentPositionParams) (any, error) {
	path, off, ok := c.at(p)
	if !ok {
		return nil, nil
	}
	return c.locations(ide.TypeDefinition(c.snap, path, off))
}

func implementation(c *call, p *lsp.TextDocumentPositionParams) (any, error) {
	path, off, ok := c.at(p)
	if !ok {
		return nil, nil
	}
	return c.locations(ide.Implementations(c.ctx, c.snap, c.roots, path, off))
}

func references(c *call, p *lsp.ReferenceParams) (any, error) {
	path, off, ok := c.at(&p.TextDocumentPositionParams)
	if !ok {
		return nil, nil
	}
	var list []ide.Location
	for _, r := range ide.References(c.ctx, c.snap, c.roots, path, off) {
		if !r.Def || p.Context.IncludeDeclaration {
			list = append(list, r.Location)
		}
	}
	return c.locations(list)
}

func highlight(c *call, p *lsp.TextDocumentPositionParams) (any, error) {
	path, off, ok := c.at(p)
	if !ok {
		return nil, nil
	}
	out := []lsp.DocumentHighlight{}
	lines := c.snap.File(path).Lines().Cursor()
	for _, r := range ide.Highlight(c.snap, path, off) {
		kind := 2 // read
		if r.Def {
			kind = 3 // write
		}
		out = append(out, lsp.DocumentHighlight{Range: rangeAt(&lines, r.Span), Kind: kind})
	}
	return out, nil
}

func complete(c *call, p *lsp.TextDocumentPositionParams) (any, error) {
	path, off, ok := c.at(p)
	if !ok {
		return nil, nil
	}
	list := ide.Complete(c.snap, path, off)
	if list == nil {
		return nil, nil
	}
	c.s.mu.Lock()
	c.s.lists++
	id := c.s.lists
	c.s.last = list
	c.s.mu.Unlock()
	f := c.snap.File(path)
	out := &lsp.CompletionList{IsIncomplete: list.Partial, Items: make([]lsp.CompletionItem, len(list.Items))}
	replace := rangeOf(f, list.Replace)
	for i := range list.Items {
		it := &list.Items[i]
		item := lsp.CompletionItem{
			Label: it.Label, Kind: int(it.Kind), Detail: it.Detail, SortText: list.SortText(i), Data: &lsp.ItemData{List: id, Item: i},
			TextEdit: &lsp.TextEdit{Range: replace, NewText: it.Label},
		}
		if c.s.snippet && it.Snippet != "" {
			item.TextEdit.NewText, item.InsertTextFormat = it.Snippet, 2
		} else if it.Insert != "" {
			item.TextEdit.NewText = it.Insert
		}
		for _, e := range it.Edits {
			item.AdditionalTextEdits = append(item.AdditionalTextEdits, lsp.TextEdit{Range: rangeOf(f, e.Span), NewText: e.New})
		}
		out.Items[i] = item
	}
	return out, nil
}

func resolve(c *call, p *lsp.CompletionItem) (any, error) {
	c.s.mu.Lock()
	id, list := c.s.lists, c.s.last
	c.s.mu.Unlock()
	if p.Data != nil && list != nil && p.Data.List == id && p.Data.Item >= 0 && p.Data.Item < len(list.Items) {
		if doc := list.Items[p.Data.Item].Doc(); doc != "" {
			p.Documentation = &lsp.MarkupContent{Kind: "markdown", Value: doc}
		}
	}
	return p, nil
}

func signature(c *call, p *lsp.TextDocumentPositionParams) (any, error) {
	path, off, ok := c.at(p)
	if !ok {
		return nil, nil
	}
	sig := ide.SignatureHelp(c.snap, path, off)
	if sig == nil {
		return nil, nil
	}
	info := lsp.SignatureInformation{Label: sig.Label, Parameters: []lsp.ParameterInformation{}}
	if sig.Doc != "" {
		info.Documentation = &lsp.MarkupContent{Kind: "markdown", Value: sig.Doc}
	}
	units := func(n int) int { return len(utf16.Encode([]rune(sig.Label[:n]))) }
	for _, q := range sig.Params {
		info.Parameters = append(info.Parameters, lsp.ParameterInformation{Label: [2]int{units(q[0]), units(q[1])}})
	}
	return &lsp.SignatureHelp{Signatures: []lsp.SignatureInformation{info}, ActiveParameter: sig.Active}, nil
}

func workspaceSymbols(c *call, p *lsp.WorkspaceSymbolParams) (any, error) {
	out := []lsp.SymbolInformation{}
	for _, s := range ide.WorkspaceSymbols(c.ctx, c.snap, c.roots, p.Query) {
		out = append(out, lsp.SymbolInformation{Name: s.Name, Kind: int(s.Kind), Location: c.s.location(s.Location), ContainerName: s.Container})
	}
	return out, nil
}

func prepareRename(c *call, p *lsp.TextDocumentPositionParams) (any, error) {
	path, off, ok := c.at(p)
	if !ok {
		return nil, nil
	}
	span, name, err := ide.Renameable(c.snap, c.roots, path, off)
	if err != nil {
		return nil, err
	}
	return &lsp.PrepareRenameResult{Range: rangeOf(c.snap.File(path), span), Placeholder: name}, nil
}

func rename(c *call, p *lsp.RenameParams) (any, error) {
	path, off, ok := c.at(&p.TextDocumentPositionParams)
	if !ok {
		return nil, nil
	}
	r, err := ide.Rename(c.ctx, c.snap, c.roots, path, off, p.NewName)
	if err != nil {
		return nil, err
	}
	if err := c.fresh(maps.Keys(r.Edits)); err != nil {
		return nil, err
	}
	out := c.workspaceEdit(r.Edits)
	if len(r.Notes) > 0 {
		c.s.message(3, strings.Join(r.Notes[:min(len(r.Notes), 5)], " "))
	}
	if n := len(r.Doubts); n > 0 {
		var list []string
		for _, d := range r.Doubts[:min(n, 5)] {
			list = append(list, where(d))
		}
		if n > 5 {
			list = append(list, "...")
		}
		c.s.message(2, "Rename left "+plural(n, "place")+" with the same name alone, because it is not certain what they mean: "+strings.Join(list, ", "))
	}
	return out, nil
}

func (c *call) workspaceEdit(edits map[*cache.File][]ide.Edit) *lsp.WorkspaceEdit {
	out := &lsp.WorkspaceEdit{Changes: map[string][]lsp.TextEdit{}}
	for f, list := range edits {
		var texts []lsp.TextEdit
		for _, e := range list {
			texts = append(texts, lsp.TextEdit{Range: rangeOf(f, e.Span), NewText: e.New})
		}
		if !c.s.versions {
			out.Changes[c.s.uri(f.Path)] = texts
			continue
		}
		d := lsp.TextDocumentEdit{Edits: texts}
		d.TextDocument.URI = c.s.uri(f.Path)
		if f.Open {
			d.TextDocument.Version = &f.Version
		}
		out.DocumentChanges = append(out.DocumentChanges, d)
	}
	slices.SortFunc(out.DocumentChanges, func(a, b lsp.TextDocumentEdit) int {
		return strings.Compare(a.TextDocument.URI, b.TextDocument.URI)
	})
	return out
}

const (
	quickFix        = "quickfix"
	organizeImports = "source.organizeImports"
)

func codeActions(c *call, p *lsp.CodeActionParams) (any, error) {
	f := c.file(p.TextDocument.URI)
	if f == nil || library(c.snap.Config, c.roots, f.Path) {
		return nil, nil
	}
	wanted := func(kind string) bool {
		return len(p.Context.Only) == 0 || slices.ContainsFunc(p.Context.Only, func(k string) bool {
			return k == "" || k == kind || strings.HasPrefix(kind, k+".")
		})
	}
	out := []lsp.CodeAction{}
	files := map[*cache.File]bool{}
	add := func(kind string, a *ide.Action) {
		for f := range a.Edits {
			files[f] = true
		}
		action := lsp.CodeAction{Title: a.Title, Kind: kind, IsPreferred: a.Preferred, Edit: c.workspaceEdit(a.Edits)}
		for _, d := range a.Solves {
			action.Diagnostics = append(action.Diagnostics, diagnostic(f, d))
		}
		out = append(out, action)
	}
	if wanted(quickFix) {
		l := f.Lines()
		span := syntax.Span{
			P: int32(l.Offset(p.Range.Start.Line, p.Range.Start.Character)),
			E: int32(l.Offset(p.Range.End.Line, p.Range.End.Character)),
		}
		for _, a := range ide.Fixes(c.ctx, c.snap, c.roots, f.Path, span) {
			add(quickFix, &a)
		}
	}
	// Editors ask at every move of the cursor, which cannot be for this.
	if wanted(organizeImports) && (len(p.Context.Only) > 0 || p.Context.TriggerKind != 2) {
		if a := ide.OrganizeImports(c.ctx, c.snap, c.roots, f.Path); a != nil {
			add(organizeImports, a)
		}
	}
	return out, c.fresh(maps.Keys(files))
}

func formatting(c *call, p *lsp.DocumentParams) (any, error) {
	f := c.file(p.TextDocument.URI)
	if f == nil {
		return nil, nil
	}
	edits, err := c.s.format(c.ctx, c.snap.Config.VRoot, f)
	if err != nil {
		return nil, err
	}
	if err := c.fresh(slices.Values([]*cache.File{f})); err != nil {
		return nil, err
	}
	if edits == nil {
		edits = []lsp.TextEdit{}
	}
	return edits, nil
}

func folding(c *call, p *lsp.DocumentParams) (any, error) {
	f := c.file(p.TextDocument.URI)
	if f == nil {
		return nil, nil
	}
	out := []lsp.FoldingRange{}
	seen := map[uint32]bool{}
	for _, fold := range ide.Folds(f) {
		r := rangeOf(f, fold.Span)
		if fold.Kind == "" && r.End.Line > r.Start.Line {
			r.End.Line-- // keep the closing brace visible
		}
		if r.End.Line > r.Start.Line && !seen[r.Start.Line] {
			seen[r.Start.Line] = true
			out = append(out, lsp.FoldingRange{StartLine: r.Start.Line, EndLine: r.End.Line, Kind: fold.Kind})
		}
	}
	return out, nil
}

func semanticTokens(c *call, p *lsp.DocumentParams) (any, error) {
	f := c.file(p.TextDocument.URI)
	if f == nil {
		return nil, nil
	}
	tokens := ide.Tokens(c.snap, f.Path)
	data := make([]uint32, 0, 5*len(tokens))
	var line, col uint32
	for _, t := range tokens {
		r := rangeOf(f, t.Span)
		if r.End.Line != r.Start.Line {
			continue
		}
		if r.Start.Line != line {
			col = 0
		}
		data = append(data, r.Start.Line-line, r.Start.Character-col, r.End.Character-r.Start.Character, uint32(t.Type), uint32(t.Mods))
		line, col = r.Start.Line, r.Start.Character
	}
	return &lsp.SemanticTokens{Data: data}, nil
}

func inlayHints(c *call, p *lsp.InlayHintParams) (any, error) {
	f := c.file(p.TextDocument.URI)
	if f == nil {
		return nil, nil
	}
	l := f.Lines()
	span := syntax.Span{
		P: int32(l.Offset(p.Range.Start.Line, p.Range.Start.Character)),
		E: int32(l.Offset(p.Range.End.Line, p.Range.End.Character)),
	}
	out := []lsp.InlayHint{}
	for _, h := range ide.Hints(c.snap, f.Path, span) {
		pos := rangeOf(f, syntax.Span{P: int32(h.At), E: int32(h.At)}).Start
		out = append(out, lsp.InlayHint{Position: pos, Label: h.Text, Kind: 1, PaddingLeft: true})
	}
	return out, nil
}
