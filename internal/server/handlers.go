package server

import (
	"context"
	"encoding/json"
	"iter"
	"maps"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"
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
	hurry  bool   // the goroutine that reads is waiting for the answer
	late   bool   // and it should not
	sent   func() // what to do when the answer has been sent, if anything
}

// slow is for the handlers of quick requests to call before anything that can take long.
// If it returns true they have to return, whatever it is, and they will run again where
// nobody waits for them.
func (c *call) slow() bool {
	c.late = c.hurry
	return c.late
}

// long is slow for the requests about the whole project, which take long until it is
// indexed.
func (c *call) long() bool { return !c.snap.Indexed(c.roots) && c.slow() }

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
	"textDocument/hover":               true,
	"textDocument/definition":          true,
	"textDocument/typeDefinition":      true,
	"textDocument/references":          true,
	"textDocument/documentHighlight":   true,
	"textDocument/signatureHelp":       true,
	"textDocument/documentSymbol":      true,
	"workspace/symbol":                 true,
	"textDocument/semanticTokens/full": true,
	"textDocument/completion":          true,
	"completionItem/resolve":           true,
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
	if c.long() {
		return nil, nil
	}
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
	if c.long() {
		return nil, nil
	}
	return symbolList(ide.WorkspaceSymbols(c.ctx, c.snap, c.roots, p.Query), c.s.uri), nil
}

// symbolList writes a list of lsp.SymbolInformation. encoding/json would take longer than
// finding them.
func symbolList(list []cache.Found, uri func(path string) string) json.RawMessage {
	b := append(make([]byte, 0, 2+len(list)*256), '[')
	for i, f := range list {
		if i > 0 {
			b = append(b, ',')
		}
		b = lsp.AppendString(append(b, `{"name":`...), f.Name)
		b = strconv.AppendInt(append(b, `,"kind":`...), int64(ide.KindOf(f)), 10)
		b = lsp.AppendString(append(b, `,"location":{"uri":`...), uri(f.Path))
		b = lsp.AppendRange(append(b, `,"range":`...), lsp.Range{Start: lsp.Position{Line: f.Line, Character: f.Col}, End: lsp.Position{Line: f.EndLine, Character: f.EndCol}})
		b = append(b, '}')
		if f.Module != "" {
			b = lsp.AppendString(append(b, `,"containerName":`...), f.Module)
		}
		b = append(b, '}')
	}
	return append(b, ']')
}

// prepareLimit is for how long it is looked whether a name can change, before the user is asked for
// the new one, which has to seem instant.
const prepareLimit = 50 * time.Millisecond

func prepareRename(c *call, p *lsp.TextDocumentPositionParams) (any, error) {
	path, off, ok := c.at(p)
	if !ok {
		return nil, nil
	}
	answer := func(ctx context.Context) (any, error) {
		span, name, err := ide.Renameable(ctx, c.snap, c.roots, path, off)
		if err != nil {
			return nil, err
		}
		return &lsp.PrepareRenameResult{Range: rangeOf(c.snap.File(path), span), Placeholder: name}, nil
	}
	over, cancel := context.WithCancel(c.ctx)
	cancel()
	early, err := answer(over)
	if err != nil {
		return nil, err
	}
	return c.within(prepareLimit, early, answer)
}

// within returns what look finds, or early if that takes longer than limit. The check of a big
// file does not end with its context, so look can go on for a while after the answer.
func (c *call) within(limit time.Duration, early any, look func(context.Context) (any, error)) (any, error) {
	ctx, cancel := context.WithTimeout(c.ctx, limit)
	defer cancel()
	type found struct {
		result any
		err    error
	}
	done := make(chan found, 1)
	c.s.wg.Go(func() {
		c.s.guard(c.m.Method, func() {
			result, err := look(ctx)
			done <- found{result, err}
		})
	})
	select {
	case f := <-done:
		return f.result, f.err
	case <-ctx.Done():
		return early, nil
	}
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
	rewrite         = "refactor.rewrite"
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
	l := f.Lines()
	span := syntax.Span{
		P: int32(l.Offset(p.Range.Start.Line, p.Range.Start.Character)),
		E: int32(l.Offset(p.Range.End.Line, p.Range.End.Character)),
	}
	if wanted(quickFix) {
		for _, a := range ide.Fixes(c.ctx, c.snap, c.roots, f.Path, span) {
			add(quickFix, &a)
		}
	}
	if wanted(rewrite) {
		if a := ide.Fill(c.snap, f.Path, span); a != nil {
			add(rewrite, a)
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
