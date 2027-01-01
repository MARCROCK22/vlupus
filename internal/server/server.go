// Package server keeps the state of an editing session and answers the requests
// of the editor.
//
// One goroutine at a time reads messages. It applies notifications in order, which
// only means making a new snapshot, and answers the requests that take no time. For the
// others it starts a goroutine with the snapshot of that moment. So typing is never held
// up by an earlier request, whatever the size of the project.
package server

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log"
	"maps"
	"path/filepath"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Options are the settings an editor can send as initializationOptions.
type Options struct {
	VRoot          string `json:"vroot"`          // where V is installed, found by itself when empty
	InlayHints     bool   `json:"inlayHints"`     // show the types of variables
	SemanticTokens *bool  `json:"semanticTokens"` // color names by meaning, on by default
	Placeholders   bool   `json:"placeholders"`   // complete calls with a place for each argument
}

// Server is one session.
type Server struct {
	conn    *lsp.Conn
	log     *log.Logger
	version string

	mu      sync.Mutex
	snap    *cache.Snapshot
	roots   []string
	uris    map[string]string // how the editor writes the paths of open files
	paths   map[string]string // the reverse
	changed string            // the file edited last
	opened  []string          // the files opened since diagnoseOnce looked
	running map[string]context.CancelFunc
	busy    int       // how many requests and diagnostics are being worked on
	asked   time.Time // when the last request was over
	over    bool      // Run has ended
	calm    sync.Cond // for when one of the three before or snap changes
	lists   uint64
	recent  [4]*ide.Completion // the last lists, for completionItem/resolve

	// Set by initialize and constant from then on.
	opts    Options
	ready   bool
	watches bool // the editor reports changes on disk
	outside bool // and those out of its folders too
	snippet bool
	nested  bool // it can show the symbols of a file as a tree
	// versions tells that edits can say which version of a file they are for.
	versions bool

	shutdown   bool
	turn       turn
	ended      chan error // gets why the session ended
	kick       chan struct{}
	idle       chan struct{} // holds a value when the diagnostics are done
	formatting chan struct{} // holds a value while `v fmt` runs
	prepared   sync.Once     // makes what completions offer
	wg         sync.WaitGroup

	published map[string]report // by path; owned by the diagnostics goroutine
}

// report is what the editor was told about a file.
type report struct {
	file  *cache.File
	diags []sema.Diag
	snap  *cache.Snapshot // that it was made from
	// closed tells that the file was closed after that, although it is open again. The
	// editor may have forgotten what it was told.
	closed bool
	// library is what library said, which depends on the folders of the project.
	library bool
}

// New returns a server that talks over conn.
func New(conn *lsp.Conn, logger *log.Logger, version string, opts Options) *Server {
	s := &Server{
		conn: conn, log: logger, version: version, opts: opts, uris: map[string]string{}, paths: map[string]string{}, running: map[string]context.CancelFunc{},
		ended: make(chan error, 1), kick: make(chan struct{}, 1), idle: make(chan struct{}, 1), formatting: make(chan struct{}, 1), published: map[string]report{},
	}
	s.calm.L = &s.mu
	return s
}

// ErrNoShutdown is returned by Run when the editor leaves without saying goodbye.
var ErrNoShutdown = errors.New("the connection closed without a shutdown request")

// leaving is how long the server waits for what is still running when it exits.
const leaving = 2 * time.Second

// Run serves until the editor asks to exit or the connection closes.
func (s *Server) Run() error {
	done := make(chan struct{})
	s.wg.Go(func() { s.diagnose(done) })
	s.wg.Go(func() { s.prepare(done) })
	defer func() {
		close(done)
		s.mu.Lock()
		s.over = true
		s.calm.Broadcast()
		for _, cancel := range s.running {
			cancel()
		}
		s.mu.Unlock()
		// An editor that has stopped reading would hold the last answers forever.
		idle := make(chan struct{})
		go func() {
			s.wg.Wait()
			close(idle)
		}()
		select {
		case <-idle:
		case <-time.After(leaving):
		}
	}()
	s.wg.Go(s.serve)
	return <-s.ended
}

// serve reads messages and deals with them until the session ends or another goroutine
// has the turn.
func (s *Server) serve() {
	for {
		m, err := s.conn.Read()
		if err != nil {
			if bad, ok := errors.AsType[*lsp.Error](err); ok {
				s.reply(nil, nil, bad)
				continue
			}
			if errors.Is(err, io.EOF) {
				err = s.leave()
			}
			s.ended <- err
			return
		}
		switch {
		case m.Method == "exit":
			s.ended <- s.leave()
			return
		case m.Method == "": // the answer to a request of ours
			if m.Error != nil {
				s.log.Printf("the editor refused %s: %s", m.ID, m.Error.Message)
			}
		case m.IsRequest():
			if !s.request(m) {
				return
			}
		default:
			s.guard(m.Method, func() { s.notification(m) })
		}
	}
}

// leave returns the result of Run when the editor goes away.
func (s *Server) leave() error {
	if s.shutdown {
		return nil
	}
	return ErrNoShutdown
}

// guard keeps a bug in one request from ending the session.
func (s *Server) guard(what string, f func()) (ok bool) {
	defer func() {
		if r := recover(); r != nil {
			s.log.Printf("panic in %s: %v\n%s", what, r, debug.Stack())
			ok = false
		}
	}()
	f()
	return true
}

func (s *Server) reply(id json.RawMessage, result any, err error) {
	if err := s.conn.Reply(id, result, err); err != nil {
		s.log.Printf("cannot write an answer: %v", err)
	}
}

// request answers a request, and reports whether the caller still has the turn to read.
func (s *Server) request(m *lsp.Message) bool {
	switch {
	case m.Method == "initialize":
		if s.ready {
			s.reply(m.ID, nil, &lsp.Error{Code: lsp.InvalidRequest, Message: "initialize was sent twice"})
			return true
		}
		var p lsp.InitializeParams
		if err := json.Unmarshal(m.Params, &p); err != nil {
			s.reply(m.ID, nil, &lsp.Error{Code: lsp.InvalidParams, Message: err.Error()})
			return true
		}
		s.reply(m.ID, s.initialize(&p), nil)
		return true
	case !s.ready:
		s.reply(m.ID, nil, &lsp.Error{Code: lsp.ServerNotInitialized, Message: "the server is not initialized"})
		return true
	case s.shutdown:
		s.reply(m.ID, nil, &lsp.Error{Code: lsp.InvalidRequest, Message: "the server is shutting down"})
		return true
	case m.Method == "shutdown":
		s.shutdown = true
		s.reply(m.ID, nil, nil)
		return true
	}
	h := handlers[m.Method]
	if h == nil { // which is not quick: an editor that does not read would hold who reads here
		h = func(*call, json.RawMessage) (any, error) {
			return nil, &lsp.Error{Code: lsp.MethodNotFound, Message: "unknown method " + m.Method}
		}
	}
	c := &call{s: s, m: m, answer: h}
	c.ctx, c.cancel = context.WithCancel(context.Background())
	s.mu.Lock()
	s.running[string(m.ID)] = c.cancel
	s.busy++
	c.snap, c.roots = s.snap, s.roots
	s.mu.Unlock()
	if !quick[m.Method] {
		s.wg.Go(c.run)
		return true
	}
	n := s.begin()
	c.hurry = true
	if c.run(); c.late {
		c.hurry = false
		s.wg.Go(c.run)
	}
	return s.end(n)
}

// run makes and sends the answer. If there is a hurry it may find out that it is late.
func (c *call) run() {
	var result any
	var err error
	if !c.s.guard(c.m.Method, func() { result, err = c.answer(c, c.m.Params) }) {
		err = &lsp.Error{Code: lsp.InternalError, Message: "the server failed on " + c.m.Method}
	}
	if c.hurry && c.late {
		return
	}
	if c.ctx.Err() != nil {
		result, err = nil, &lsp.Error{Code: lsp.RequestCancelled, Message: "cancelled"}
	}
	c.cancel()
	c.s.mu.Lock()
	delete(c.s.running, string(c.m.ID))
	c.s.busy--
	c.s.asked = time.Now()
	c.s.calm.Broadcast()
	c.s.mu.Unlock()
	c.s.reply(c.m.ID, result, err) // which can block, if the editor does not read
	if c.sent != nil {
		c.sent()
	}
}

func (s *Server) initialize(p *lsp.InitializeParams) any {
	if len(p.InitializationOptions) > 0 {
		if err := json.Unmarshal(p.InitializationOptions, &s.opts); err != nil {
			s.log.Printf("cannot read initializationOptions: %v", err)
		}
	}
	for _, f := range p.WorkspaceFolders {
		if dir, ok := pathOf(f.URI); ok {
			s.roots = append(s.roots, dir)
		}
	}
	if len(s.roots) == 0 {
		if dir, ok := pathOf(p.RootURI); ok {
			s.roots = []string{dir}
		} else if p.RootPath != "" {
			s.roots = []string{project.OnDisk(p.RootPath)}
		}
	}
	watch := p.Capabilities.Workspace.DidChangeWatchedFiles
	s.watches = watch.DynamicRegistration
	s.outside = watch.RelativePatternSupport
	s.nested = p.Capabilities.TextDocument.DocumentSymbol.HierarchicalDocumentSymbolSupport
	s.snippet = p.Capabilities.TextDocument.Completion.CompletionItem.SnippetSupport
	s.versions = p.Capabilities.Workspace.WorkspaceEdit.DocumentChanges
	s.snap = cache.New(project.Detect(s.opts.VRoot, s.roots...))
	s.ready = true

	type m = map[string]any
	// Watching files does not tell about the folders that hold them.
	folders := m{"filters": []m{{"scheme": "file", "pattern": m{"glob": "**/*", "matches": "folder"}}}}
	caps := m{
		"textDocumentSync":           m{"openClose": true, "change": 2, "save": m{"includeText": false}},
		"hoverProvider":              true,
		"definitionProvider":         true,
		"typeDefinitionProvider":     true,
		"implementationProvider":     true,
		"referencesProvider":         true,
		"documentHighlightProvider":  true,
		"documentSymbolProvider":     true,
		"workspaceSymbolProvider":    true,
		"foldingRangeProvider":       true,
		"documentFormattingProvider": vexe(s.snap.Config.VRoot) != "",
		"renameProvider":             m{"prepareProvider": true},
		"completionProvider":         m{"triggerCharacters": []string{".", "@"}, "resolveProvider": true},
		"signatureHelpProvider":      m{"triggerCharacters": []string{"(", ","}, "retriggerCharacters": []string{")"}},
		"workspace": m{
			"workspaceFolders": m{"supported": true, "changeNotifications": true},
			"fileOperations":   m{"didRename": folders, "didDelete": folders},
		},
	}
	if p.Capabilities.TextDocument.CodeAction.CodeActionLiteralSupport != nil {
		caps["codeActionProvider"] = m{"codeActionKinds": []string{quickFix, rewrite, organizeImports}}
	}
	if s.opts.SemanticTokens == nil || *s.opts.SemanticTokens {
		caps["semanticTokensProvider"] = m{
			"legend": m{"tokenTypes": ide.TokenTypes, "tokenModifiers": ide.TokenModifiers}, "full": true,
		}
	}
	if s.opts.InlayHints {
		caps["inlayHintProvider"] = true
	}
	return m{"capabilities": caps, "serverInfo": m{"name": "vlupus", "version": s.version}}
}

func (s *Server) initialized() {
	if s.watches {
		type m = map[string]any
		watchers := []m{{"globPattern": "**/*.{v,vsh}"}, {"globPattern": "**/v.mod"}}
		if s.outside {
			for _, dir := range s.snap.Config.VModules {
				watchers = append(watchers, m{"globPattern": m{"baseUri": uriOf(dir), "pattern": "**/*.v"}})
			}
		}
		s.conn.Request("watch", "client/registerCapability", m{"registrations": []m{{
			"id": "watch", "method": "workspace/didChangeWatchedFiles",
			"registerOptions": m{"watchers": watchers},
		}}})
	}
	time.AfterFunc(time.Second, s.rest) // if no file is opened
	cfg := s.snap.Config
	s.log.Printf("vlupus %s, V in %q, modules in %q, folders %q", s.version, cfg.VRoot, cfg.VModules, s.roots)
	if cfg.VRoot == "" {
		s.message(2, "vlupus did not find V, so it only checks the syntax. Set VROOT or the vroot option to the folder where V is installed.")
	}
}

// message shows a message to the user. kind is 1 for errors, 2 for warnings and 3
// for the rest.
func (s *Server) message(kind int, text string) {
	s.conn.Notify("window/showMessage", lsp.ShowMessageParams{Type: kind, Message: text})
}

func (s *Server) notification(m *lsp.Message) {
	if m.Method == "$/cancelRequest" {
		var p lsp.CancelParams
		if json.Unmarshal(m.Params, &p) == nil {
			s.mu.Lock()
			if cancel := s.running[string(p.ID)]; cancel != nil {
				cancel()
			}
			s.mu.Unlock()
		}
		return
	}
	if !s.ready {
		return
	}
	read := func(p any) bool {
		if err := json.Unmarshal(m.Params, p); err != nil {
			s.log.Printf("%s: %v", m.Method, err)
			return false
		}
		return true
	}
	switch m.Method {
	case "initialized":
		s.initialized()
	case "textDocument/didOpen":
		var p lsp.DidOpenParams
		if read(&p) {
			if path, ok := pathOf(p.TextDocument.URI); ok {
				s.mu.Lock()
				s.uris[path], s.paths[p.TextDocument.URI] = p.TextDocument.URI, path
				s.opened = append(s.opened, path)
				s.mu.Unlock()
				s.update(path, s.snap.WithOpen(path, p.TextDocument.Text, p.TextDocument.Version))
			}
		}
	case "textDocument/didChange":
		var p lsp.DidChangeParams
		if read(&p) {
			s.change(&p)
		}
	case "textDocument/didClose":
		var p lsp.DocumentParams
		if read(&p) {
			if path, ok := s.path(p.TextDocument.URI); ok {
				s.mu.Lock()
				delete(s.paths, p.TextDocument.URI)
				s.mu.Unlock()
				s.update("", s.snap.WithClosed(path))
			}
		}
	case "textDocument/didSave":
		paths := s.snap.Moved(s.roots)
		if !s.watches {
			paths = append(paths, s.snap.Stale(s.roots)...)
		}
		s.reload(paths)
	case "workspace/didRenameFiles", "workspace/didDeleteFiles":
		var p lsp.FilesParams
		if read(&p) {
			var paths []string
			for _, f := range p.Files {
				for _, uri := range []string{f.URI, f.OldURI, f.NewURI} {
					if path, ok := pathOf(uri); ok {
						paths = append(paths, path)
					}
				}
			}
			s.reload(paths)
		}
	case "workspace/didChangeWatchedFiles":
		var p lsp.WatchedFilesParams
		if read(&p) {
			var paths []string
			for _, c := range p.Changes {
				if path, ok := pathOf(c.URI); ok {
					paths = append(paths, path)
				}
			}
			s.reload(paths)
		}
	case "workspace/didChangeWorkspaceFolders":
		var p lsp.WorkspaceFoldersParams
		if read(&p) {
			roots := slices.Clone(s.roots)
			for _, f := range p.Event.Removed {
				if dir, ok := pathOf(f.URI); ok {
					roots = slices.DeleteFunc(roots, func(r string) bool { return r == dir })
				}
			}
			for _, f := range p.Event.Added {
				if dir, ok := pathOf(f.URI); ok && !slices.Contains(roots, dir) {
					roots = append(roots, dir)
				}
			}
			s.mu.Lock()
			s.roots = roots
			s.mu.Unlock()
			s.update("", s.snap) // what is a library and what has to be indexed may be other
		}
	}
}

// reload reads again what changed on the disk.
func (s *Server) reload(paths []string) {
	if len(paths) > 0 {
		s.update("", s.snap.WithDiskChanges(paths))
	}
}

// update makes snap the current state. Only the reading goroutine calls it, so s.snap
// can be read there without the lock.
func (s *Server) update(path string, snap *cache.Snapshot) {
	s.mu.Lock()
	s.snap = snap
	if path != "" {
		s.changed = path
	}
	s.calm.Broadcast()
	s.mu.Unlock()
	select {
	case s.kick <- struct{}{}:
	default: // the diagnostics goroutine will see this state anyway
	}
}

func (s *Server) change(p *lsp.DidChangeParams) {
	path, ok := s.path(p.TextDocument.URI)
	if !ok {
		return
	}
	f := s.snap.File(path)
	if f == nil || !f.Open {
		s.log.Printf("%s changed without being open", path)
		return
	}
	for _, c := range p.ContentChanges {
		from, to := 0, f.Len()
		if c.Range != nil {
			lines := f.Lines()
			from = lines.Offset(c.Range.Start.Line, c.Range.Start.Character)
			to = max(from, lines.Offset(c.Range.End.Line, c.Range.End.Character))
		}
		was := f
		if !s.guard("an edit", func() { f = was.Edited(from, to, c.Text) }) { // the text has to go on as in the editor
			f = was.Replaced(from, to, c.Text)
		}
	}
	if len(p.ContentChanges) == 0 { // only the version is new
		f = f.Edited(0, 0, "")
	}
	s.update(path, s.snap.WithEdited(f, p.TextDocument.Version))
}

// diagnose publishes the problems of the open files whenever the state changes. It
// begins with the file being edited, and starts over as soon as there is a newer
// state.
func (s *Server) diagnose(done <-chan struct{}) {
	for {
		select {
		case <-done:
			return
		case <-s.kick:
		}
		s.work(1)
		s.guard("diagnostics", s.diagnoseOnce)
		s.work(-1)
		s.rest()
	}
}

func (s *Server) work(more int) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.busy += more
	s.calm.Broadcast()
}

// rest lets prepare begin.
func (s *Server) rest() {
	select {
	case s.idle <- struct{}{}:
	default:
	}
}

// prepare reads the whole project when there is nothing else to do, for the questions
// about it. Whatever comes in the meantime goes first.
func (s *Server) prepare(done <-chan struct{}) {
	for {
		select {
		case <-done:
			return
		case <-s.idle:
		}
		s.mu.Lock()
		snap, roots := s.snap, s.roots
		s.mu.Unlock()
		s.guard("reading the project", func() {
			snap.Index(roots, func() bool { return s.quiet(snap.Shares) })
			for _, f := range snap.OpenFiles() {
				snap.WarmUsers(f.Path, roots, ide.Many, func() bool {
					return s.quiet(func(now *cache.Snapshot) bool { return now == snap })
				})
			}
		})
	}
}

// pause is how long prepare waits after a request, which another often follows.
const pause = 20 * time.Millisecond

// quiet waits until there is nothing else to do. It is false when what is being prepared is
// not useful for the present snapshot.
func (s *Server) quiet(useful func(now *cache.Snapshot) bool) bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	for useful(s.snap) && !s.over {
		if s.busy > 0 {
			s.calm.Wait()
			continue
		}
		left := pause - time.Since(s.asked)
		if left <= 0 {
			return true
		}
		s.mu.Unlock()
		time.Sleep(left)
		s.mu.Lock()
	}
	return false
}

func (s *Server) diagnoseOnce() {
	s.mu.Lock()
	snap, first, roots, opened := s.snap, s.changed, s.roots, s.opened
	s.opened = nil
	s.mu.Unlock()
	for _, path := range opened {
		if old, known := s.published[path]; known {
			old.closed = true
			s.published[path] = old
		}
	}
	open := slices.DeleteFunc(snap.OpenFiles(), func(f *cache.File) bool { return !cache.IsSource(f.Path) })
	for path := range s.published {
		if !slices.ContainsFunc(open, func(f *cache.File) bool { return f.Path == path }) {
			delete(s.published, path)
			s.publish(path, nil, nil)
		}
	}
	slices.SortStableFunc(open, func(a, b *cache.File) int {
		if (a.Path == first) == (b.Path == first) {
			return 0
		} else if a.Path == first {
			return -1
		}
		return 1
	})
	for _, f := range open {
		s.mu.Lock()
		current := s.snap == snap
		s.mu.Unlock()
		if !current {
			return
		}
		old, known := s.published[f.Path]
		foreign := library(snap.Config, roots, f.Path)
		told := known && !old.closed
		if told && f.Path != first && old.library == foreign && snap.Alike(old.snap, f.Path) {
			old.snap = snap // the other one can go
			s.published[f.Path] = old
			continue
		}
		if !known {
			s.wg.Go(func() { s.guard("loading what "+f.Path+" needs", func() { snap.Warm(f.Path) }) })
		}
		var diags []sema.Diag
		if s.guard("diagnostics of "+f.Path, func() { diags = ide.Diagnostics(snap, f.Path) }) && foreign {
			diags = slices.DeleteFunc(diags, func(d sema.Diag) bool { return d.Code != "syntax" })
		}
		s.published[f.Path] = report{file: f, diags: diags, snap: snap, library: foreign}
		if told && f.Path != first && (old.file == f || old.file.Version == f.Version && old.file.Text() == f.Text()) && slices.Equal(old.diags, diags) {
			continue
		}
		s.publish(f.Path, f, diags)
	}
	if len(open) == 0 {
		return
	}
	// The first completions should not wait for this, and the first answers are more
	// urgent.
	s.prepared.Do(func() {
		s.work(1)
		s.wg.Go(func() {
			defer s.work(-1)
			s.guard("preparing completions", func() {
				ide.Prepare(snap, open[0].Path, func(it *ide.Item) { piecesOf(it, s.opts.Placeholders) })
				for _, dir := range roots {
					snap.Modules(dir)
				}
			})
		})
	})
}

// library reports whether a file belongs to V or an installed module that is only
// being read.
func library(cfg project.Config, roots []string, path string) bool {
	if slices.ContainsFunc(roots, func(r string) bool { return project.Within(path, r) }) {
		return false
	}
	return cfg.VRoot != "" && project.Within(path, filepath.Join(cfg.VRoot, "vlib")) ||
		slices.ContainsFunc(cfg.VModules, func(d string) bool { return project.Within(path, d) })
}

func (s *Server) publish(path string, f *cache.File, diags []sema.Diag) {
	p := lsp.PublishDiagnosticsParams{URI: s.uri(path), Diagnostics: []lsp.Diagnostic{}}
	if f == nil {
		s.mu.Lock()
		if !slices.Contains(slices.Collect(maps.Values(s.paths)), path) { // it may be open again
			delete(s.uris, path)
		}
		s.mu.Unlock()
	} else {
		p.Version = &f.Version
	}
	for _, d := range diags {
		p.Diagnostics = append(p.Diagnostics, diagnostic(f, d))
	}
	if err := s.conn.Notify("textDocument/publishDiagnostics", p); err != nil {
		s.log.Printf("cannot publish diagnostics: %v", err)
	}
}

func diagnostic(f *cache.File, d sema.Diag) lsp.Diagnostic {
	out := lsp.Diagnostic{Range: rangeOf(f, d.Span), Severity: int(d.Severity), Code: d.Code, Source: "vlupus", Message: d.Msg}
	if strings.HasPrefix(d.Code, "unused") {
		out.Tags = []int{1} // shown faded
	} else if d.Code == "deprecated" {
		out.Tags = []int{2} // and this with a line through it
	}
	return out
}

func (s *Server) uri(path string) string {
	s.mu.Lock()
	defer s.mu.Unlock()
	if u, ok := s.uris[path]; ok {
		return u
	}
	return uriOf(path)
}

func rangeOf(f *cache.File, sp syntax.Span) lsp.Range {
	l := f.Lines()
	var r lsp.Range
	r.Start.Line, r.Start.Character = l.Position(sp.Pos())
	r.End.Line, r.End.Character = l.Position(sp.End())
	return r
}

func plural(n int, one string) string {
	if n == 1 {
		return "1 " + one
	}
	return strconv.Itoa(n) + " " + one + "s"
}

func where(l ide.Location) string {
	line, _ := l.File.Lines().Position(l.Span.Pos())
	return fmt.Sprintf("%s:%d", filepath.Base(l.File.Path), line+1)
}
