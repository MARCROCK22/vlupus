package server

import (
	"net/url"
	"path/filepath"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/project"
)

// pathOf returns the path of a file URI, false for other kinds of document.
func pathOf(uri string) (string, bool) {
	// Not url.Parse, which refuses hosts such as wsl%24.
	rest, ok := strings.CutPrefix(uri, "file:")
	if !ok {
		return "", false
	}
	if i := strings.IndexAny(rest, "?#"); i >= 0 {
		rest = rest[:i]
	}
	rest, err := url.PathUnescape(rest)
	if err != nil {
		return "", false
	}
	p, host := rest, ""
	if after, ok := strings.CutPrefix(rest, "//"); ok {
		i := strings.IndexByte(after, '/')
		if i < 0 {
			return "", false
		}
		host, p = after[:i], after[i:]
	}
	if p == "" {
		return "", false
	}
	if len(p) > 2 && p[0] == '/' && p[2] == ':' { // /C:/dir
		p = p[1:]
	}
	if host != "" && host != "localhost" {
		p = "//" + host + p
	}
	return project.OnDisk(filepath.FromSlash(p)), true
}

// path is pathOf for the documents of the session. It remembers those that are
// open, which almost every message is about.
func (s *Server) path(uri string) (string, bool) {
	s.mu.Lock()
	p, ok := s.paths[uri]
	s.mu.Unlock()
	if ok {
		return p, true
	}
	return pathOf(uri)
}

func uriOf(path string) string {
	p := filepath.ToSlash(path)
	if plain(p) {
		return "file://" + p
	}
	if host, ok := strings.CutPrefix(p, "//"); ok {
		name, rest, _ := strings.Cut(host, "/")
		return (&url.URL{Scheme: "file", Host: name, Path: "/" + rest}).String()
	}
	if !strings.HasPrefix(p, "/") {
		p = "/" + p
	}
	return (&url.URL{Scheme: "file", Path: p}).String()
}

// plain reports whether the URI of an absolute path is the path itself, which is what
// almost all have.
func plain(p string) bool {
	if len(p) < 2 || p[0] != '/' || p[1] == '/' {
		return false
	}
	for i := range len(p) {
		c := p[i]
		if !(c|0x20 >= 'a' && c|0x20 <= 'z' || c >= '0' && c <= '9' || c == '/' || c == '_' || c == '.' || c == '-') {
			return false
		}
	}
	return true
}
