package server

import (
	"encoding/json"
	"net/url"
	"slices"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

func TestSymbolList(t *testing.T) {
	list := []cache.Found{
		{Path: "/a/b.v", Module: "main", Decl: cache.Decl{Name: "Foo.bar", Kind: sema.MethodObj, Line: 1, Col: 2, EndLine: 3, EndCol: 4}},
		{Path: "/a b/\u00f1.v", Decl: cache.Decl{Name: "[]map[string]\"<\\\t\u00f1\xff", Kind: sema.ConstObj}},
	}
	for n := range len(list) + 1 {
		want := []lsp.SymbolInformation{}
		for _, f := range list[:n] {
			var at lsp.Range
			at.Start.Line, at.Start.Character, at.End.Line, at.End.Character = f.Line, f.Col, f.EndLine, f.EndCol
			want = append(want, lsp.SymbolInformation{Name: f.Name, Kind: int(ide.KindOf(f)), Location: lsp.Location{URI: uriOf(f.Path), Range: at}, ContainerName: f.Module})
		}
		text, err := json.Marshal(want)
		if err != nil {
			t.Fatal(err)
		}
		json.Unmarshal(text, &want) // which replaces what is not UTF-8
		var got []lsp.SymbolInformation
		if err := json.Unmarshal(symbolList(list[:n], uriOf), &got); err != nil {
			t.Fatal(err)
		}
		if got == nil || !slices.Equal(got, want) {
			t.Errorf("got %v, want %v", got, want)
		}
	}
}

func TestPlainURIs(t *testing.T) {
	for _, path := range []string{"/home/me/a_b-c.d/X1.v", "/a b.v", "/a%b.v", "/\u00f1.v", "/a~+$&=:@.v", "/", "/a//b.v"} {
		if got, want := uriOf(path), (&url.URL{Scheme: "file", Path: path}).String(); got != want {
			t.Errorf("got %s, want %s", got, want)
		}
	}
}
