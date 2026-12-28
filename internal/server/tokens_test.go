package server

import (
	"encoding/json"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/text"
	"github.com/MARCROCK22/vlupus/internal/vtest"
)

// plainTokens converts tokens one by one.
func plainTokens(src string, list []ide.Token) []uint32 {
	lines := text.NewLines(src)
	data := []uint32{}
	var line, col uint32
	for _, t := range list {
		l, c := lines.Position(t.Span.Pos())
		last, end := lines.Position(t.Span.End())
		if last != l {
			continue
		}
		if l != line {
			col = 0
		}
		data = append(data, l-line, c-col, end-c, uint32(t.Type), uint32(t.Mods))
		line, col = l, c
	}
	return data
}

// TestTokensJSON edits files, and checks what is written of what was kept.
func TestTokensJSON(t *testing.T) {
	dir := vtest.Write(t, demo)
	files := []string{filepath.Join(dir, "main.v"), filepath.Join(dir, "shapes", "shapes.v")}
	if root := os.Getenv("VROOT"); root != "" {
		more, _ := filepath.Glob(filepath.Join(root, "vlib", "strings", "*.v"))
		files = append(files, more...)
	}
	r := rand.New(rand.NewPCG(5, 6))
	pieces := []string{"", "\n", "x", "\tprintln('é𝕍')\n", "\ta := 1\n\tprintln(a)\n", "/* 𝕍 */", "\nfn other() int { return 1 }\n"}
	apart := 0
	for _, path := range files {
		s := cache.New(vtest.Config())
		src := s.File(path).Text()
		for i := range 60 {
			if i%6 == 0 { // the code is broken by now
				s = s.WithOpen(path, src, 1)
			}
			f := s.File(path)
			for range 2 { // it is made, and then it was kept
				var got lsp.SemanticTokens
				raw := appendTokens(nil, s, f)
				if err := json.Unmarshal(raw, &got); err != nil {
					t.Fatalf("%v in %s", err, raw)
				}
				if want := plainTokens(f.Text(), ide.Tokens(s, path)); !slices.Equal(got.Data, want) {
					t.Fatalf("%s after %d edits: got %v\nwant %v\nfor %s", path, i, got.Data, want, f.Text())
				}
			}
			if _, moved := f.Base(); moved != nil {
				apart++
			}
			var bodies []syntax.Span
			for _, d := range syntax.Parse(f.Text()).Decls {
				if d, ok := d.(*syntax.FnDecl); ok && d.Body != nil && d.Body.RBrace > 0 {
					bodies = append(bodies, syntax.Span{P: d.Body.P + 1, E: d.Body.RBrace})
				}
			}
			if len(bodies) == 0 {
				break
			}
			body := bodies[r.IntN(len(bodies))]
			at := int(body.P) + r.IntN(int(body.E-body.P)+1)
			to := min(int(body.E), at+r.IntN(8)*r.IntN(2))
			s = s.WithEdited(f.Edited(at, to, pieces[r.IntN(len(pieces))]), 2)
		}
	}
	if apart < 30 {
		t.Errorf("only %d edits stayed inside of a function", apart)
	}
}
