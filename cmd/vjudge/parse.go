package main

import (
	"os"

	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// parse checks that there are no syntax errors in code that V accepts.
func init() {
	tracks["parse"] = func(c *corpus, r *report) error {
		c.each(func(path string) {
			src, err := os.ReadFile(path)
			if err != nil {
				r.bad("unreadable", c.rel(path), "%v", err)
				return
			}
			f := syntax.Parse(string(src))
			for _, e := range f.Errors() {
				r.bad(e.Msg, place(c, path, text.NewLines(string(src)), int(e.Pos)), "")
			}
			if len(f.Errors()) == 0 {
				r.ok("files", 1)
			}
		})
		return nil
	}
}
