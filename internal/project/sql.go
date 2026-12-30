package project

import (
	"os"
	"path/filepath"
	"strings"
	"sync"
	"time"
)

// sqlRead is what a file of V said when it was read.
type sqlRead struct {
	at            time.Time // when it changed
	silent, later bool
}

var sqlReads sync.Map // path -> sqlRead

// SQL tells what the V that is installed does with a block of `sql` that it does not understand.
// silent is that it leaves it out without a word, and later that it understands more than V 0.5.3:
// queries inside of others, groups and unions.
func (c Config) SQL() (silent, later bool) {
	path := filepath.Join(c.VRoot, "vlib", "v", "transform", "orm.v")
	st, err := os.Stat(path)
	if c.VRoot == "" || err != nil {
		return false, false
	}
	if v, ok := sqlReads.Load(path); ok && v.(sqlRead).at.Equal(st.ModTime()) {
		return v.(sqlRead).silent, v.(sqlRead).later
	}
	b, _ := os.ReadFile(path)
	text := string(b)
	r := sqlRead{st.ModTime(), strings.Contains(text, "return t.sql_fallback_value("), strings.Contains(text, "try_full_sql")}
	sqlReads.Store(path, r)
	return r.silent, r.later
}
