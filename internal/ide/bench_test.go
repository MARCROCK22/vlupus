package ide_test

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"runtime/pprof"
	"testing"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
)

// BenchmarkFirstReferences measures the references of $QUESTIONS in $PROJECT/$FILE, each
// asked for once in a session whose project is indexed. A profile has them apart from what
// comes before with -tagfocus=references.
func BenchmarkFirstReferences(b *testing.B) {
	raw, err := os.ReadFile(os.Getenv("QUESTIONS"))
	if err != nil {
		b.Skip("QUESTIONS is not set")
	}
	var questions struct {
		Refs []struct {
			Name string
			Pos  struct{ Line, Character uint32 }
		}
	}
	if err := json.Unmarshal(raw, &questions); err != nil {
		b.Fatal(err)
	}
	root := project.Clean(os.Getenv("PROJECT"))
	roots, path := []string{root}, filepath.Join(root, filepath.FromSlash(os.Getenv("FILE")))
	base := cache.New(project.Detect(os.Getenv("VROOT"), root))
	base.Index(roots, func() bool { return true })
	src := base.File(path).Text()
	took := make([]time.Duration, len(questions.Refs))
	for b.Loop() {
		s := base.WithOpen(path, src, 1)
		ide.Diagnostics(s, path)
		ide.Prepare(s, path, func(*ide.Item) {})
		s.WarmUsers(path, roots, ide.Many, func() bool { return true })
		for i, q := range questions.Refs {
			off := s.File(path).Lines().Offset(q.Pos.Line, q.Pos.Character)
			pprof.Do(context.Background(), pprof.Labels("asked", "references"), func(ctx context.Context) {
				start := time.Now()
				ide.References(ctx, s, roots, path, off)
				took[i] += time.Since(start)
			})
		}
	}
	for i, d := range took {
		b.ReportMetric(float64(d.Microseconds())/float64(b.N), fmt.Sprintf("us/%d", i+1))
	}
}
