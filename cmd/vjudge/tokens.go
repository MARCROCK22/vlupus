package main

import (
	"bytes"
	"context"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"time"
	"unicode/utf16"
	"unicode/utf8"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
	"github.com/MARCROCK22/vlupus/internal/text"
)

// tokens compares the tokens of each file with those of the scanner of V, looks at how
// the tree and the positions of the protocol fit in them, and compares the errors with
// those of the parser of V, also in the files that V has to test its own errors.
func init() {
	tracks["tokens"] = func(c *corpus, r *report) error {
		fixtures, err := open(c.root, c.shard, ".vv")
		if err != nil {
			return err
		}
		fmt.Printf("%d of %d fixtures\n", len(fixtures.files), len(fixtures.all))
		snap := cache.New(project.Detect("", c.root))
		for _, c := range []*corpus{c, fixtures} {
			c.each(func(path string) {
				if j := newJudged(c, r, path); j != nil {
					j.tokens()
					j.lines()
					j.tree()
					j.errors(snap)
				}
			})
		}
		return nil
	}
}

// tok is a token, or a part of a string with something interpolated.
type tok struct {
	pos, end int
	kind     string // as V writes it
	nl       bool   // on another line than the one before; in V, if a statement ends between them
}

// judged is a file and what V says about it.
type judged struct {
	*report
	c        *corpus
	path     string
	src      string
	at       *text.Lines
	file     *syntax.File
	strings  map[int32]*syntax.StringLit
	v        []tok          // without the ; that V adds
	broken   int            // where the scanner of V finds the first error
	rejected map[int]string // what the parser of V says, by line
}

func (j *judged) place(off int) string { return place(j.c, j.path, j.at, off) }

func newJudged(c *corpus, r *report, path string) *judged {
	src, err := os.ReadFile(path)
	if err != nil {
		r.bad("unreadable", c.rel(path), "%v", err)
		return nil
	}
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	out, err := exec.CommandContext(ctx, os.Getenv("VTOKENS"), path).Output()
	j := &judged{report: r, c: c, path: path, src: string(src), at: text.NewLines(string(src)),
		file: syntax.Parse(string(src)), broken: len(src) + 1, rejected: map[int]string{}}
	if !bytes.HasSuffix(out, []byte("\n.\n")) && string(out) != ".\n" {
		r.bad("the parser of V does not come back", c.rel(path), "%v", err)
		j.rejected = nil
	}
	nl := false
	for line := range strings.Lines(string(out)) {
		where, rest, _ := strings.Cut(strings.TrimSuffix(line, "\n"), " ")
		number, what, _ := strings.Cut(rest, " ")
		n, _ := strconv.Atoi(number)
		switch where {
		case ".":
		case "?":
			j.broken = n
		case "!":
			if j.rejected != nil && j.rejected[n] == "" {
				j.rejected[n] = what
			}
		default:
			pos, err := strconv.Atoi(where)
			if err != nil {
				r.bad("unreadable", c.rel(path), "%s", line)
				return nil
			}
			if what == ";" && n == 0 {
				nl = true
				continue
			}
			t := tok{pos, pos + n, what, nl && what != "comment"}
			nl = nl && what == "comment"
			switch {
			case what == "char" && src[pos] != '`': // c'text' without the c
				t.pos, t.kind = pos-1, "string"
			case what == "comment" && src[pos+1] == '/':
				t.end = pos + len(strings.TrimSuffix(j.src[pos:t.end], "\r"))
			}
			j.v = append(j.v, t)
		}
	}
	j.strings = map[int32]*syntax.StringLit{}
	for _, d := range j.file.Decls {
		syntax.Walk(d, func(n syntax.Node) bool {
			if s, ok := n.(*syntax.StringLit); ok {
				j.strings[s.P] = s
			}
			return true
		})
	}
	return j
}

// ours lists the tokens of vlupus between two places as V does.
func (j *judged) ours(from, to int) (out []tok) {
	toks, comments, _ := syntax.Tokens(j.src, from, to)
	for _, t := range toks {
		for len(comments) > 0 && comments[0].Pos < t.Pos {
			out = append(out, tok{int(comments[0].Pos), int(comments[0].End), "comment", false})
			comments = comments[1:]
		}
		pos, end := int(t.Pos), int(t.End)
		if t.Kind != syntax.String {
			out = append(out, tok{pos, end, t.Kind.String(), t.NL})
			continue
		}
		piece, nl, n := pos, t.NL, 0
		syntax.Interpolations(j.src[pos:end], func(from, to int) {
			from, to = pos+from, pos+to
			out = append(out, tok{piece, from - 2, "string", nl}, tok{from - 2, from - 1, "${", false}, tok{from - 1, from, "{", false})
			out = append(out, j.interpolated(j.strings[t.Pos], n, from, to)...)
			out = append(out, tok{to, to + 1, "}", false})
			piece, nl, n = to+1, false, n+1
		})
		out = append(out, tok{piece, end, "string", nl})
	}
	for _, c := range comments {
		out = append(out, tok{int(c.Pos), int(c.End), "comment", false})
	}
	return out
}

// interpolated lists what is inside of the nth ${ } of a string. The parser knows where a
// format begins; it does not read a string that is, say, in assembly.
func (j *judged) interpolated(s *syntax.StringLit, n, from, to int) []tok {
	list := j.ours(from, to)
	if len(list) > 0 {
		list[0].nl = false
	}
	depth := 0
	for i, t := range list {
		switch t.kind {
		case "(", "[", "{", "#[", "@[":
			depth++
		case ")", "]", "}":
			depth--
		case ":":
			if s != nil && n < len(s.Parts) && t.pos >= s.Parts[n].End() || s == nil && depth == 0 {
				return append(list[:i:i], t, tok{t.end, to, "format", false})
			}
		}
	}
	return list
}

// tokens compares the tokens one by one, until V finds something wrong in the text.
func (j *judged) tokens() {
	ours, v := j.ours(0, len(j.src)), j.v
	if len(v) > 0 && v[0].kind == "#" && strings.HasPrefix(j.src[v[0].pos:], "#!") {
		j.ok("first line that is for the shell", 1)
		v = v[1:]
	}
	var last tok // that is not a comment
	end := 0
	nl := true // a line begins after last
	seen := map[string]int{}
	for len(ours) > 0 || len(v) > 0 {
		a, b := tok{pos: len(j.src) + 1}, tok{pos: len(j.src) + 1}
		if len(ours) > 0 {
			a = ours[0]
		}
		if len(v) > 0 {
			b = v[0]
		}
		if min(a.pos, b.pos) >= j.broken {
			j.ok("not judged: tokens after something that the scanner of V does not understand", len(v))
			break
		}
		switch {
		case a.pos < b.pos:
			j.bad("a token that V does not have: "+a.kind, j.place(a.pos), "%.60q", j.src[a.pos:a.end])
			ours = ours[1:]
			continue
		case b.pos < a.pos:
			j.bad("a token that only V has: "+b.kind, j.place(b.pos), "%.60q", j.src[b.pos:b.end])
			v = v[1:]
			continue
		case a.end != b.end:
			j.bad("another end: "+a.kind+", in V "+b.kind, j.place(a.pos), "%.60q, in V %.60q", j.src[a.pos:a.end], j.src[b.pos:b.end])
		case !alike(a.kind, b.kind, last.kind):
			j.bad("another kind: "+a.kind+", in V "+b.kind, j.place(a.pos), "%.60q", j.src[a.pos:a.end])
		default:
			seen[b.kind]++
		}
		nl = nl || strings.Contains(j.src[min(end, a.pos):a.pos], "\n")
		end = a.end
		if a.kind != "comment" {
			if b.nl && !a.nl || a.nl && !nl {
				j.bad("another end of a line", j.place(a.pos), "before %.60q", j.src[a.pos:a.end])
			}
			last, nl = a, false
		}
		ours, v = ours[1:], v[1:]
	}
	words := 0
	for _, k := range slices.Collect(maps.Keys(seen)) {
		switch k {
		case "name", "number", "string", "char", "comment", "format", "${", "lifetime", "#":
			j.ok("token: "+k, seen[k])
		default:
			words += seen[k]
		}
	}
	j.ok("token: keyword or sign", words)
}

// alike tells if a token is the same for V. before is the token before it.
func alike(ours, v, before string) bool {
	switch v {
	case "char":
		return ours == "rune"
	case ours:
		return true
	}
	// The scanner of V leaves to its parser that a keyword after a dot is a name.
	return ours == "name" && before == "." && slices.Contains(syntax.Keywords(), v)
}

// lines converts where each token begins and ends to a position of the protocol and
// back. The columns are counted here with the package of Go for UTF-16.
func (j *judged) lines() {
	var offs []int
	for _, t := range j.v {
		offs = append(offs, t.pos, t.end)
	}
	slices.Sort(offs)
	offs = slices.Compact(offs)
	cursor := j.at.Cursor()
	line, col, at := uint32(0), uint32(0), 0
	right := 0
	for _, off := range offs {
		for at < off {
			r, n := utf8.DecodeRuneInString(j.src[at:])
			at += n
			if col += uint32(utf16.RuneLen(r)); r == '\n' {
				line, col = line+1, 0
			}
		}
		l, c := j.at.Position(off)
		l2, c2 := cursor.Position(off)
		switch back := j.at.Offset(line, col); {
		case l != line || c != col || l2 != line || c2 != col:
			j.bad("another position", j.place(off), "%d:%d and %d:%d, not %d:%d", l, c, l2, c2, line, col)
		case back != off:
			j.bad("a position that comes back to another place", j.place(off), "%d, not %d", back, off)
		default:
			right++
		}
	}
	j.ok("position to UTF-16 and back", right)
}

var (
	outLine   = regexp.MustCompile(`(?m)^[^ ]*:(\d+):\d+: error: `)
	different = regexp.MustCompile("`[^`]*`|\"[^\"]*\"|'[^']*'|[0-9]+")
)

// errors compares the errors of the syntax with those of V.
func (j *judged) errors(snap *cache.Snapshot) {
	line := func(off int) int { l, _ := j.at.Position(off); return int(l) + 1 }
	ours := map[int]string{}
	missing := map[int]bool{} // where V would find that something is missing before
	for _, e := range j.file.Errors() {
		at := line(int(e.Pos))
		if ours[at] == "" {
			ours[at] = e.Msg
		}
		next := len(j.src)
		for _, t := range j.v {
			if t.pos >= int(e.End) && t.kind != "comment" {
				next = t.pos
				break
			}
		}
		for l := line(int(e.End)); l < line(next); l++ {
			missing[l+1] = true
		}
	}
	where := func(line int) string { return fmt.Sprintf("%s:%d", j.c.rel(j.path), line) }
	if j.rejected == nil {
		return
	}
	if len(j.rejected) == 0 {
		// Some of what the checker of V says is about the syntax.
		expected, _ := os.ReadFile(strings.TrimSuffix(j.path, ".vv") + ".out")
		said := map[int]bool{}
		for _, m := range outLine.FindAllStringSubmatch(string(expected), -1) {
			n, _ := strconv.Atoi(m[1])
			said[n] = true
		}
		for line, msg := range ours {
			if said[line] || missing[line+1] && said[line+1] {
				j.ok("error where the checker of V has one", 1)
			} else {
				j.bad("an error in what the parser of V takes: "+different.ReplaceAllString(msg, "_"), where(line), "%s", msg)
			}
		}
		if len(ours) == 0 {
			j.ok("file without errors, as in V", 1)
		}
		return
	}
	checked := map[int]bool{}
	for _, d := range snap.Problems(j.path) {
		if d.Severity == sema.Error {
			checked[line(d.Span.Pos())] = true
		}
	}
	for line, msg := range j.rejected {
		switch {
		case ours[line] != "":
			j.ok("error in the line where the parser of V has one", 1)
		case missing[line]:
			j.ok("error at the end of the last line before the one where the parser of V has it", 1)
		case checked[line]:
			j.ok("error of the checker in the line where the parser of V has one", 1)
		default:
			j.bad("no error, in V: "+different.ReplaceAllString(msg, "_"), where(line), "%s", msg)
		}
	}
	first := slices.Min(slices.Collect(maps.Keys(j.rejected)))
	for line, msg := range ours {
		if j.rejected[line] == "" {
			if line < first && !missing[first] {
				j.bad("an error before the first of V", where(line), "%s; in V %d: %s", msg, first, j.rejected[first])
			} else {
				j.ok("not judged: error after the first of V, in another line", 1)
			}
		}
	}
}
