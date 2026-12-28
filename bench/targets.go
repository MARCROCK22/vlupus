package main

import (
	"io/fs"
	"math/rand"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
)

// blank replaces comments and strings by spaces, so that what is left is code.
func blank(s string) string {
	b := []byte(s)
	for i := 0; i < len(b); {
		switch c := b[i]; {
		case c == '/' && i+1 < len(b) && b[i+1] == '/':
			for i < len(b) && b[i] != '\n' {
				b[i] = ' '
				i++
			}
		case c == '/' && i+1 < len(b) && b[i+1] == '*':
			depth := 0
			for i < len(b) {
				if i+1 < len(b) && b[i] == '/' && b[i+1] == '*' {
					depth++
					b[i], b[i+1] = ' ', ' '
					i += 2
				} else if i+1 < len(b) && b[i] == '*' && b[i+1] == '/' {
					depth--
					b[i], b[i+1] = ' ', ' '
					i += 2
					if depth == 0 {
						break
					}
				} else {
					if b[i] != '\n' {
						b[i] = ' '
					}
					i++
				}
			}
		case c == '\'' || c == '"' || c == '`':
			raw := i > 0 && b[i-1] == 'r' && c != '`'
			i++
			for i < len(b) && b[i] != c {
				if b[i] == '\\' && !raw && i+1 < len(b) {
					b[i] = ' '
					i++
				}
				if b[i] != '\n' {
					b[i] = ' '
				}
				i++
			}
			i++
		default:
			i++
		}
	}
	return string(b)
}

type Target struct {
	Name   string
	Pos    Pos    // of the use
	Method bool   // after a dot
	Def    string // file, from the root of its tree
	Line   int
}
type Ref struct {
	Name string
	Pos  Pos
	Uses []string // file:line, 0-based
}
type Targets struct {
	Root, File string
	Targets    []Target
	Refs       []Ref
	Insert     int      // a line in the body of a function
	Valid      []string // files to open without changes
	Symbol     string   // the first function of the file
}

var (
	fnDef = regexp.MustCompile(`(?m)^(?:pub )?fn (?:\((?:mut |shared )?\w+ [&\w.\[\]]+\) )?([a-z_]\w*) ?[(\[]`)
	field = regexp.MustCompile(`(?m)^\t(\w+) +[\w&?!\[\]]`)
	iface = regexp.MustCompile(`(?m)^\t(\w+)\(.*\) ?[\w!?&\[\]]*$`)
)

var starts = map[string][]int{} // of the lines of a text

func position(s string, off int) Pos {
	at := starts[s]
	if at == nil {
		at = []int{0}
		for i := range len(s) {
			if s[i] == '\n' {
				at = append(at, i+1)
			}
		}
		starts[s] = at
	}
	l := sort.SearchInts(at, off+1) - 1
	return Pos{l, off - at[l]}
}

type source struct{ path, name, rel, raw, code string } // rel is name in lower case

func load(root string) (out []source) {
	filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		if d.IsDir() && (d.Name() == ".git" || d.Name() == "testdata") {
			return filepath.SkipDir
		}
		if strings.HasSuffix(p, ".v") {
			b, _ := os.ReadFile(p)
			rel, _ := filepath.Rel(root, p)
			raw := strings.ReplaceAll(string(b), "\r\n", "\n")
			out = append(out, source{p, filepath.ToSlash(rel), strings.ToLower(filepath.ToSlash(rel)), raw, blank(raw)})
		}
		return nil
	})
	return
}

// makeTargets chooses the questions by reading the code: only names that are defined once in
// everything that the project can see, so that there is one right answer.
func makeTargets(root, file, vlib string, validPrefix string) Targets {
	all := load(root)
	own := len(all)
	if vlib != "" {
		all = append(all, load(vlib)...)
	}
	type def struct {
		file string
		line int
	}
	defs := map[string][]def{}
	other := map[string]bool{}
	for _, f := range all {
		for _, m := range fnDef.FindAllStringSubmatchIndex(f.code, -1) {
			n := f.code[m[2]:m[3]]
			defs[n] = append(defs[n], def{f.rel, position(f.code, m[2]).Line})
		}
		for _, re := range []*regexp.Regexp{field, iface} {
			for _, m := range re.FindAllStringSubmatch(f.code, -1) {
				other[m[1]] = true
			}
		}
	}
	t := Targets{Root: root, File: file}
	var main source
	for _, f := range all[:own] {
		if f.rel == strings.ToLower(file) {
			main = f
		}
	}
	call := regexp.MustCompile(`(\.?)\b([a-z_]\w{3,})\(`)
	seen := map[string]bool{}
	lines := strings.Split(main.code, "\n")
	for _, m := range call.FindAllStringSubmatchIndex(main.code, -1) {
		n := main.code[m[4]:m[5]]
		p := position(main.code, m[4])
		line := lines[p.Line]
		if strings.IndexFunc(main.raw[m[4]-p.Char:m[4]], func(r rune) bool { return r > 127 }) >= 0 || len(defs[n]) != 1 || other[n] || seen[n] || strings.HasPrefix(strings.TrimPrefix(line, "pub "), "fn ") || strings.ContainsAny(main.raw[m[4]-p.Char:m[4]], "$'\"`") {
			continue
		}
		seen[n] = true
		t.Targets = append(t.Targets, Target{n, p, m[2] != m[3], defs[n][0].file, defs[n][0].line})
	}
	r := rand.New(rand.NewSource(7))
	r.Shuffle(len(t.Targets), func(i, j int) { t.Targets[i], t.Targets[j] = t.Targets[j], t.Targets[i] })
	if len(t.Targets) > 40 {
		t.Targets = t.Targets[:40]
	}
	for _, x := range t.Targets {
		if len(t.Refs) == 8 {
			break
		}
		word := regexp.MustCompile(`\b` + x.Name + `\b`)
		ref := Ref{Name: x.Name, Pos: x.Pos}
		inOwn := false
		for i, f := range all[:own] {
			_ = i
			inOwn = inOwn || f.rel == x.Def
			if !strings.Contains(f.code, x.Name) {
				continue
			}
			last := -1
			for _, m := range word.FindAllStringIndex(f.code, -1) {
				if l := position(f.code, m[0]).Line; l != last && (f.rel != x.Def || l != x.Line) { // not the declaration
					ref.Uses = append(ref.Uses, f.rel+":"+itoa(l))
					last = l
				}
			}
		}
		if inOwn && len(ref.Uses) >= 2 && len(ref.Uses) <= 80 {
			t.Refs = append(t.Refs, ref)
		}
	}
	for _, m := range fnDef.FindAllStringSubmatchIndex(main.code, -1) {
		if t.Symbol == "" {
			t.Symbol = main.code[m[2]:m[3]]
		}
		l := position(main.code, m[0]).Line
		head := lines[l]
		if name := main.code[m[2]:m[3]]; l > strings.Count(main.code, "\n")/2 && strings.Contains(head, name+"(") && !strings.Contains(strings.SplitN(head, name+"(", 2)[0], "[") && strings.HasSuffix(head, "{") {
			for !strings.HasSuffix(lines[l], "{") {
				l++
			}
			t.Insert = l + 1
			break
		}
	}
	var valid []string
	for _, f := range all[:own] {
		b := filepath.Base(f.rel)
		if strings.HasPrefix(f.rel, validPrefix) && !strings.Contains(strings.TrimSuffix(b, "_test.v"), "_") && !strings.HasSuffix(b, ".c.v") && f.rel != main.rel && len(f.raw) > 1500 && !strings.Contains(f.rel, "/tests/") {
			valid = append(valid, f.name)
		}
	}
	sort.Strings(valid)
	r.Shuffle(len(valid), func(i, j int) { valid[i], valid[j] = valid[j], valid[i] })
	t.Valid = valid[:min(len(valid), 15)]
	return t
}
