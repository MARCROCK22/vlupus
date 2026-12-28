package main

import (
	"maps"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// symbols-uses checks the color of each name, the others that are highlighted with it and
// the type shown next to each variable against the declaration and the type that V gives.
func init() {
	tracks["symbols-uses"] = func(c *corpus, r *report) error {
		mine, known := map[string]bool{}, map[string]bool{}
		for _, p := range c.files {
			mine[c.rel(p)] = true
		}
		for _, p := range c.all {
			known[c.rel(p)] = true
		}
		all, err := answers(func(path string) bool { return mine[path] })
		if err != nil {
			return err
		}
		paths := maps.Clone(mine) // and those of what they use
		for _, list := range all {
			for _, a := range list {
				if known[a.def] {
					paths[a.def] = true
				}
			}
		}
		var list []string
		for p := range paths {
			list = append(list, filepath.Join(c.root, p))
		}
		files, err := listing(list)
		if err != nil {
			return err
		}
		names, err := listing(list, "names")
		if err != nil {
			return err
		}
		j := &uses{judge: judge{c: c, r: r, files: files}, kinds: map[string]map[int]string{}, snap: cache.New(project.Detect("", c.root))}
		for p, f := range files {
			f.names = names[p].names
			j.kinds[c.rel(p)] = f.declared()
		}
		flags, err := flagsOf()
		if err != nil {
			return err
		}
		if j.s, err = newSession(c.root, map[string]any{"inlayHints": true}); err != nil {
			return err
		}
		c.each(func(path string) {
			if list, ok := all[c.rel(path)]; ok {
				j := *j
				j.apart = others(flags[c.rel(path)], j.snap.Config.Target.For(filepath.Base(path)))
				j.file(files[path], list)
			} else {
				r.skip("in a file that V does not check", len(files[path].names))
			}
		})
		return nil
	}
}

type uses struct {
	judge
	s     *session
	snap  *cache.Snapshot
	kinds map[string]map[int]string // what each file declares, by where it is
}

// declares is what names of the same thing have in common.
type declares struct {
	path string
	at   int
	name string // as `a` and `b` in list.sort(a < b) come from the same place
}

func (j *uses) file(f *listed, list []answer) {
	path := j.c.rel(f.path)
	painted := j.painted(j.s, f)
	tree := syntax.Parse(f.src)
	same := map[declares][]int{}
	of := map[int]declares{} // of each name
	hovers := map[int]string{}
	right := 0
	for i, a := range list {
		hovers[a.off] = a.hover
		at := f.position(a.off)
		if a.def == "" {
			j.r.skip("V does not know what declares it: "+within(tree, a.off), 1)
			continue
		}
		if _, ok := painted[at]; !ok && (a.name == "map" || slices.Contains(sema.BasicNames(), a.name)) {
			j.r.skip("without a color: types of the language, C and JS", 1)
			continue
		}
		d := declares{a.def, a.at, a.name}
		want, mods := "", 0
		from := j.files[filepath.Join(j.c.root, a.def)]
		kind := j.kinds[a.def][a.at]
		named := kind != "" && from.text(from.one(a.at)) == a.name
		if i+1 < len(list) && list[i+1].def == a.def && list[i+1].at == a.at && list[i+1].name != a.name && f.src[a.off+len(a.name):list[i+1].off] == "." { // V tells of the member that follows
			if a.name == "C" || a.name == "JS" {
				j.r.skip("without a color: types of the language, C and JS", 1)
				continue
			}
			want, d.name = "namespace", ""
		} else if l := ide.Definition(j.snap, f.path, a.off); len(l) == 0 || j.c.rel(l[0].File.Path) != a.def || l[0].Span.Pos() != a.at {
			j.r.skip("declared in another place for V: names tells who is right", 1)
			continue
		} else if named {
			want, mods = colorOf[kind], modifiers(kind)&^declaration
			if d.path == path && d.at == a.off {
				mods |= declaration
			}
			if inLibrary(a.def) && !local(kind) {
				mods |= library
			}
		} else if slices.Contains([]string{"it", "a", "b", "err", "index"}, a.name) {
			want = "variable"
		} else {
			j.bad("uses: leads to what has another name in "+within(tree, a.off), j.at(f, at), "%s: %s:%d", a.name, a.def, a.at)
			continue
		}
		if d.name != "" {
			same[d] = append(same[d], a.off)
			of[a.off] = d
		}
		switch x, ok := painted[at]; {
		case !ok:
			j.bad("colors: none for a "+want+" in "+within(tree, a.off), j.at(f, at), "%s", a.name)
		case ide.TokenTypes[x.kind] != want:
			j.bad("colors: "+ide.TokenTypes[x.kind]+" for a "+want+" in "+within(tree, a.off), j.at(f, at), "%s: %s:%d", a.name, a.def, a.at)
		case x.mods != mods:
			j.bad("colors: other modifiers for a "+want, j.at(f, at), "%s: %b, not %b", a.name, x.mods, mods)
		default:
			right++
		}
	}
	j.r.ok("semanticTokens: names as what V says that they are", right)
	j.highlights(f, tree, same, of)
	j.hints(f, hovers)
}

// highlights asks for the others at each name.
func (j *uses) highlights(f *listed, tree *syntax.File, same map[declares][]int, of map[int]declares) {
	path := j.c.rel(f.path)
	right, more := 0, map[int]bool{}
	for d, want := range same {
		if j.kinds[path][d.at] != "" && d.path == path && !slices.Contains(want, d.at) {
			want = append(want, d.at)
			slices.Sort(want)
		}
		for _, off := range want {
			got := map[int]bool{}
			for _, r := range ide.Highlight(j.snap, f.path, off) {
				got[r.Span.Pos()] = r.Def
			}
			where := j.at(f, f.position(off))
			ok := true
			for _, w := range want {
				def, found := got[w]
				delete(got, w)
				if ok = ok && found; !found {
					j.bad("highlights: none for one in "+within(tree, w), where, "%s: %d", d.name, w)
				} else if def != (d.path == path && d.at == w) {
					group := "highlights: declares it or not"
					if j.embeds(d) {
						group = "highlights: a struct and what embeds it"
					}
					j.bad(group, where, "%s: %d", d.name, w)
				}
			}
			for g := range got {
				if x, known := of[g]; known {
					ok = false
					group := "highlights: one of something else in " + within(tree, g)
					if x.name == d.name && (j.embeds(d) || j.embeds(x)) {
						group = "highlights: a struct and what embeds it"
					}
					j.bad(group, where, "%s: %d is of %s:%d", d.name, g, x.path, x.at)
				} else {
					more[g] = true
				}
			}
			if ok {
				right++
			}
		}
	}
	j.r.ok("documentHighlight: names", right)
	j.highlighted(f, same)
	j.r.skip("highlighted, and V does not know what declares it", len(more))
}

func (j *uses) embeds(d declares) bool { return j.kinds[d.path][d.at] == "embed" }

// highlighted asks the server about the name that a file uses most, for the places that it
// counts as the protocol does.
func (j *uses) highlighted(f *listed, same map[declares][]int) {
	off, most := 0, 0
	for _, list := range same {
		if len(list) > most || len(list) == most && list[0] < off {
			off, most = list[0], len(list)
		}
	}
	if most == 0 {
		return
	}
	var want, got []lsp.Range
	for _, r := range ide.Highlight(j.snap, f.path, off) {
		want = append(want, f.rangeOf(span{r.Span.Pos(), r.Span.End()}))
	}
	var list []lsp.DocumentHighlight
	at := f.position(off)
	err := j.s.ask("textDocument/documentHighlight", lsp.TextDocumentPositionParams{TextDocument: lsp.TextDocumentIdentifier{URI: uriOf(f.path)}, Position: at}, &list)
	for _, h := range list {
		got = append(got, h.Range)
	}
	if err != nil || !slices.Equal(got, want) {
		j.bad("highlights: the server tells other places", j.at(f, at), "%v: %v, not %v", err, got, want)
	} else {
		j.r.ok("documentHighlight: files asked to the server", 1)
	}
}

var (
	lengths = regexp.MustCompile(`\[[^\[\]]+\]`)
	ranged  = regexp.MustCompile(`^ in [^\n{]*[^.]\.\.[^.]`)
	inner   = regexp.MustCompile(`@local@\w+`)
	named   = regexp.MustCompile(`([(,] ?(?:mut )?)(\w+) ([\w\[&?!(.])`)
	module  = regexp.MustCompile(`\b[a-z_]\w*\.`)
	unnamed = regexp.MustCompile(`\b(\w+\.)*Anon(Struct|Union)_\w+`)
	simpler = strings.NewReplacer("fn(", "fn (", "!void", "!", "?void", "?", "mut ?&", "mut ?", "byteptr", "&u8", "charptr", "&char")
)

// plainType writes a type without what V and vlupus only write in another way: the names of
// the parameters of a function, what returns nothing, where a local type is, and one that has
// no name.
func plainType(t string) string {
	t = unnamed.ReplaceAllStringFunc(t, func(s string) string {
		if strings.Contains(s, "AnonUnion_") {
			return "union"
		}
		return "struct"
	})
	t = named.ReplaceAllStringFunc(simpler.Replace(inner.ReplaceAllString(t, "")), func(s string) string {
		m := named.FindStringSubmatch(s)
		if m[2] == "mut" || m[2] == "chan" || m[2] == "thread" || m[2] == "fn" {
			return s
		}
		return m[1] + m[3]
	})
	return strings.ReplaceAll(t, "mut &", "mut ") // V says it either way
}

// stands reports whether a type is an alias of the other one.
func (j *uses) stands(alias, other string) bool {
	alias = module.ReplaceAllString(alias, "")
	for _, f := range j.files {
		for _, d := range f.decls {
			if d.kind == "type" && f.text(d.name) == alias {
				_, is, _ := strings.Cut(f.text(d.at), "=")
				if module.ReplaceAllString(strings.TrimSpace(is), "") == module.ReplaceAllString(other, "") {
					return true
				}
			}
		}
	}
	return false
}

// long reports whether vlupus knows that a variable has the type that V says, and does not
// show it for its length.
func (j *uses) long(f *listed, n name, own *regexp.Regexp, want string) bool {
	h := ide.Hover(j.snap, f.path, n.from)
	if h == nil {
		return false
	}
	_, t, _ := strings.Cut(h.Code, f.text(n.span)+" ")
	return len(t) > 60 && plainType(own.ReplaceAllString(t, "")) == want
}

// hints compares the types next to the variables, which V shows as in a hover.
func (j *uses) hints(f *listed, hovers map[int]string) {
	path := j.c.rel(f.path)
	var hints []lsp.InlayHint
	end := f.position(len(f.src))
	if err := j.s.ask("textDocument/inlayHint", lsp.InlayHintParams{TextDocument: lsp.TextDocumentIdentifier{URI: uriOf(f.path)}, Range: lsp.Range{End: end}}, &hints); err != nil {
		j.bad("hints: fails", path, "%v", err)
		return
	}
	got := map[lsp.Position]string{}
	for _, h := range hints {
		got[h.Position] = h.Label
	}
	own := regexp.MustCompile(`\b(main|` + regexp.QuoteMeta(f.module) + `)\.`)
	tree := syntax.Parse(f.src)
	right := 0
	for _, n := range f.names {
		if n.kind != "variable" {
			continue
		}
		where, at := j.at(f, f.position(n.from)), f.position(n.to)
		ours := got[at]
		delete(got, at)
		text, _, _ := strings.Cut(hovers[n.from], "\n")
		want, ok := strings.CutPrefix(text, f.text(n.span)+" ")
		want = plainType(own.ReplaceAllString(want, "")) // as code of the module writes it
		group, plain := "hints: another type", plainType(own.ReplaceAllString(ours, ""))
		switch {
		case !ok, want == "void", strings.Contains(want, "unknown"):
			j.r.skip("V does not know the type of the variable", 1)
			continue
		case plain == want:
			right++
			continue
		case ours == "" && j.long(f, n, own, want):
			j.r.skip("a type of more than 60 letters, which is not shown", 1)
			continue
		case ours == "":
			group = "hints: none in " + within(tree, n.from)
		case lengths.ReplaceAllString(plain, "[N]") == lengths.ReplaceAllString(want, "[N]"):
			group = "hints: a length"
		case j.stands(ours, want):
			group = "hints: what an alias stands for"
		case want == "&?"+plain:
			group = "hints: the option that a guard opens"
		case want == "int" && ranged.MatchString(f.src[n.to:]):
			group = "hints: a range"
		}
		j.bad(group, where, "%s %s, not %s", f.text(n.span), ours, want)
	}
	for at, text := range got {
		j.bad("hints: not next to a variable", j.at(f, at), "%s", text)
	}
	j.r.ok("inlayHint: variables", right)
}
