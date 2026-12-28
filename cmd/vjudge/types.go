package main

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// types compares what a hover says about each name with what V says.
func init() {
	tracks["types"] = func(c *corpus, r *report) error {
		start := time.Now()
		mine := map[string]bool{}
		for _, p := range c.files {
			mine[c.rel(p)] = true
		}
		all, err := answers(func(path string) bool { return mine[path] })
		if err != nil {
			return err
		}
		flags, err := flagsOf()
		if err != nil {
			return err
		}
		for path := range mine {
			text, err := os.ReadFile(filepath.Join(c.root, path))
			if err != nil {
				return err
			}
			if strings.Contains(flags[path], "-ownership") || strings.Contains(string(text), "ownership ?") {
				go withOwnership(c.root) // it takes a while
				break
			}
		}
		uses, err := usesOf(mine)
		if err != nil {
			return err
		}
		lengths, err := numbers(c)
		if err != nil {
			return err
		}
		config := project.Detect("", c.root)
		var mu sync.Mutex
		with := map[project.Target]*cache.Snapshot{} // one for each way in which V was asked
		var asked []question
		ask := func(q question) {
			mu.Lock()
			defer mu.Unlock()
			asked = append(asked, q)
		}
		c.each(func(path string) {
			given := flags[c.rel(path)]
			t := targetOf(given, config.Target)
			mu.Lock()
			s := with[t]
			if s == nil {
				s = cache.New(project.Config{VRoot: config.VRoot, VModules: config.VModules, Target: t})
				with[t] = s
			}
			mu.Unlock()
			o := &typesOf{c: c, r: r, s: s, path: path, f: s.File(path), in: s.Check(path), lengths: lengths, uses: uses, ask: ask}
			o.apart = others(given, t.For(filepath.Base(path)))
			o.docs()
			o.judge(all[c.rel(path)])
		})
		fmt.Printf("## %d names to ask V about after %s\n", len(asked), time.Since(start).Round(time.Second))
		defer func() { fmt.Printf("## all in %s\n", time.Since(start).Round(time.Second)) }()
		return askAll(c, asked)
	}
}

// targetOf returns the platform that the flags of V ask for, with the first name that
// they define, which is all that vlupus can be told.
func targetOf(flags string, t project.Target) project.Target {
	list := strings.Fields(strings.NewReplacer("-ownership", "-d ownership", "-autofree", "-d autofree").Replace(flags))
	for i := 1; i < len(list); i++ {
		switch flag, v := list[i-1], list[i]; {
		case flag == "-os":
			t.OS = v
		case flag == "-arch":
			t.Arch = v
		case (flag == "-d" || flag == "-gc") && t.Define == "":
			t.Define = v
		}
	}
	return t
}

var numberConst = regexp.MustCompile(`(?m)^\s*(?:pub )?(?:const )?(\w+) *= *(?:\w+\()?(\w+)\)?\s*(?://.*)?$`)

// numbers reads the constants that are plain numbers in all the code of V, by name.
func numbers(c *corpus) (map[string][]int64, error) {
	out := map[string][]int64{}
	for _, p := range c.all {
		text, err := os.ReadFile(p)
		if err != nil {
			return nil, err
		}
		for _, m := range numberConst.FindAllStringSubmatch(string(text), -1) {
			if n, err := strconv.ParseInt(m[2], 0, 64); err == nil {
				out[m[1]] = append(out[m[1]], n)
			}
		}
	}
	return out, nil
}

type typesOf struct {
	c       *corpus
	r       *report
	s       *cache.Snapshot
	path    string
	f       *cache.File
	in      *sema.Info
	apart   string             // the flags that V had and vlupus does not know of
	lengths map[string][]int64 // the values of the constants with each name
	uses    map[use][]string   // what V says where the name of each declaration is used
	ask     func(question)
}

// use is what a name leads to. The name counts: `it` leads to the method that has it.
type use struct {
	spot
	name string
}

// usesOf collects what V says at the uses of what some files declare. It can be several
// things: a variable has another type after a smart cast.
func usesOf(mine map[string]bool) (map[use][]string, error) {
	out := map[use][]string{}
	var mu sync.Mutex
	err := eachAnswers(func(string) bool { return true }, func(path string, list []answer) {
		mu.Lock()
		defer mu.Unlock()
		for _, a := range list {
			at := use{spot{a.def, a.at}, strings.TrimPrefix(a.name, "@")}
			if a.hover != "" && mine[a.def] && len(out[at]) < 8 && !slices.Contains(out[at], a.hover) {
				at.path, at.name = strings.Clone(at.path), strings.Clone(at.name)
				out[at] = append(out[at], strings.Clone(a.hover))
			}
		}
	})
	return out, err
}

func (t *typesOf) judge(list []answer) {
	t.f.Unit().File.Fill()
	if list == nil {
		t.r.skip("in a file that V does not check", len(ide.Tokens(t.s, t.path)))
		return
	}
	for _, a := range list {
		if a.name == "_" {
			t.r.ok("_, which names nothing", 1)
			continue
		}
		if src := t.f.Unit().File.Src[a.off:]; strings.HasPrefix(src, "C.") || strings.HasPrefix(src, "JS.") { // V tells there about the name after it
			a.off += len(a.name) + 1
		}
		u, h := t.in.UseAt(a.off), ide.Hover(t.s, t.path, a.off)
		if h != nil && u != nil && u.Def && h.Doc != "" {
			if why := markdown(h.Doc); why != "" {
				t.r.bad("documentation: "+why, place(t.c, t.path, t.f.Lines(), a.off), "%s: %.200q", a.name, h.Doc)
			} else {
				t.r.ok("documentation that is well formed", 1)
			}
		}
		if o := t.objectAt(u); o != nil && h != nil && o.Node != nil && (o.Kind == sema.FieldObj || o.Kind == sema.EnumValueObj) {
			t.member(o, h.Doc)
		}
		if o := t.objectAt(u); o != nil && h != nil && o.Kind == sema.FieldObj && o.Owner != nil {
			if want := access(o); strings.HasPrefix(h.Code, want+a.name+" ") {
				t.r.ok("access of a field, by its section", 1)
			} else {
				t.r.bad("field: another access", place(t.c, t.path, t.f.Lines(), a.off), "%.100s, and it is in %q", h.Code, want)
			}
		}
		kind, ours := t.words(a.off, u, h)
		says, how := []string{a.hover}, ""
		if a.hover == "" { // as in most declarations
			says, how = t.uses[use{spot{t.c.rel(t.path), a.off}, strings.TrimPrefix(a.name, "@")}], ", by its uses"
		}
		var best verdict
		for _, text := range says {
			// The lines after the first one tell what the type parameters can be.
			v, _, _ := strings.Cut(text, "\n")
			if got := t.verdict(a, u, h, kind, ours, v); best.state == none || got.state != none && got.state < best.state {
				best = got
			}
		}
		o := t.objectAt(u)
		if o != nil && best.state == none && ours != "" && t.sameWords(asWritten(o)) == t.sameWords(ours) {
			t.r.ok(kind+", as it is written", 1)
			continue
		}
		if how, ok := useOf(o); ok && best.state == none && ours != "" {
			src := t.f.Unit().File.Src
			t.ask(question{t, a.off, syntax.Span{}, len(src), how, func(says string, in *typesOf, off int) {
				got, alone := numberOf(ours, says), ours
				if says != "" && kind != "enum value" {
					a.name = o.Name // and not C
					got, alone = in.alone(a, off, says)
				}
				if alone == "" { // it is only declared in a $if
					got = verdict{}
				} else if other := in.in.UseAt(off); o.Lang != "" && (other == nil || other.Obj == nil || other.Obj.Unit == nil ||
					other.Obj.Unit.Path != o.Unit.Path || other.Obj.Span.P != o.Span.P) {
					got = verdict{state: unsure, what: "a name of C with several declarations, of which a use takes another"}
				} else if alone != ours {
					got = verdict{wrong, kind + ": another in a use", ours + ", and in a use " + alone}
				}
				t.tell(a, kind, ours, ", by an error in a use", got)
			}})
			continue
		}
		// The type is told by an error, in the place of the name or else in one with the same.
		path, put := t.f.Unit().File.PathTo(a.off), 0
		at, ok := wrapped(path)
		if h == nil && best.state == none && ok {
			t.ask(question{t, a.off, at, put, using{}, func(says string, _ *typesOf, _ int) {
				got := best
				if generic := len(t.in.TypeParamsAt(a.off)) > 0; says != "" && generic {
					got = verdict{state: unsure, what: "no type, in generic code: V tells that of one of its uses"}
				} else if says != "" {
					got = verdict{wrong, "nothing: value in " + t.around(a.off), a.name + ": V says " + says}
				}
				t.tell(a, kind, ours, ", by an error made there", got)
			}})
			continue
		}
		if ours == "" || best.state != none && best.state != wrong || kind != "variable" && kind != "field" {
			t.tell(a, kind, ours, how, best)
			continue
		}
		if !ok {
			at, put, ok = beside(path)
			ok = ok && (kind == "variable" || at.End()-at.Pos() > len(a.name)) // not `f: 1`
		}
		if !ok {
			t.tell(a, kind, ours, how, best)
			continue
		}
		t.ask(question{t, a.off, at, put, using{}, func(says string, in *typesOf, off int) {
			if says == "" {
				t.tell(a, kind, ours, how, best)
				return
			}
			got, alone := in.alone(a, off, says)
			alone = t.sameWords(alone)
			ours := t.sameWords(ours)
			declared := value(t.sameWords(t.declared(u)))
			switch {
			case t.manyBelow(a.off, at) && (got.state != wrong || value(alone) == declared):
				t.tell(a, kind, ours, how, verdict{state: unsure, what: "the value of a match in a branch for several types, of which V takes one"})
			case put > 0 && alone != ours: // another place after all
				t.tell(a, kind, ours, how, best)
			case put > 0:
				t.tell(a, kind, ours, ", by an error made beside", got)
			case got.state != wrong && alone != ours && value(ours) != declared:
				t.tell(a, kind, ours, ", in its place", verdict{wrong, kind + ": " + shape(a.name, ours), ours + ", but alone " + alone + ", as V says"})
			case got.state != wrong && alone != ours:
				t.tell(a, kind, ours, how, verdict{state: unsure, what: "the declared type of a smart cast, that the place takes, where the hover of V says nothing or the cast"})
			default:
				t.tell(a, kind, ours, ", by an error made there", got)
			}
		}})
	}
}

// objectAt returns what u declares, nil if it only uses it.
func (t *typesOf) objectAt(u *sema.Use) *sema.Object {
	if u == nil || !u.Def {
		return nil
	}
	return u.Obj
}

// alone judges the name at off as V has it in the file of t, which is one with errors made
// on purpose, where no type is expected of it. It returns as well what vlupus says.
func (t *typesOf) alone(a answer, off int, says string) (verdict, string) {
	a.off = off
	u, h := t.in.UseAt(off), ide.Hover(t.s, t.path, off)
	kind, ours := t.words(off, u, h)
	return t.verdict(a, u, h, kind, ours, strings.TrimPrefix(a.name, "@")+" "+says), ours
}

// ofC tells if the name at a place is that of C, which nothing declares.
func (t *typesOf) ofC(off int) bool {
	path := t.f.Unit().File.PathTo(off)
	s, ok := path[max(len(path)-2, 0)].(*syntax.Selector)
	return ok && t.in.Macro(s) != nil
}

// declared writes the type that a variable or a field has without smart casts.
func (t *typesOf) declared(u *sema.Use) string {
	if u == nil || u.Obj == nil {
		return ""
	}
	return t.full(u.Obj.Name + " " + sema.Format(t.in.World.TypeOf(u.Obj), t.in.Pkg))
}

// manyBelow tells if the value at a place is that of a match, inside of a branch of it for
// several types.
func (t *typesOf) manyBelow(off int, at syntax.Span) bool {
	src, path := t.f.Unit().File.Src, t.f.Unit().File.PathTo(off)
	for i, n := range path {
		if b, ok := n.(*syntax.MatchBranch); ok && len(b.Conds) > 1 && i > 0 {
			m, ok := path[i-1].(*syntax.Match)
			if ok && strings.HasPrefix(at.Text(src)+".", strings.TrimPrefix(src[m.Subject.Pos():m.Subject.End()], "mut ")+".") {
				return true
			}
		}
	}
	return false
}

// tell puts a verdict in the report.
func (t *typesOf) tell(a answer, kind, ours, how string, v verdict) {
	switch {
	case v.state == right:
		t.r.ok(v.what+how, 1)
	case v.state == wrong:
		t.r.bad(v.what+how, place(t.c, t.path, t.f.Lines(), a.off), "%s", v.detail)
	case v.state == unsure:
		t.r.skip(v.what, 1)
	case kind == "type of the language": // `type int`, about which V has nothing to say
		t.r.ok(kind+", by its name", 1)
	case ours == "":
		t.r.skip("neither says anything: "+t.around(a.off), 1)
	default:
		t.r.skip("V says nothing: "+kind, 1)
	}
}

// verdict is what a hover is, the best first.
type verdict struct {
	state  state
	what   string // the kind of name, why nobody can tell, or the group of what is wrong
	detail string
}

type state int8

const (
	none state = iota
	right
	unsure
	wrong
)

func (t *typesOf) verdict(a answer, u *sema.Use, h *ide.Info, kind, ours, v string) verdict {
	switch {
	case kind == "module":
		return verdict{state: unsure, what: "a module, for which V answers about the member that follows"}
	case kind == "type" && t.beforeVariant(a):
		return verdict{state: unsure, what: "a type, for which V answers about the variant that follows"}
	case kind == "method of the language" && strings.HasSuffix(v, "."+a.name):
		return verdict{state: unsure, what: "a function of an enum, which V names without its type"}
	case ours == "" && noType.MatchString(v):
		return verdict{}
	case ours == "" && t.apart != "":
		return verdict{state: unsure, what: "a name of the files for `" + t.apart + "`"}
	case ours == "":
		what := "nothing: "
		if len(t.in.TypeParamsAt(a.off)) > 0 {
			what = "nothing, in generic code: "
		}
		return verdict{wrong, what + kindOf(a.name, v) + " in " + t.around(a.off), a.name + ": V says " + v}
	}
	return t.compare(a, u, h, kind, ours, v)
}

func (t *typesOf) beforeVariant(a answer) bool {
	u := t.in.UseAt(a.off + len(a.name) + 1)
	return u != nil && u.Obj != nil && u.Obj.Kind == sema.VariantObj
}

func (t *typesOf) compare(a answer, u *sema.Use, h *ide.Info, kind, ours, v string) verdict {
	var from []string // the module that declares it
	if u != nil && u.Obj != nil && u.Obj.Pkg != nil {
		from = append(from, u.Obj.Pkg.Name)
	}
	if kind == "method of arrays and maps" {
		switch m := mapped.FindStringSubmatch(ours); {
		case a.name == "map" && m != nil && m[2] == m[3]: // V does not write what it makes
			ours, v = "fn map(callback fn ("+m[1]+") U) []U", strings.Replace(t.untyped(a, v), ") "+m[1]+") ", ") U) ", 1)
			v = v[:strings.LastIndexByte(v, ')')+1] + " []U"
		case a.name == "get" && strings.Contains(ours, "?"): // it is not for others than V
			ours = strings.Replace(ours, "?", "", 1)
			v = strings.Replace(t.untyped(a, v), "?", "", 1)
		case a.name != "pointers" && a.name != "push_many":
			v = t.untyped(a, v)
		}
	}
	if kind == "variant" && strings.HasPrefix(v, "type "+a.name+" = ") {
		v = "struct " + a.name // V makes an alias for one that holds nothing
	}
	if kind == "function" && strings.HasPrefix(v, a.name+" ") {
		if !strings.HasPrefix(v, a.name+" fn (") {
			return verdict{state: unsure, what: "a function that V calls by the name of the type that is expected"}
		}
		kind, ours = "function as a value", a.name+" "+sema.Format(withoutNames(t.in.World.TypeOf(u.Obj)), nil)
	}
	if kind == "type" && !strings.HasPrefix(v, "type ") && strings.HasPrefix(v, a.name+" ") {
		// V tells about the field that embeds the type, or of what a cast gives.
		kind, ours = "type as a value", a.name+" "+a.name
	}
	if kind == "constant" && strings.HasPrefix(v, a.name+" ") || kind == "global" && !strings.HasPrefix(v, "__global ") { // os.args is a variable for V
		ours = strings.TrimPrefix(strings.TrimPrefix(ours, "const "), "__global ")
	}
	if name, _, _ := strings.Cut(ours, " = "); kind == "enum value" && strings.ReplaceAll(v, "@", "") == strings.ReplaceAll(name, "@", "") && name != ours {
		return verdict{state: unsure, what: "a value of an enum that V shows without its number"}
	}
	if strings.Contains(v, "@variant@") {
		v = variant.ReplaceAllString(v, "$1")
		if h != nil && kind == "type" {
			if _, code, ok := strings.Cut(" "+h.Code, " type "); ok {
				ours, v = "type "+payload.ReplaceAllString(code, ""), payload.ReplaceAllString(v, "")
			}
		}
	}
	o, w := t.sameWords(ours, from...), t.sameWords(v, from...)
	alias := func(named bool) bool { // of a type of function, which V writes as what it is
		of := u.Type
		if of == nil {
			of = t.in.World.TypeOf(u.Obj)
		}
		f := t.in.World.Under(t.in.Pkg, of)
		if !named {
			f = withoutNames(f)
		}
		return w == t.sameWords(a.name+" "+sema.Format(f, nil), from...)
	}
	var obj *sema.Object // nil for @VEXE and C.EOF
	if u != nil {
		obj = u.Obj
	}
	if kind == "variable" && obj != nil && t.lent(obj) || t.held(u, ours) { // V tells it with & or without
		o, w = value(o), value(w)
	}
	if kind == "function" && !strings.Contains(w, "shared ") { // V forgets it at times
		o = strings.ReplaceAll(o, "shared ", "")
	}
	switch {
	case o == w,
		kind == "function" && w == t.sameWords(t.signature(u.Obj, u.Type), from...), // with what the type parameters are there
		u != nil && strings.HasPrefix(w, a.name+" fn (") && (alias(true) || alias(false)):
		return verdict{state: right, what: kind}
	}
	if kind == "function as a value" && strings.Contains(w, "voidptr") {
		if ok, _ := regexp.MatchString("^"+strings.ReplaceAll(regexp.QuoteMeta(w), "voidptr", "(?:mut |&|voidptr).*")+"$", o); ok {
			return verdict{state: unsure, what: "a function that V calls by the type that is expected, with voidptr"}
		}
	}
	switch why, ok := t.matches(o, w); {
	case ok && why == "":
		return verdict{state: right, what: kind}
	case ok:
		return verdict{state: unsure, what: why}
	case t.generic(a.off, o):
		return verdict{state: unsure, what: "in generic code V tells the type of one of its uses"}
	case kind == "variable" && o == a.name && t.depends(obj, 0):
		return verdict{state: unsure, what: "no type, since it depends on a type parameter or on the turn of a $for: V tells that of one of them"}
	case noType.MatchString(w):
		return verdict{}
	}
	return verdict{wrong, kind + ": " + shape(a.name, o) + " for " + shape(a.name, w), fmt.Sprintf("%.300s, V says %.300s", o, w)}
}

// lent tells if o is what a parameter or a loop with `mut` gives: a reference to something
// that is in another place.
func (t *typesOf) lent(o *sema.Object) bool {
	if o.Magic && o.Name == "ctx" { // that of veb
		return true
	}
	if o.Kind == sema.ParamObj || o.Unit == nil {
		return o.Mut && o.Kind == sema.ParamObj
	}
	path := o.Unit.File.PathTo(int(o.Span.P))
	for i, n := range path {
		if b, ok := n.(*syntax.Binding); ok && b.Mut && i > 0 {
			_, loop := path[i-1].(*syntax.ForIn)
			return loop
		}
	}
	return false
}

// held tells if a name is that of an interface, with a smart cast to what it holds, which is
// a reference.
func (t *typesOf) held(u *sema.Use, ours string) bool {
	if u == nil || u.Obj == nil || u.Obj.Kind != sema.VarObj && u.Obj.Kind != sema.ParamObj && u.Obj.Kind != sema.FieldObj {
		return false
	}
	o := t.in.World.DeclOf(t.in.Pkg, t.in.World.TypeOf(u.Obj))
	return o != nil && o.Kind == sema.InterfaceObj && value(ours) != value(t.declared(u))
}

// value removes the reference from a variable and its type.
func value(text string) string {
	name, typ, _ := strings.Cut(text, " ")
	typ = strings.TrimPrefix(typ, "&")
	if elem, ok := strings.CutPrefix(typ, "?&"); ok {
		typ = "?" + elem
	}
	return name + " " + typ
}

var (
	variant   = regexp.MustCompile(`(?:\w+\.)*\w+@variant@(\w+)`)
	payload   = regexp.MustCompile(`\([^)]*\)|\[[^\]]*\]`)
	loose     = regexp.MustCompile(`\B\[([^\[\]]*[^\d\[\]][^\[\]]*)\]|\bunknown\b|\b[A-Z]\b`)
	constName = regexp.MustCompile(`\b(?:\w+\.)*([a-zA-Z_]\w*)`)
	letter    = regexp.MustCompile(`\b[A-Z]\b`)
)

// generic tells if a type depends on the type parameters of the function around it.
func (t *typesOf) generic(off int, ours string) bool {
	in := t.in.TypeParamsAt(off)
	return slices.ContainsFunc(letter.FindAllString(ours, -1), func(s string) bool { return slices.Contains(in, s) })
}

// depends tells if what gives a variable its value has a type that only the uses of the
// function around it tell, or each turn of a $for.
func (t *typesOf) depends(o *sema.Object, depth int) (found bool) {
	if o == nil || o.Unit != t.f.Unit() || depth > 8 {
		return false
	}
	var from syntax.Node
	at := int(o.Span.P)
	if o.Magic && o.Node != nil {
		at = o.Node.Pos()
	}
	path := o.Unit.File.PathTo(at)
	for i := len(path) - 1; i >= 0 && from == nil; i-- {
		switch n := path[i].(type) {
		case *syntax.ForIn:
			if n.Comptime {
				return true
			}
			from = n.X
		case *syntax.Guard, *syntax.DefineStmt, *syntax.Param:
			from = n
		case *syntax.Selector:
			if o.Magic { // the list whose method gives `it`
				from = n.X
			}
		case *syntax.Block:
			return false
		}
	}
	if from == nil {
		return false
	}
	params := t.in.TypeParamsAt(at)
	syntax.Walk(from, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.ComptimeCall, *syntax.ComptimeSelector:
			found = true
		case *syntax.Ident:
			u := t.in.UseAt(n.Pos())
			if u == nil || u.Def || found {
				break
			}
			switch typ := sema.Format(u.Type, nil); {
			case u.Obj != nil && u.Obj.Kind == sema.TypeParamObj,
				slices.ContainsFunc(letter.FindAllString(typ, -1), func(s string) bool { return slices.Contains(params, s) }):
				found = true
			case u.Obj != nil && u.Obj.Kind == sema.VarObj && u.Type == nil:
				found = t.depends(u.Obj, depth+1)
			}
		}
		return !found
	})
	return found
}

// matches compares with what V says where that is not whole: it writes the length of an
// array by the name of its constant, `unknown` for the type parameters of a generic type
// inside of another one, and T for what a field of a generic type holds in a value.
func (t *typesOf) matches(ours, v string) (why string, ok bool) {
	places := loose.FindAllStringSubmatchIndex(v, -1)
	if places == nil {
		return "", false
	}
	var b strings.Builder
	b.WriteString("^")
	at := 0
	for _, m := range places {
		from, to := m[0], m[1]
		if m[2] >= 0 { // a length
			from, to = m[2], m[3]
		}
		b.WriteString(regexp.QuoteMeta(v[at:from]))
		b.WriteString("(.+)")
		at = to
	}
	b.WriteString(regexp.QuoteMeta(v[at:]) + "$")
	got := regexp.MustCompile(b.String()).FindStringSubmatch(ours)
	if got == nil {
		return "", false
	}
	stands := map[string]string{}
	for i, m := range places {
		is := got[i+1]
		switch what := v[m[0]:m[1]]; {
		case m[2] >= 0:
			length := v[m[2]:m[3]]
			n, err := strconv.ParseInt(is, 10, 64)
			if is == ".." {
				why = "a length that vlupus does not compute"
				continue
			}
			if err != nil && is != length {
				return "", false
			}
			if value, known := t.length(length); err == nil && !known {
				why = "a length that V writes with names that are not plain numbers"
			} else if err == nil && !slices.Contains(value, n) {
				return "", false
			}
		case what == "unknown":
			if !letter.MatchString(is) {
				why = "V does not know a part of the type"
			}
		default:
			if was, ok := stands[what]; ok && was != is {
				return "", false
			}
			stands[what] = is
			if is != what {
				why = "V writes a type parameter, and vlupus what it is there"
			}
		}
	}
	return why, true
}

// length computes what V writes between the brackets of an array. A name can have one
// value in each module.
func (t *typesOf) length(text string) (values []int64, known bool) {
	name := constName.FindStringSubmatch(text)
	if name == nil {
		v, err := types.Eval(token.NewFileSet(), nil, token.NoPos, text)
		if err != nil || v.Value == nil {
			return nil, false
		}
		n, ok := constant.Int64Val(v.Value)
		return []int64{n}, ok
	}
	for _, n := range t.lengths[name[1]] {
		more, ok := t.length(strings.ReplaceAll(text, name[0], strconv.FormatInt(n, 10)))
		if !ok {
			return nil, false
		}
		values = append(values, more...)
	}
	return values, values != nil
}

// untyped puts the elements of an array, or of a map, in what V says of its methods, which
// are declared over untyped memory.
func (t *typesOf) untyped(a answer, v string) string {
	path := t.f.Unit().File.PathTo(a.off)
	var recv sema.Type
	for _, n := range path {
		if s, ok := n.(*syntax.Selector); ok && s.Sel.Pos() <= a.off && a.off < s.Sel.End() {
			recv = t.in.World.Under(t.in.Pkg, t.in.TypeOf(s.X))
		}
	}
	for p, ok := recv.(*sema.Pointer); ok; p, ok = recv.(*sema.Pointer) {
		recv = t.in.World.Under(t.in.Pkg, p.Elem)
	}
	write := func(s sema.Type) string { return sema.Format(s, nil) }
	put := func(data, array, itself string) string {
		return untypedWord.ReplaceAllStringFunc(v, func(s string) string {
			return map[string]string{"voidptr": data, " array": " " + array, " map": " " + itself}[s]
		})
	}
	// Those that take a depth are what V calls for the methods without one.
	if !strings.HasSuffix(a.name, "_to_depth") {
		v = strings.NewReplacer("_to_depth(count int, depth int)", "(count int)", "_to_depth(depth int)", "()").Replace(v)
	}
	switch r := recv.(type) {
	case *sema.Map:
		list := write(&sema.Array{Elem: r.Key})
		if strings.HasPrefix(v, "fn values") {
			list = write(&sema.Array{Elem: r.Val})
		}
		return put(write(r.Key), list, write(r))
	case *sema.Array:
		return put(write(r.Elem), write(r), "")
	case *sema.Fixed:
		if fixedMethod.MatchString(v) {
			return put(write(r.Elem), write(r), "")
		}
		return put(write(r.Elem), write(&sema.Array{Elem: r.Elem}), "")
	}
	return v
}

// noType is what V says of a value that it has no type for.
var noType = regexp.MustCompile(`^(?:(?:const|__global) )?\S+ (?:unknown|void|map|array)$`)

var (
	untypedWord = regexp.MustCompile(`\bvoidptr\b| (?:array|map)$`)
	fixedMethod = regexp.MustCompile(`^fn (?:clone|reverse|sorted\w*)\(`) // that give another one as long
	mapped      = regexp.MustCompile(`^fn map\(callback fn \((.*)\) (.+)\) \[\](.+)$`)
)

// words says what a hover does in the words of V, which writes the module of every type
// and nothing about the access, the value or the receiver of what it shows.
func (t *typesOf) words(off int, u *sema.Use, h *ide.Info) (kind, text string) {
	if h == nil {
		return "nothing", ""
	}
	code := h.Code
	if m, rest, ok := strings.Cut(code, "\n\n"); ok && strings.HasPrefix(m, "module ") {
		code = rest
	}
	if u == nil || u.Obj == nil { // what the compiler provides
		switch name, isType := strings.CutPrefix(code, "type "); {
		case isType && (name == "string" || name == "array" || name == "map"):
			return "type of the language", "struct " + name
		case isType && name == t.f.Unit().File.Src[off:min(off+len(name), len(t.f.Unit().File.Src))]:
			return "type of the language", ""
		case strings.HasPrefix(code, "fn "):
			return "method of the language", t.full(code)
		case strings.HasPrefix(code, "@") || t.ofC(off):
			return "variable", t.full(code)
		}
		return "field of the language", t.full(code)
	}
	o := u.Obj
	switch o.Kind {
	case sema.ModuleObj:
		return "module", code
	case sema.TypeParamObj:
		return "type parameter", "[" + code + "]"
	case sema.VarObj, sema.ParamObj:
		word, rest, _ := strings.Cut(code, " ")
		switch name, typ, _ := strings.Cut(rest, " "); {
		case word == o.Name:
		case word == "shared", word == "atomic", word == "static":
			code = rest
		case word == "mut" && o.Kind == sema.ParamObj && typ != "" && !t.captured(off, o):
			code = name + " " + reference(typ) // V keeps what it is given
		case word == "mut":
			code = rest
		}
		return "variable", t.full(code)
	case sema.FieldObj:
		code, _, _ = strings.Cut(code, " // field of ")
		code, _, _ = strings.Cut(code, " = ")
		if o.Name != "pub" && o.Name != "mut" {
			code = strings.TrimPrefix(strings.TrimPrefix(code, "pub "), "mut ")
		}
		return "field", t.full(code)
	case sema.ConstObj:
		code, _, _ = strings.Cut(code, " = ")
		return "constant", t.full(strings.Replace(code, "const C.", "const ", 1))
	case sema.GlobalObj:
		return "global", t.full(strings.Replace(code, "__global C.", "__global ", 1))
	case sema.EnumValueObj: // V does not write how it is declared
		name, value, _ := strings.Cut(code, " = ")
		m := numbered.FindStringSubmatch(value)
		switch _, err := strconv.ParseUint(strings.TrimPrefix(value, "-"), 0, 64); {
		case m != nil && !o.Owner.HasAttr("flag"):
			return "enum value", name + " = " + m[1]
		case m == nil && err != nil:
			return "enum value", name // a constant of C
		}
		return "enum value", code
	case sema.FnObj, sema.MethodObj:
		if d, ok := o.Node.(*syntax.FnDecl); ok && d.Receiver != nil && o.Pkg == t.in.World.Builtin {
			if _, after, _ := strings.Cut(o.Unit.File.Src[d.Receiver.Pos():d.Receiver.End()], " "); overMemory.MatchString(after) {
				return "method of arrays and maps", t.full(code)
			}
		}
		return "function", t.signature(o, t.in.World.TypeOf(o))
	case sema.StructObj, sema.EnumObj, sema.InterfaceObj, sema.SumObj, sema.AliasObj:
		return "type", t.declaration(o, code)
	case sema.VariantObj:
		return "variant", "struct " + o.Name
	}
	return "other", code
}

var (
	numbered   = regexp.MustCompile(` \((-?\d+)\)$`)
	overMemory = regexp.MustCompile(`(?:^| |&)(?:array|map)$`)
)

// reference writes the type of what a parameter with `mut` keeps.
func reference(typ string) string {
	option := strings.HasPrefix(typ, "?")
	typ = strings.TrimPrefix(typ, "?")
	if !strings.HasPrefix(typ, "&") {
		typ = "&" + typ
	}
	if option {
		return "?" + typ
	}
	return typ
}

// captured tells if o is used inside of a function that captures it, which has a copy.
func (t *typesOf) captured(off int, o *sema.Object) bool {
	for _, n := range t.f.Unit().File.PathTo(off) {
		if f, ok := n.(*syntax.FnLit); ok && (o.Span.Pos() < f.Pos() || f.End() <= o.Span.Pos()) {
			return true
		}
	}
	return false
}

// signature writes a function of type typ as it is declared, without its receiver.
func (t *typesOf) signature(o *sema.Object, typ sema.Type) string {
	f, ok := typ.(*sema.Fn)
	if !ok {
		return ""
	}
	d, _ := o.Node.(*syntax.FnDecl)
	bare := *f
	bare.Params = slices.Clone(f.Params)
	var b strings.Builder
	b.WriteString("fn " + o.Name + params(o) + "(")
	for i, p := range f.Params {
		if i > 0 {
			b.WriteString(", ")
		}
		bare.Params[i] = sema.Param{Type: p.Type}
		typ := bare.ParamString(i, nil)
		if d != nil && i < len(d.Params) && d.Params[i].Kind == syntax.KwShared {
			b.WriteString("shared ")
		} else if p.Mut {
			if typ = reference(typ); strings.HasPrefix(typ, "?") {
				typ = "&" + typ
			}
		}
		b.WriteString(strings.TrimSpace(p.Name + " " + typ))
	}
	b.WriteString(")")
	if f.Ret != sema.Type(sema.Void) {
		b.WriteString(" " + sema.Format(f.Ret, nil))
	}
	return b.String()
}

func owner(o *sema.Object) string {
	if o.Owner == nil {
		return ""
	}
	return o.Owner.Name
}

// params returns the type parameters of a function as its declaration writes them.
func params(o *sema.Object) string {
	d, ok := o.Node.(*syntax.FnDecl)
	if !ok || len(d.TypeParams) == 0 {
		return ""
	}
	src, last := o.Unit.File.Src, d.TypeParams[len(d.TypeParams)-1].End()
	from := strings.LastIndexByte(src[:d.TypeParams[0].Pos()], '[')
	return strings.TrimSpace(src[from : last+strings.IndexByte(src[last:], '(')])
}

// withoutNames is the type of a function without the names of its parameters, that V does not
// write.
func withoutNames(t sema.Type) sema.Type {
	f, ok := t.(*sema.Fn)
	if !ok {
		return t
	}
	out := *f
	out.Params = slices.Clone(f.Params)
	for i := range out.Params {
		out.Params[i].Name = ""
	}
	return &out
}

var firstWord = regexp.MustCompile(`^@?\w+`)

// declaration says what a type is: `struct Foo`, `type Foo = int`.
func (t *typesOf) declaration(o *sema.Object, code string) string {
	for _, k := range []string{"struct", "union", "enum", "interface", "type"} {
		head, rest, ok := strings.Cut(" "+code, " "+k+" ")
		if !ok || head != "" && head != " pub" {
			continue
		}
		if k == "type" {
			var parts []string
			for _, v := range t.in.World.Variants(o) {
				parts = append(parts, sema.Format(v, nil))
			}
			return "type " + o.Name + " = " + strings.Join(parts, " | ")
		}
		if k == "union" {
			k = "struct"
		}
		return k + " " + firstWord.FindString(strings.TrimPrefix(rest, o.Lang+"."))
	}
	return code
}

var typeWord = regexp.MustCompile(`[\w.@]*[A-Z]\w*`)

// full writes the module of the types that this file names without it.
func (t *typesOf) full(code string) string {
	name, typ, ok := strings.Cut(code, " ")
	if !ok {
		return code
	}
	if name == "const" || name == "__global" || name == "fn" {
		head, rest, _ := strings.Cut(typ, " ")
		name, typ = name+" "+head, rest
	}
	return strings.TrimSpace(name + " " + typeWord.ReplaceAllStringFunc(typ, func(s string) string {
		if o := t.in.Pkg.Lookup(s); o != nil && o.Kind.IsType() && o.Pkg != t.in.World.Builtin {
			return o.Pkg.Name + "." + s
		}
		return s
	}))
}

var (
	spaces     = regexp.MustCompile(`\s+`)
	longModule = regexp.MustCompile(`(?:[\w-]+\.)+(\w+\.@?\w)`)
	oldPointer = regexp.MustCompile(`\b(byteptr|charptr)\b`)
	mutable    = regexp.MustCompile(`([(,] ?)mut (\??)&?`)
	anonStruct = regexp.MustCompile(`(?:\w+\.)?AnonStruct_\w+`)
	anonUnion  = regexp.MustCompile(`(?:\w+\.)?AnonUnion_\w+`)
	ofFunction = regexp.MustCompile(`@local@\w+`) // the function that declares a type
	// V writes `m shared T` in one place and `shared m T` in others.
	sharedParam = regexp.MustCompile(`\b(\w+) shared `)
	voidChan    = regexp.MustCompile(`\bchan void\b`)
	variadic    = regexp.MustCompile(`^(\w+ )\.\.\.`)
)

// sameWords removes what V writes in one way and vlupus in another. V only writes the
// module of its own types sometimes; that of the others, without the path.
func (t *typesOf) sameWords(text string, modules ...string) string {
	text = strings.ReplaceAll(spaces.ReplaceAllString(text, " "), "fn(", "fn (")
	text = strings.NewReplacer("( ", "(", ",  ", ", ").Replace(text) // a parameter without a name
	text = strings.TrimPrefix(longModule.ReplaceAllString(text, "$1"), "volatile ")
	text = strings.TrimPrefix(text, "@") // a name that is a word of the language
	for _, m := range append(modules, "main", t.in.Pkg.Name) {
		text = regexp.MustCompile(`(^|\.\.\.|[^\w.])`+regexp.QuoteMeta(m)+`\.`).ReplaceAllString(text, "$1")
	}
	text = strings.NewReplacer("!void", "!", "?void", "?", "...void", "...", "&?&", "&?",
		" int_literal", " int", " float_literal", " f64").Replace(text)
	text = sharedParam.ReplaceAllString(text, "shared $1 ")
	text = voidChan.ReplaceAllString(text, "chan")
	text = oldPointer.ReplaceAllStringFunc(text, func(s string) string {
		return map[string]string{"byteptr": "&u8", "charptr": "&char"}[s]
	})
	text = anonStruct.ReplaceAllString(text, "struct")
	text = anonUnion.ReplaceAllString(text, "union")
	text = ofFunction.ReplaceAllString(text, "")
	text = variadic.ReplaceAllString(text, "$1[]") // what the function has is a list
	text = mutable.ReplaceAllString(text, "${1}mut $2")
	depth := 1
	if strings.HasPrefix(text, "fn ") { // its own parameters keep their names
		depth = 2
	}
	return mutable.ReplaceAllString(nameless(text, depth), "${1}mut $2")
}

var paramName = regexp.MustCompile(`^( ?(?:mut )?)([a-z_]\w*) [^,)]`)

// nameless removes the names of the parameters in function types, from a depth of
// parentheses on.
func nameless(text string, from int) string {
	var b strings.Builder
	depth := 0
	for i := 0; i < len(text); i++ {
		b.WriteByte(text[i])
		switch text[i] {
		case '(':
			depth++
		case ')':
			depth--
		}
		if text[i] != '(' && text[i] != ',' || depth < from {
			continue
		}
		if m := paramName.FindStringSubmatch(text[i+1:]); m != nil && !slices.Contains([]string{"fn", "mut", "chan", "thread", "shared", "atomic"}, m[2]) {
			b.WriteString(m[1])
			i += len(m[1]) + len(m[2]) + 1
		}
	}
	return b.String()
}

var declaredName = regexp.MustCompile(`(\w+\.)*\b[A-Z]\w+`)

// shape is what a type looks like, without its names.
func shape(name, text string) string {
	text = declaredName.ReplaceAllString(strings.TrimPrefix(text, name+" "), "Name")
	if strings.HasPrefix(text, "fn ") {
		return "fn"
	}
	return text
}

// kindOf tells what V says that a name is.
func kindOf(name, v string) string {
	first, _, _ := strings.Cut(v, " ")
	switch {
	case first == name:
		return "value"
	case slices.Contains([]string{"fn", "const", "__global", "struct", "enum", "interface", "type"}, first):
		return first
	case strings.HasPrefix(v, "["):
		return "type parameter"
	}
	return "enum value"
}

// around names the kinds of syntax that a place is in, from the inside.
func (t *typesOf) around(off int) string {
	path := t.f.Unit().File.PathTo(off)
	var kinds []string
	for i := len(path) - 1; i >= 0 && len(kinds) < 3; i-- {
		kinds = append(kinds, strings.TrimPrefix(fmt.Sprintf("%T", path[i]), "*syntax."))
	}
	return strings.Join(kinds, " in ")
}
