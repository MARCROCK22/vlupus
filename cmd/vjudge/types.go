package main

import (
	"fmt"
	"regexp"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/ide"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// types compares what a hover says about each name with what V says.
func init() {
	tracks["types"] = func(c *corpus, r *report) error {
		mine := map[string]bool{}
		for _, p := range c.files {
			mine[c.rel(p)] = true
		}
		all, err := answers(func(path string) bool { return mine[path] })
		if err != nil {
			return err
		}
		s := cache.New(project.Detect("", c.root))
		c.each(func(path string) {
			t := &typesOf{c: c, r: r, s: s, path: path, f: s.File(path), in: s.Check(path)}
			t.judge(all[c.rel(path)])
		})
		return nil
	}
}

type typesOf struct {
	c    *corpus
	r    *report
	s    *cache.Snapshot
	path string
	f    *cache.File
	in   *sema.Info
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
		u, h := t.in.UseAt(a.off), ide.Hover(t.s, t.path, a.off)
		kind, ours := t.words(u, h)
		// The lines after the first one tell what the type parameters can be.
		v, _, _ := strings.Cut(a.hover, "\n")
		switch {
		case kind == "module":
			t.r.skip("a module, for which V answers about the member that follows", 1)
		case v == "" && ours == "":
			t.r.skip("neither says anything: "+t.around(a.off), 1)
		case v == "":
			t.r.skip("V says nothing: "+kind, 1)
		case ours == "":
			t.bad(a, "nothing: "+kindOf(a.name, v)+" in "+t.around(a.off), h, v)
		default:
			var from []string // the module that declares it
			if u != nil && u.Obj != nil && u.Obj.Pkg != nil {
				from = append(from, u.Obj.Pkg.Name)
			}
			o, w := t.sameWords(ours, from...), t.sameWords(v, from...)
			if o == w {
				t.r.ok(kind, 1)
			} else {
				t.bad(a, kind+": "+shape(a.name, o)+" for "+shape(a.name, w), h, v)
			}
		}
	}
}

func (t *typesOf) bad(a answer, group string, h *ide.Info, v string) {
	code := "nothing"
	if h != nil {
		code = strings.ReplaceAll(h.Code, "\n\n", ": ")
	}
	t.r.bad(group, place(t.c, t.path, t.f.Lines(), a.off), "%s: %.200s, V says %s", a.name, code, v)
}

// words says what a hover does in the words of V, which writes the module of every type
// and nothing about the access, the value or the receiver of what it shows.
func (t *typesOf) words(u *sema.Use, h *ide.Info) (kind, text string) {
	if h == nil {
		return "nothing", ""
	}
	code := h.Code
	if m, rest, ok := strings.Cut(code, "\n\n"); ok && strings.HasPrefix(m, "module ") {
		code = rest
	}
	if u == nil || u.Obj == nil { // what the compiler provides
		switch {
		case strings.HasPrefix(code, "type "):
			return "type of the language", ""
		case strings.HasPrefix(code, "fn "):
			return "method of the language", t.full(code)
		}
		return "field of the language", t.full(code)
	}
	o := u.Obj
	typ := u.Type
	if typ == nil {
		typ = t.in.World.TypeOf(o)
	}
	switch o.Kind {
	case sema.ModuleObj:
		return "module", code
	case sema.TypeParamObj:
		return "type parameter", "[" + code + "]"
	case sema.VarObj, sema.ParamObj:
		code, mut := strings.CutPrefix(code, "mut ")
		if name, typ, ok := strings.Cut(code, " "); ok && mut && o.Kind == sema.ParamObj && !strings.HasPrefix(typ, "&") {
			code = name + " &" + typ // V keeps what it is given, which is a reference
		}
		return "variable", t.full(code)
	case sema.FieldObj:
		code = strings.TrimSuffix(code, " // field of "+owner(o))
		code, _, _ = strings.Cut(code, " = ")
		return "field", t.full(strings.TrimPrefix(strings.TrimPrefix(code, "pub "), "mut "))
	case sema.ConstObj:
		code, _, _ = strings.Cut(code, " = ")
		return "constant", t.full(strings.Replace(code, " C.", " ", 1))
	case sema.GlobalObj:
		return "global", t.full(code)
	case sema.EnumValueObj:
		return "enum value", code
	case sema.FnObj, sema.MethodObj:
		f, ok := typ.(*sema.Fn)
		if !ok {
			return "function", ""
		}
		return "function", "fn " + o.Name + params(o) + strings.TrimPrefix(sema.Format(f, nil), "fn ")
	case sema.StructObj, sema.EnumObj, sema.InterfaceObj, sema.SumObj, sema.AliasObj:
		return "type", t.declaration(o, code)
	}
	return "other", code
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
	return name + " " + typeWord.ReplaceAllStringFunc(typ, func(s string) string {
		if o := t.in.Pkg.Lookup(s); o != nil && o.Kind.IsType() && o.Pkg != t.in.World.Builtin {
			return o.Pkg.Name + "." + s
		}
		return s
	})
}

var (
	spaces     = regexp.MustCompile(`\s+`)
	longModule = regexp.MustCompile(`(?:\w+\.)+(\w+\.@?\w)`)
	reference  = regexp.MustCompile(`\b(byteptr|charptr)\b`)
	mutable    = regexp.MustCompile(`([(,] ?)mut (@?\w+) &?`)
)

// sameWords removes what V writes in one way and vlupus in another. V only writes the
// module of its own types sometimes; that of the others, without the path.
func (t *typesOf) sameWords(text string, modules ...string) string {
	text = strings.ReplaceAll(spaces.ReplaceAllString(text, " "), "fn(", "fn (")
	text = longModule.ReplaceAllString(text, "$1")
	for _, m := range append(modules, "main", t.in.Pkg.Name) {
		text = regexp.MustCompile(`(^|[^\w.])`+regexp.QuoteMeta(m)+`\.`).ReplaceAllString(text, "$1")
	}
	text = strings.NewReplacer("!void", "!", "?void", "?").Replace(text)
	text = reference.ReplaceAllStringFunc(text, func(s string) string {
		return map[string]string{"byteptr": "&u8", "charptr": "&char"}[s]
	})
	depth := 1
	if strings.HasPrefix(text, "fn ") { // its own parameters keep their names
		depth = 2
		text = mutable.ReplaceAllString(text, "$1$2 &")
	}
	return nameless(text, depth)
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
