package ide

import (
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"unicode"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// draft is a text to insert, with places to go to for the editors that have them.
type draft struct {
	plain, snippet strings.Builder
	stops          int
	ended          bool
}

var escapes, escapesInside = strings.NewReplacer(`\`, `\\`, `$`, `\$`), strings.NewReplacer(`\`, `\\`, `$`, `\$`, `}`, `\}`)

func (d *draft) add(text string) {
	d.plain.WriteString(text)
	d.snippet.WriteString(escapes.Replace(text))
}

// stop adds a place to go to, with a text that what is typed there replaces.
func (d *draft) stop(text string) {
	d.stops++
	d.plain.WriteString(text)
	n := strconv.Itoa(d.stops)
	if text == "" {
		d.snippet.WriteString("$")
		d.snippet.WriteString(n)
		return
	}
	for _, part := range []string{"${", n, ":", escapesInside.Replace(text), "}"} {
		d.snippet.WriteString(part)
	}
}

// each adds a place for each of some values.
func (d *draft) each(values []string) {
	for i, value := range values {
		if i > 0 {
			d.add(", ")
		}
		d.stop(value)
	}
}

// end makes this the last place to go to, instead of the end of the text.
func (d *draft) end() {
	d.ended = true
	d.snippet.WriteString("$0")
}

// body adds a block, where the cursor stays.
func (d *draft) body() {
	d.add("{\n\t")
	d.end()
	d.add("\n}")
}

// into makes it insert the draft.
func (d *draft) into(it *Item) {
	it.Insert = d.plain.String()
	if d.ended {
		it.Snippet = d.snippet.String()
	} else if d.stops > 0 {
		it.Snippet = d.snippet.String() + "$0"
	}
}

// pen writes types and values as a file has to at a place. Nothing that V would refuse there
// comes out of it.
type pen struct {
	*view
	params  []string // the type parameters that there are
	imports []string // the modules that the file has to import for what is written
	stuck   bool     // it needs a module that the file cannot import
}

func (v *view) pen(at int) *pen { return &pen{view: v, params: v.in.TypeParamsAt(at)} }

// edits returns the change that adds the imports.
func (p *pen) edits() []Edit {
	if len(p.imports) == 0 {
		return nil
	}
	return []Edit{importEdit(p.in.Unit.Whole().File, p.imports...)}
}

// Module returns what the file calls the module of t. If it does not import it, it will.
func (p *pen) Module(t *sema.Named) string {
	name := p.in.Pkg.Module(t)
	if name == "" || name == "C" || name == "JS" {
		return name
	}
	w, u := p.in.World, p.in.Unit
	for _, im := range u.Imports {
		if w.Resolve(u, im.Path) != t.Pkg {
			continue
		}
		for _, s := range im.Decl.Syms {
			if sema.Plain(s.Name) == t.Name {
				return ""
			}
		}
		if im.Name != "_" {
			return im.Name
		}
	}
	if name == "os" && strings.HasSuffix(u.Path, ".vsh") {
		return name
	}
	dir := filepath.Dir(p.file.Path)
	for _, m := range p.s.Modules(dir) {
		if m.Dir != t.Pkg || p.out(m) {
			continue
		}
		name := m.Name()
		if slices.Contains(p.imports, m.Path) {
			return name
		}
		if name == u.Module || slices.ContainsFunc(u.Imports, func(im sema.Import) bool { return im.Name == name }) ||
			slices.ContainsFunc(p.imports, func(path string) bool { return path == name || strings.HasSuffix(path, "."+name) }) || declares(u.Whole().File.Src, name) {
			break
		}
		p.imports = append(p.imports, m.Path)
		return name
	}
	p.stuck = true
	return name
}

// declares reports whether a function of src seems to have a variable or a parameter called name.
// V does not take it next to a module with that name.
func declares(src, name string) bool {
	for at := 0; ; at += len(name) {
		i := strings.Index(src[at:], name)
		if i < 0 {
			return false
		}
		at += i
		before, after := src[strings.LastIndexByte(src[:at], '\n')+1:at], src[at+len(name):]
		if before != "" && (isWord(before[len(before)-1]) || before[len(before)-1] == '.') || after != "" && isWord(after[0]) {
			continue
		}
		before, after = strings.TrimSpace(before), strings.TrimLeft(after, " ")
		if strings.HasPrefix(after, ":=") || before == "" && strings.HasPrefix(after, ",") {
			return true
		}
		if after == "" || strings.HasPrefix(after, ".") || strings.HasPrefix(after, ":") {
			continue
		}
		if before != "" && strings.ContainsRune("(,|[", rune(before[len(before)-1])) || strings.HasSuffix(before, "mut") || strings.HasSuffix(before, "for") {
			return true
		}
	}
}

// own reports whether the file is part of m. A program or a test next to it may not be.
func (v *view) own(m project.Module) bool {
	p := v.in.Pkg
	return m.Dir == p.Dir && (p.Key == p.Dir || p.Base != nil)
}

// out reports whether the file cannot import m.
func (v *view) out(m project.Module) bool {
	r := &project.Resolver{Config: v.s.Config, FS: v.s}
	return v.own(m) || r.Hidden(filepath.Dir(v.file.Path), m)
}

// typ writes a type, "" if the file cannot.
func (p *pen) typ(t sema.Type) string {
	if !sema.Known(t, p.params...) {
		return ""
	}
	text := sema.Spell(t, p)
	if p.stuck {
		return ""
	}
	return text
}

// opened writes the beginning of a value of type t, such as [2]int{, "" if the file cannot. In
// [2]fn () int{ V reads a function, and it does not take [2]struct{}.
func (p *pen) opened(t sema.Type) string {
	if list, ok := t.(*sema.Fixed); ok {
		if sema.NameOf(list.Elem) == "struct" || p.in.World.Valueless(p.in.Pkg, list.Elem) { // it needs an `init:`
			return ""
		}
	}
	name := p.typ(t)
	if bare, packed := strings.CutSuffix(name, "}"); packed { // [8]u7{packed: true}
		return bare
	}
	if name != "" {
		return name + "{"
	}
	return ""
}

// value writes the beginning of a value of type t in d, with the cursor where the rest of it
// goes. It is false for what can be anything, such as a number or a text.
func (p *pen) value(d *draft, t sema.Type) bool {
	w, pkg := p.in.World, p.in.Pkg
	switch u := w.Under(pkg, t).(type) {
	case *sema.Option:
		if _, alias := u.Elem.(*sema.Named); alias { // V does not take a reference for one with a name
			if _, ref := w.Under(pkg, u.Elem).(*sema.Pointer); ref {
				return false
			}
		}
		return p.value(d, u.Elem)
	case *sema.Pointer:
		if _, ok := w.Under(pkg, u.Elem).(*sema.Named); ok {
			d.add("&")
			return p.literal(d, u.Elem, 0)
		}
	case *sema.Array:
		d.add("[")
		d.stop("")
		d.add("]")
		return true
	case *sema.Map:
		d.add("{")
		d.stop("")
		d.add("}")
		return true
	case *sema.Fixed:
		name := p.opened(t)
		d.add(name)
		d.stop("")
		d.add("}")
		return name != ""
	case *sema.Named:
		return p.literal(d, t, 0)
	}
	return false
}

// literal writes one of the struct t, with the fields that V asks for. It is false if t is
// another thing, or if the file cannot make one.
func (p *pen) literal(d *draft, t sema.Type, depth int) bool {
	w, pkg := p.in.World, p.in.Pkg
	alias, o := w.DeclOf(pkg, t), w.DeclOf(pkg, w.Under(pkg, t))
	_, named := w.Under(pkg, t).(*sema.Named)
	if !named || o == nil || o.Kind != sema.StructObj || !makes(pkg, o) || !p.in.Unit.Sees(w, pkg, t, o) || !p.in.Unit.Sees(w, pkg, t, alias) {
		return false
	}
	name := p.typ(t)
	if name == "" {
		return false
	}
	d.add(name + "{")
	needs := w.Needs(pkg, t, nil)
	for i, m := range needs {
		value := p.zero(m.Type, depth+1)
		if value == "" || m.Obj != nil && !p.in.Unit.Sets(w, pkg, t, m.Obj) {
			return false
		}
		if o.Name == "struct" && strings.ContainsFunc(m.Name, unicode.IsUpper) { // V takes the names in C of a field, but not written there
			return false
		}
		if i > 0 {
			d.add(", ")
		}
		d.add(literalName(m) + ": ")
		d.stop(value)
	}
	if len(needs) == 0 {
		d.stop("")
	}
	d.add("}")
	return true
}

// said returns the type of x for what is written with it: Box[T] in a branch where a $if tells what
// T is.
func (v *view) said(x syntax.Expr) sema.Type { return said(v.in.WrittenType(x), v.in.TypeOf(x)) }

// said chooses between the type that the code says, if it is not nil, and the one that is known. A T
// alone has no members but those of what is known.
func said(written, known sema.Type) sema.Type {
	of := written
	if t, ok := sema.AsType(written); ok {
		of = t
	}
	if _, alone := sema.Strip(of).(*sema.TypeParam); written == nil || alone {
		return known
	}
	return written
}

// makes reports whether V takes a literal of the struct o in a package. After a name in lower case,
// it reads a block.
func makes(pkg *sema.Package, o *sema.Object) bool {
	name := o.Lang != "" || o.Name == "struct" || unicode.IsUpper(rune(o.Name[0]))
	return name && !o.HasAttr("attribute") && (!o.HasAttr("noinit") || pkg.SameModule(o.Pkg))
}

// literalName returns the name of a field as a literal has it.
func literalName(m sema.Member) string {
	if m.Obj != nil && m.Obj.Name == m.Name {
		return m.Obj.Spelled()
	}
	return m.Name
}

// returned writes an empty value for each thing that a function gives, nil if one of them has none. unsafe tells that the
// function is `@[unsafe]`.
func (p *pen) returned(ret sema.Type, unsafe bool) (out []string) {
	values, write := []sema.Type{ret}, func(t sema.Type) string { return p.zero(t, 0) }
	if t, ok := ret.(*sema.Tuple); ok { // V does not tell them which type they have
		values, write = t.Elems, p.typed
	}
	for _, t := range values {
		value := write(t)
		_, named := p.in.World.Under(p.in.Pkg, t).(*sema.Named)
		if value == "" || value == null && (named || !unsafe && !p.in.Unit.ReturnsNull(p.in.World, p.in.Pkg, t)) { // V does not return nil as an interface
			return nil
		}
		out = append(out, value)
	}
	return out
}

const null = "unsafe { nil }"

// typed is zero for where V does not know which type is expected.
func (p *pen) typed(t sema.Type) string {
	value := p.zero(t, 0)
	if value == "[]" {
		value = "{}"
	}
	if value != "{}" && !strings.HasPrefix(value, ".") {
		return value
	}
	name := p.typ(p.in.World.Under(p.in.Pkg, t))
	if name == "" {
		return ""
	}
	return name + value
}

// zero writes an empty value of a type, "" if there is none that is known.
func (p *pen) zero(t sema.Type, depth int) string {
	w, pkg := p.in.World, p.in.Pkg
	switch u := w.Under(pkg, t).(type) {
	case *sema.Basic:
		switch u {
		case sema.Bool:
			return "false"
		case sema.String:
			return "''"
		case sema.Voidptr, sema.Byteptr, sema.Charptr:
			return null
		case sema.Void, sema.Nil, sema.None:
			return ""
		}
		return "0"
	case *sema.Pointer:
		if len(w.Needs(pkg, u.Elem, nil)) == 0 {
			if d := (&draft{}); p.literal(d, u.Elem, depth) {
				return "&" + d.plain.String()
			}
		}
		return null
	case *sema.Fn:
		return null
	case *sema.Option:
		if t == sema.Type(u) { // V does not take it for an alias
			return "none"
		}
	case *sema.Array:
		return "[]"
	case *sema.Map:
		return "{}"
	case *sema.Fixed, *sema.Chan:
		if name := p.opened(t); name != "" {
			return name + "}"
		}
	case *sema.Named:
		o := w.DeclOf(pkg, u)
		if o == nil || o.Lang != "" {
			return ""
		}
		switch o.Kind {
		case sema.EnumObj:
			if name := p.typ(u); o.HasAttr("flag") && name != "" && !strings.Contains(name, ".") { // V does not know that of another module
				return name + ".zero()"
			}
			if all := w.MembersOf(o); len(all) > 0 {
				return "." + all[0].Spelled()
			}
		case sema.InterfaceObj:
			if o.Name == "IError" && o.Pkg == w.Builtin {
				return "error('')"
			}
			return null
		case sema.SumObj:
			name := p.typ(t)
			if name == "" || !p.in.Unit.Sees(w, pkg, t, o) {
				return ""
			}
			if all := w.MembersOf(o); len(all) > 0 {
				if i := slices.IndexFunc(all, func(v *sema.Object) bool { return v.Type == sema.Void }); i >= 0 {
					return name + "." + all[i].Spelled()
				}
				return ""
			}
			if all := w.Variants(o); len(all) > 0 && len(w.Needs(pkg, all[0], nil)) == 0 { // it is an empty one of these
				return name + "{}"
			}
		case sema.StructObj:
			if d := (&draft{}); depth < 4 && p.literal(d, t, depth) {
				return d.plain.String()
			}
		}
	}
	return ""
}
