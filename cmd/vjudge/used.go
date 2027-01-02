package main

import (
	"regexp"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// V says nothing about most of what no code uses. What is written there is compared with its
// text, and for the rest, such as the type of a constant, an error made on purpose uses it, in
// a function at the end of the file: `fn judge__use_1(mut x Foo) { judge__1(x.field, ..) }`.

// using is the code of such a function: what it takes, what it uses, and where the name is
// in that.
type using struct {
	takes, code string
	name        int
}

// asWritten returns a function, a field or a type as the text of its declaration has it, in
// the way in which words shows them, and "" for the rest.
func asWritten(o *sema.Object) string {
	if o.Unit == nil {
		return ""
	}
	text := func(n syntax.Node) string {
		return note.ReplaceAllString(o.Unit.File.Src[n.Pos():n.End()], "")
	}
	switch d := o.Node.(type) {
	case *syntax.Field:
		if d.Name != nil && d.Type != nil {
			return o.Name + " " + text(d.Type)
		}
	case *syntax.StructDecl:
		return "struct " + o.Name
	case *syntax.EnumDecl:
		return "enum " + o.Name
	case *syntax.InterfaceDecl:
		return "interface " + o.Name
	case *syntax.TypeDecl:
		var list []string
		for _, v := range d.Variants {
			list = append(list, text(v))
		}
		return "type " + o.Name + " = " + strings.Join(list, " | ")
	case *syntax.FnDecl:
		var list []string
		for _, p := range d.Params {
			typ := text(p.Type)
			switch {
			case p.Kind == syntax.KwShared:
				typ = "shared " + typ
			case p.Mut:
				typ = reference(typ)
				if strings.HasPrefix(typ, "?") {
					typ = "&" + typ
				}
			}
			if p.Name != nil && p.Kind == syntax.KwShared {
				typ = "shared " + strings.TrimPrefix(p.Name.Name, "@") + strings.TrimPrefix(typ, "shared")
			} else if p.Name != nil {
				typ = strings.TrimPrefix(p.Name.Name, "@") + " " + typ
			}
			list = append(list, typ)
		}
		out := "fn " + o.Name + params(o) + "(" + strings.Join(list, ", ") + ")"
		if d.Ret != nil {
			out += " " + text(d.Ret)
		}
		return out
	}
	return ""
}

// useOf returns how to use what o declares, and false for what depends on type parameters
// or has no value.
func useOf(o *sema.Object) (u using, ok bool) {
	if o == nil || o.Unit == nil {
		return u, false
	}
	src := o.Unit.File.Src
	name, lang := src[o.Span.P:o.Span.E], ""
	of := func(owner *sema.Object) (string, bool) { // the name of a type, if it has one for all the file
		if owner == nil || owner.Unit != o.Unit || len(owner.TypeParams()) > 0 || owner.Name == "" {
			return "", false
		}
		for _, n := range o.Unit.File.PathTo(int(owner.Span.P)) {
			if _, inside := n.(*syntax.Block); inside {
				return "", false
			}
		}
		if owner.Lang != "" {
			return owner.Lang + "." + owner.Name, true
		}
		return src[owner.Span.P:owner.Span.E], true
	}
	member := func(owner string) using { return using{"mut x " + owner, "x." + name, len("x.")} }
	switch d := o.Node.(type) {
	case *syntax.ConstSpec:
		if lang = d.Lang; d.Static != nil {
			return using{"", d.Static.Name + "." + name, len(d.Static.Name) + 1}, true
		}
	case *syntax.GlobalSpec:
		lang = d.Lang
	case *syntax.Field:
		owner, ok := of(o.Owner)
		return member(owner), ok && o.Kind == sema.FieldObj
	case *syntax.EnumField:
		owner, ok := of(o.Owner)
		return using{"", "[int(" + owner + "." + name + ") - " + strconv.Itoa(below) + "]u8{}", len("[int(" + owner + ".")}, ok
	case *syntax.FnDecl:
		switch {
		case len(d.TypeParams) > 0 || d.Name == nil || !plain.MatchString(name):
			return u, false
		case d.Static != nil:
			owner := src[d.Static.Pos():d.Static.End()]
			return using{"", owner + "." + name, len(owner) + 1}, true
		case o.Kind == sema.MethodObj:
			owner, ok := of(o.Owner)
			if d.Receiver != nil && o.Owner != nil && len(o.Owner.TypeParams()) == 0 { // the type may be in another file
				owner, ok = strings.TrimLeft(src[d.Receiver.Type.Pos():d.Receiver.Type.End()], "&?"), true
			}
			return member(owner), ok
		}
		lang = d.Lang
	default:
		return u, false
	}
	if lang != "" {
		lang += "."
	}
	return using{"", lang + name, len(lang)}, true
}

var (
	plain   = regexp.MustCompile(`^@?\w+$`)
	section = regexp.MustCompile(`(?:^|[\s{;])(pub mut|pub module_mut|pub|mut|module mut|module|__global)\s*:`)
	ofField = regexp.MustCompile(`(?:^|[\s{;])(pub mut|pub module_mut|pub|mut)\s+$`)
	note    = regexp.MustCompile(`//.*|(?s:/\*.*?\*/)`)
	inside  = regexp.MustCompile(`\{[^{}]*\}`)
	number  = regexp.MustCompile(` = (?:.* \()?(-?\d+)\)?$`)
)

// below makes the length of an array negative, which is an error that tells the number.
const below = 1_000_000_000

// numberOf judges the number of a value of an enum. says is what V tells of it, less that.
func numberOf(ours, says string) verdict {
	m := number.FindStringSubmatch(ours)
	n, err := strconv.Atoi(says)
	if m == nil || err != nil {
		return verdict{}
	}
	if v := strconv.Itoa(n + below); v != m[1] {
		return verdict{wrong, "enum value: another number", ours + ", V says " + v}
	}
	return verdict{state: right, what: "enum value"}
}

// access returns the words that say who can use a field, by the text above it or before it.
func access(o *sema.Object) string {
	brace := o.Span.P
	switch d := o.Owner.Node.(type) {
	case *syntax.StructDecl:
		brace = d.LBrace
	case *syntax.InterfaceDecl:
		brace = d.LBrace
	}
	src := note.ReplaceAllString(o.Unit.File.Src[brace:o.Span.P], "")
	for old := ""; old != src; { // a struct inside has sections of its own
		old, src = src, inside.ReplaceAllString(src, "")
	}
	list := section.FindAllStringSubmatch(src, -1)
	if m := ofField.FindStringSubmatch(src); m != nil { // before its name, instead of those of the section
		list = append(list, m)
	}
	if len(list) == 0 {
		return ""
	}
	switch last := list[len(list)-1][1]; last {
	case "__global", "pub module_mut":
		return "pub mut "
	case "module", "module mut":
		return strings.TrimPrefix(last+" ", "module ")
	default:
		return last + " "
	}
}
