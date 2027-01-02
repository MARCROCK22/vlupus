package sema

import (
	"path/filepath"
	"slices"
	"strings"
	"time"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V compiles but warns about: the use of what is deprecated, results that have
// to be used, names that hide others, parameters that nobody reads and values that fields have
// already without writing them.

// note reports what does not stop V. It follows from the rest of the file, so it waits until that
// has no syntax errors.
func (c *checker) note(n syntax.Node, sev Severity, code, msg string) {
	c.soft(func() { c.rule(n, sev, code, msg) })
}

// outdated reports at n the use of o, if its attributes say that it is deprecated. V does not look
// for it in generic functions.
func (c *checker) outdated(n syntax.Node, o *Object) {
	attrs := o.Attrs()
	if o.Kind == ConstObj && o.Unit != nil {
		attrs = constAttrs(o)
	}
	if len(attrs) > 0 && len(c.tparams) == 0 && c.ruled() {
		c.deprecated(n, o.Full(), attrs, o.Unit.File.Src)
	}
}

// constAttrs returns the attributes of the declaration that the constant o is in, which are those
// that V reads.
func constAttrs(o *Object) []*syntax.Attr {
	decls := o.Unit.File.Decls
	i, _ := slices.BinarySearchFunc(decls, o.Span.Pos(), func(d syntax.Stmt, off int) int { return d.End() - off })
	if i < len(decls) {
		if d, ok := decls[i].(*syntax.ConstDecl); ok {
			return d.Attrs
		}
	}
	return nil
}

// deprecated reports at n the use of something called name, which has these attributes in src.
func (c *checker) deprecated(n syntax.Node, name string, attrs []*syntax.Attr, src string) {
	rest, ok := attrAfter(attrs, src, "deprecated")
	if !ok {
		return
	}
	name, why := "`"+name+"`", attrValue(rest)
	if why != "" {
		why = ": " + why
	}
	rest, _ = attrAfter(attrs, src, "deprecated_after")
	since, today := attrValue(rest), time.Now().Format(time.DateOnly)
	if since == "" {
		c.note(n, Warning, "deprecated", name+" is deprecated"+why)
		return
	}
	day, err := time.Parse(time.DateOnly, since)
	last := day.AddDate(0, 0, project.Patience).Format(time.DateOnly)
	switch {
	case since > today:
		if err == nil {
			c.note(n, Notice, "deprecated", name+" will be deprecated after "+since+why)
		}
	case err != nil || today >= last:
		c.rule(n, Error, "deprecated", name+" is deprecated since "+since+", and V does not take it any more"+why)
	default:
		c.note(n, Warning, "deprecated", name+" is deprecated since "+since+", and V will not take it from "+last+" on"+why)
	}
}

// attrValue returns the value in what follows the name of an attribute, without its quotes.
func attrValue(rest string) string {
	rest, ok := strings.CutPrefix(strings.TrimLeft(rest, " \t"), ":")
	if !ok {
		return ""
	}
	rest = strings.TrimLeft(rest, " \t")
	raw := strings.HasPrefix(rest, "r'") || strings.HasPrefix(rest, `r"`)
	if raw {
		rest = rest[1:]
	}
	if rest == "" || rest[0] != '\'' && rest[0] != '"' {
		if i := strings.IndexAny(rest, ";]"); i >= 0 {
			rest = rest[:i]
		}
		return strings.TrimSpace(rest)
	}
	var b strings.Builder
	for i := 1; i < len(rest) && rest[i] != rest[0]; i++ {
		if rest[i] == '\\' && !raw && i+1 < len(rest) {
			i++
		}
		b.WriteByte(rest[i])
	}
	return b.String()
}

// oldCall reports a call of what is deprecated. What an interface asks for is not.
func (c *checker) oldCall(x *syntax.Call, o *Object) {
	if o.Lang != "" || len(o.Attrs()) == 0 || o.Owner != nil && o.Owner.Kind == InterfaceObj {
		return
	}
	c.outdated(calleeOf(x), o)
}

// calleeOf returns where the name of what x calls is.
func calleeOf(x *syntax.Call) syntax.Node {
	fn := x.Fn
	if i, ok := fn.(*syntax.Index); ok {
		fn = i.X
	}
	if s, ok := fn.(*syntax.Selector); ok {
		return s.Sel
	}
	return fn
}

// oldField reports the use at n of the field o of a value of type t. V finds those that the struct
// itself declares, and not in the main module.
func (c *checker) oldField(n syntax.Node, t Type, o *Object) {
	if len(o.Attrs()) == 0 || o.Kind != FieldObj || o.Pkg == nil || o.Pkg.Name == "main" {
		return
	}
	if s, ok := deref(t).(*Named); ok && len(s.Args) == 0 && o.Owner.Same(c.w.decl(c.pkg, s)) {
		c.outdated(n, o)
	}
}

// oldModule reports the import of a module that is deprecated.
func (c *checker) oldModule(im *Import, p *Package) {
	for _, u := range p.Units {
		if m := u.File.Module; m != nil && len(m.Attrs) > 0 && p != c.pkg {
			c.deprecated(im.span(), im.Path, m.Attrs, u.File.Src)
		}
	}
}

// oldInteger warns about n, the old name of a type of numbers. c can be nil.
func (c *checker) oldInteger(n *syntax.Ident, b *Basic) {
	if b != Usize && b != Isize || c == nil || n == c.branch {
		return
	}
	src := c.unit.File.Src
	if n.P > 0 && src[n.P-1] == '&' && int(n.E) < len(src) && src[n.E] == '(' { // V says nothing of `&usize(p)`
		return
	}
	now := "uint"
	if b == Isize {
		if now = "int"; c.unit.Module == "strconv" { // it still needs it
			return
		}
	}
	c.note(n, Warning, "deprecated", "`"+n.Name+"` is deprecated: use `"+now+"`")
}

// ofWidth records the use of b if it is an integer such as u24, which an editor does not know by its name. c can be nil.
func (c *checker) ofWidth(n *syntax.Ident, b *Basic) {
	if c != nil && b.ofWidth() {
		c.role(n, Integer, nil)
	}
}

// mustUse reports the statement x if it drops the result of a function that asks to use it.
func (c *checker) mustUse(x *syntax.Call) {
	if len(c.tparams) > 0 || c.silent() {
		return
	}
	for i := len(c.info.calls) - 1; i >= 0 && c.info.calls[i].Call.End() > x.Pos(); i-- {
		if call := c.info.calls[i]; call.Call == x {
			if call.Obj != nil && call.Obj.HasAttr("must_use") {
				c.note(calleeOf(x), Warning, "must-use", "the result of `"+call.Name+"` has to be used: assign it to `_` to drop it")
			}
			return
		}
	}
}

// hidesDeclared reports a variable with the name of a constant or of a function.
func (c *checker) hidesDeclared(id *syntax.Ident) {
	name := Plain(id.Name)
	if len(c.tparams) > 0 || !c.ruled() || strings.Contains(name, "__") {
		return
	}
	if o := c.pkg.Lookup(name); o != nil && o.Kind == ConstObj && o.Lang == "" && !o.Unsure {
		c.note(id, Warning, "hides", "`"+name+"` is already the name of a constant")
		return
	}
	if project.IsTest(filepath.Base(c.unit.Path)) {
		return
	}
	o := c.pkg.Function(name)
	if o == nil && strings.HasSuffix(c.unit.Path, ".vsh") { // scripts see the os module
		if p := c.w.Package(c.w.Resolve(c.unit, "os")); p != nil {
			o = p.Function(name)
		}
	}
	if o == nil {
		o = c.w.Builtin.Function(name)
	}
	if o != nil && (o.Pub || o.Pkg == c.pkg) && o.Lang == "" && !o.Unsure {
		c.note(id, Notice, "hides", "`"+name+"` is already the name of a function, which cannot be called where this variable is")
	}
}

// unread reports the parameters of d that nothing reads. Those of a public function are for others.
func (c *checker) unread(d *syntax.FnDecl, s *Scope) {
	if d.Pub || !c.ruled() || c.unit.File.Translated {
		return
	}
	src := c.unit.File.Src
	for _, o := range s.Vars {
		if o.Kind != ParamObj || o.used || o.Name[0] == '_' || d.Receiver != nil && o.Node == syntax.Node(d.Receiver) {
			continue
		}
		if strings.HasPrefix(d.Name.Name, "test_") && project.IsTest(filepath.Base(c.unit.Path)) || hasAttr(d.Attrs, src, "if") {
			return
		}
		i := slices.IndexFunc(d.Params, func(p *syntax.Param) bool { return p.Name != nil && p.Name.Span == o.Span })
		if i >= 0 && !c.mentions(d, d.Params[i]) {
			c.note(o.Span, Notice, "unused-parameter", "unused parameter `"+o.Name+"`: call it `_` or `_"+o.Name+"` if it has to be there")
		}
	}
}

// mentions reports whether the name of p is somewhere in its function d, whatever it is there, or
// what runs while compiling asks about its type.
func (c *checker) mentions(d *syntax.FnDecl, p *syntax.Param) bool {
	name, of := Plain(p.Name.Name), ""
	if id, ok := p.Type.(*syntax.Ident); ok {
		of = id.Name
	}
	found := false
	asks := func(comptime bool, n syntax.Node) bool { return comptime && of != "" && hasWord(c.text(n), of) }
	var look func(n syntax.Node) bool
	look = func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Ident:
			found = found || Plain(n.Name) == name
		case *syntax.Selector:
			syntax.Walk(n.X, look)
			return false
		case *syntax.Arg:
			syntax.Walk(n.X, look)
			return false
		case *syntax.Asm, *syntax.Sql:
			found = found || hasWord(c.text(n), name)
		case *syntax.ComptimeCall: // a template can name anything
			found = found || slices.Contains([]string{"tmpl", "html", "veb", "vweb"}, n.Name.Name)
		case *syntax.If:
			found = found || asks(n.Comptime, n)
		case *syntax.Match:
			found = found || asks(n.Comptime, n)
		case *syntax.ForIn:
			found = found || asks(n.Comptime, n.X)
		}
		return !found
	}
	syntax.Walk(d.Body, look)
	for _, x := range d.Contracts {
		syntax.Walk(x, look)
	}
	return found
}

// fieldNotes reports the fields of a struct with the value that they have without writing it, and
// the functions that are nothing until somebody gives them.
func (c *checker) fieldNotes(d *syntax.StructDecl, fields []*Object) {
	if d.Lang != "" || len(fields) == 0 || !c.ruled() {
		return
	}
	src := c.unit.File.Src
	schema := hasAttr(d.Attrs, src, "attribute") // where a value makes the field optional
	i := 0
	for _, f := range d.Fields {
		if f.Name == nil {
			continue
		}
		for i < len(fields) && fields[i].Node != syntax.Node(f) {
			i++
		}
		if i == len(fields) {
			return
		}
		t := fields[i].Type
		if f.Default == nil {
			if _, ok := c.under(t).(*Fn); ok && !c.unit.File.Translated && !hasAttr(f.Attrs, src, "required") {
				c.note(f.Name, Warning, "uninitialized", "calling `"+f.Name.Name+"` before it has a value crashes: make it `?fn`, or give it `@[required]` or a value")
			}
			continue
		}
		text, same := c.text(f.Default), false
		switch text {
		case "0":
			u := c.under(t)
			same = !schema && isNumber(u) && !isFloat(u) && u != Char
		case "''", `""`, "r''", `r""`:
			same = !schema && c.under(t) == String
		case "false":
			same = !schema && c.under(t) == Bool
		case "none":
			_, same = c.under(t).(*Option)
		}
		if same {
			c.note(f.Default, Warning, "needless", "`"+f.Name.Name+"` is `"+text+"` already without writing it")
		}
	}
}

// emptyInterfaces reports the fields of a literal of the struct o that are interfaces and get no
// value. V does not look at one that is going to be an interface itself, or a part of it.
func (c *checker) emptyInterfaces(x *syntax.StructLit, o *Object, want Type) {
	if x.Type == nil || len(c.tparams) > 0 || !c.ruled() || o.Unsure {
		return
	}
	for _, f := range x.Fields {
		if f.Name == nil {
			return
		}
	}
	for _, f := range c.w.info(o).fields {
		n, ok := f.Type.(*Named)
		if !ok || !c.isKind(n, InterfaceObj) {
			continue
		}
		if d, ok := f.Node.(*syntax.Field); !ok || d.Default != nil || f.HasAttr("required") ||
			slices.ContainsFunc(x.Fields, func(a *syntax.Arg) bool { return Plain(a.Name.Name) == f.Name }) {
			continue
		}
		if want != nil && c.isKind(deref(c.under(want)), InterfaceObj) || strings.HasPrefix(c.unit.File.Src[x.End():], ".") {
			return
		}
		c.note(x.Type, Notice, "uninitialized", "the interface `"+f.Name+"` of `"+o.Name+"` has no value here, and using it crashes")
	}
}
