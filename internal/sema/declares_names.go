package sema

import (
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has the names that V keeps for itself, and what a declaration for another language, or
// one that only describes attributes, cannot be.

// inMain reports whether the file is of a program, whose names V does not tell apart from its own.
func (c *checker) inMain() bool { return c.unit.Module == "main" || c.unit.Module == "" }

// isOwnType reports whether name is that of a type of the language.
func isOwnType(name string) bool {
	switch name {
	case "map", "array", "nil", "none", "void", "i128", "u128":
		return true
	case "any", "byte", "thread":
		return false
	}
	b := basics[name]
	return b != nil && b.Name == name && b != IntLit && b != FloatLit
}

// takenFn reports a function with the name of one of V.
func (c *checker) takenFn(d *syntax.FnDecl) {
	if d.Lang != "" && len(d.TypeParams) > 0 {
		c.foreignParams(d.Name)
	}
	if d.Lang != "" || d.Receiver != nil || d.Static != nil || d.Comptime || !c.inMain() || !c.ruled() {
		return
	}
	name := Plain(d.Name.Name)
	if isOwnType(name) {
		c.rule(d.Name, Error, "name", "`"+name+"` is a type of V: give the function another name")
		return
	}
	if o := c.w.Builtin.Function(name); o != nil && !o.Unsure && o.Lang == "" && name != "new_map" && !o.Pkg.every {
		c.rule(d.Name, Error, "redefined", "`"+name+"` is already a function of V: give this one another name")
	}
}

// takenType reports a type with the name of one of V.
func (c *checker) takenType(id *syntax.Ident, lang string, params []*syntax.Ident) {
	if lang != "" {
		if len(params) > 0 {
			c.foreignParams(id)
		}
		return
	}
	if !c.inMain() || !c.ruled() {
		return
	}
	name := Plain(id.Name)
	if !isOwnType(name) {
		o := c.w.Builtin.Lookup(name)
		if o == nil || !o.Kind.IsType() || o.Unsure || o.Lang != "" || o.Pkg.every {
			return
		}
	}
	c.rule(id, Error, "redefined", "`"+name+"` is already a type of V: give this one another name")
}

// foreignParams reports type parameters in what is declared of C or JS.
func (c *checker) foreignParams(id *syntax.Ident) {
	if c.ruled() {
		c.rule(id, Error, "type-parameter", "what is declared of another language cannot have type parameters")
	}
}

// isSchema reports whether o is a struct that only describes an attribute, which has no values.
func (c *checker) isSchema(o *Object) bool {
	return o != nil && o.Kind == StructObj && o.HasAttr("attribute")
}

// noSchema reports a type argument x, of type t, that is one of those.
func (c *checker) noSchema(x syntax.Expr, t Type) {
	if n, ok := t.(*Named); ok && c.info != nil && c.isSchema(c.w.decl(c.pkg, n)) && c.ruled() {
		c.errorf(x, "type-parameter", "`"+c.fmt(t)+"` only describes an attribute: it cannot be a type argument")
	}
}

// memberRules reports what the fields of an interface cannot have.
func (c *checker) memberRules(d *syntax.InterfaceDecl) {
	for _, f := range d.Fields {
		if f.Name != nil && f.Default != nil && c.ruled() {
			c.rule(f.Default, Error, "misplaced", "a field of an interface has no value: each type that implements it gives its own")
		}
	}
	for _, m := range d.Methods {
		if id, ok := m.Ret.(*syntax.Ident); ok && strings.HasPrefix(c.unit.File.Src[id.E:], "(") && c.ruled() {
			c.rule(id, Error, "undefined", "each method of an interface goes in its own line: V takes `"+id.Name+"` for what the one before returns")
		}
	}
}

// withoutBody reports x if it is a function literal that has none.
func (c *checker) withoutBody(x syntax.Expr) {
	if _, ok := x.(*syntax.FnType); ok && c.ruled() {
		c.errorf(x, "body", "this function has no body: add one, as in `fn () { ... }`")
	}
}

// isOwnName reports whether name is that of this module, and it says so.
func (c *checker) isOwnName(name string) bool { return name == c.pkg.Name && c.unit.File.Module != nil }

// reserves reports whether V keeps for itself the name of this module in its files: it does not in
// those of a module that is inside of others.
func (c *checker) reserves() bool {
	return filepath.Base(filepath.Dir(c.unit.Path)) != c.pkg.Name || c.w.Top(c.unit)
}

// ownModule reports a variable with a name that modules have.
func (c *checker) ownModule(id *syntax.Ident) {
	c.notPrefixed(id)
	if name := Plain(id.Name); c.isOwnName(name) && c.ruled() && c.reserves() {
		c.rule(id, Error, "redefined", "`"+name+"` is the name of this module: use another one")
	}
}

// notPrefixed reports a name such as `os__x` where `os` is imported: V makes them for what modules
// have.
func (c *checker) notPrefixed(id *syntax.Ident) {
	prefix, _, ok := strings.Cut(Plain(id.Name), "__")
	if !ok || prefix == "" || !c.ruled() {
		return
	}
	if prefix == "builtin" || slices.ContainsFunc(c.unit.Imports, func(im Import) bool {
		return len(im.guards) == 0 && (im.Name == prefix || im.Path[strings.LastIndexByte(im.Path, '.')+1:] == prefix)
	}) {
		c.rule(id, Error, "name", "the names that begin with `"+prefix+"__` are for V, as `"+prefix+"` is a module")
	}
}

// notItself reports the import d of the same module, or of another with the name that it has.
func (c *checker) notItself(d *syntax.ImportDecl, im *Import) {
	switch {
	case im.Path != c.pkg.Name && im.Name != c.pkg.Name, c.unit.File.Module == nil, !c.ruled(), !c.reserves():
	case im.Path == c.pkg.Name:
		c.rule(im.span(), Error, "import", "a module does not import another with its own name")
	default:
		at := d.Path[len(d.Path)-1]
		if d.Alias != nil {
			at = d.Alias
		}
		c.rule(at, Error, "import", "`"+im.Name+"` is the name of this module: give another one to what is imported, with `as`")
	}
}
