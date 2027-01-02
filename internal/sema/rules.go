package sema

import (
	"math"
	"math/bits"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of the names that the code gives, and of what a declaration has
// apart from its types.

// rule reports what is wrong with how the code is written, whatever its types are: only the
// first time that a generic function is read. V asks nothing of this of its module builtin.
func (c *checker) rule(n syntax.Node, sev Severity, code, msg string) {
	if c.given == nil && c.raw == nil && c.unit.Module != "builtin" && !strings.HasPrefix(c.unit.Module, "builtin.") {
		c.report(n, sev, code, msg)
	}
}

// unlimitedBody reports whether the code is in a function with a type parameter that has no
// constraint, whose body V leaves to the calls.
func (c *checker) unlimitedBody() bool {
	return slices.ContainsFunc(c.tparams, func(p string) bool { return c.limits[p] == nil })
}

// lower reports a name of what is not a type that has capital letters or begins with `_`.
func (c *checker) lower(id *syntax.Ident, what string) {
	name := Plain(id.Name)
	if name == "" || c.unit.File.Translated || strings.HasPrefix(name, "__v_") || strings.HasPrefix(name, "__internal_symbol_") || strings.HasPrefix(name, "_str_") {
		return
	}
	if c.unit.File.Generated { // what writes code has names of its own
		why := ""
		switch {
		case what == "module" || name == "_":
		case isCapital(name[0]):
			why = "begin with a capital letter: only those of types do"
		case strings.Contains(name, "__"):
			why = "have `__`, which V joins names with in C"
		case len(name) > 1 && name[0] == '_' && isCapital(name[1]):
			why = "begin with `_` and a capital letter: C keeps those names for itself"
		case temporary(name):
			why = "be `" + name + "`: V gives such names to what it needs in C"
		}
		if why != "" {
			c.rule(id, Error, "name", "the name of a "+what+" cannot "+why)
		}
		return
	}
	switch {
	case hasCapital(name):
		c.rule(id, Error, "name", "the name of a "+what+" has no capital letters: `"+snake(name)+"`")
	case len(name) > 1 && name[0] == '_':
		c.rule(id, Error, "name", "the name of a "+what+" cannot begin with `_`")
	}
}

// temporary reports whether name is as those that V gives to variables in C, such as `_t1`.
func temporary(name string) bool {
	rest := strings.TrimLeft(strings.TrimPrefix(name, "_"), "abcdefghijklmnopqrstuvwxyz")
	return name[0] == '_' && rest != "" && strings.Trim(rest, "0123456789") == ""
}

func hasCapital(name string) bool {
	return strings.ContainsFunc(name, func(r rune) bool { return r >= 'A' && r <= 'Z' })
}

// snake writes a name with `_` between its words, and no capital letters.
func snake(name string) string {
	var b strings.Builder
	for i := 0; i < len(name); i++ {
		if isCapital(name[i]) && i > 0 && name[i-1] != '_' && (!isCapital(name[i-1]) || i+1 < len(name) && name[i+1] >= 'a' && name[i+1] <= 'z') {
			b.WriteByte('_')
		}
		b.WriteByte(name[i])
	}
	return strings.TrimLeft(strings.ToLower(b.String()), "_")
}

func isCapital(b byte) bool { return b >= 'A' && b <= 'Z' }

// capitalized is for names that may not be written yet.
func capitalized(name string) bool { return name != "" && isCapital(name[0]) }

// capital reports the name of a type that does not begin with a capital letter.
func (c *checker) capital(id *syntax.Ident, what string) {
	if f := c.unit.File; f.Generated && !f.Translated && id != nil {
		switch name := Plain(id.Name); {
		case strings.Contains(name, "__"):
			c.rule(id, Error, "name", "the name of "+what+" cannot have `__`, which V joins names with in C")
		case strings.HasSuffix(name, "_"):
			c.rule(id, Error, "name", "the name of "+what+" cannot end with `_`: V adds `__` to it in C")
		case c.w.Builtin.Function(name) != nil:
			c.rule(id, Error, "name", "`"+name+"` is a function of V: give "+what+" another name")
		}
		return
	} else if f.Generated || f.Translated || id == nil {
		return
	}
	if name := Plain(id.Name); name != "" && !isCapital(name[0]) && basicType(name) == nil {
		c.rule(id, Error, "name", "the name of "+what+" begins with a capital letter")
		return
	}
	c.notBrought(id)
}

// notBrought reports the name of a declaration that an import of the file brings already, which
// V only looks at in the main module.
func (c *checker) notBrought(id *syntax.Ident) {
	if c.unit.Module != "main" {
		return
	}
	for _, im := range c.unit.Imports {
		if len(im.guards) == 0 && im.Decl != nil && slices.ContainsFunc(im.Decl.Syms, func(s *syntax.Ident) bool { return s.Name == id.Name && s.Name != "" }) {
			c.rule(id, Error, "redefined", "`"+id.Name+"` is brought by `import "+im.Path+"` already")
			return
		}
	}
}

// reserved are the types of the language that nothing else can be called as.
var reserved = []string{"bool", "char", "i8", "i16", "i32", "int", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "map", "string", "rune",
	"thread", "uint", "isize", "voidptr"}

// notReserved reports whether a name can be that of a variable.
func (c *checker) notReserved(id *syntax.Ident) bool {
	if name := Plain(id.Name); slices.Contains(reserved, name) {
		c.rule(id, Error, "name", "`"+name+"` is a type, and nothing else can have its name")
		return false
	}
	return true
}

// notImported reports a name that a module which the file imports has already.
func (c *checker) notImported(id *syntax.Ident) {
	name := Plain(id.Name)
	if c.isOwnName(name) { // the import is wrong
		return
	}
	for _, im := range c.unit.Imports {
		if im.Name == name && len(im.guards) == 0 && name != "_" {
			c.rule(id, Error, "redefined", "`"+name+"` is already the name of a module that is imported")
			return
		}
	}
}

// nameOf reports what V does not let a variable be called. free tells that it can have the name of a type: V does not look at that
// where one call gives several values, nor at what depends on the variable of a `$for`.
func (c *checker) nameOf(id *syntax.Ident, free bool) {
	if Plain(id.Name) == "_" || c.receiving || c.unlimitedBody() { // V does not look at those of a select
		return
	}
	c.notImported(id)
	c.ownModule(id)
	if !free {
		c.notReserved(id)
	}
	c.lower(id, "variable")
}

// importRules reports what is wrong with where an import is, and with the name that it gives.
func (c *checker) importRules(d *syntax.ImportDecl, im *Import) {
	for _, s := range c.unit.File.Decls {
		if s == syntax.Stmt(d) {
			break
		}
		switch s.(type) {
		case *syntax.ModuleDecl, *syntax.ImportDecl, *syntax.EmptyStmt, *syntax.ComptimeIfDecl, *syntax.HashStmt:
			continue
		}
		if len(im.guards) == 0 {
			c.rule(syntax.Span{P: d.P, E: d.P + 6}, Error, "import", "the imports go before the declarations")
		}
		break
	}
	if last := d.Path[len(d.Path)-1]; d.Alias != nil && d.Alias.Name == last.Name {
		c.rule(d.Alias, Error, "import", "`"+last.Name+"` is the name that it has already without `as`")
	}
	c.notItself(d, im)
	if im.Name == "_" {
		return
	}
	for _, other := range c.unit.Imports {
		if other.Decl == d {
			break
		}
		if other.Name == im.Name && len(other.guards) == 0 && len(im.guards) == 0 {
			c.rule(im.span(), Error, "import", "`"+im.Name+"` is already imported")
			return
		}
	}
	for i, s := range d.Syms {
		if slices.Contains(reserved, s.Name) {
			c.rule(s, Error, "import", "`"+s.Name+"` is a type, and nothing else can have its name: call `"+im.Name+"."+s.Name+"`")
			continue
		}
		named := func(x *syntax.Ident) bool { return x.Name == s.Name && s.Name != "" }
		if slices.ContainsFunc(d.Syms[:i], named) || slices.ContainsFunc(c.unit.Imports, func(other Import) bool {
			return other.Decl != nil && other.Decl.Pos() < d.Pos() && len(other.guards) == 0 && len(im.guards) == 0 && slices.ContainsFunc(other.Decl.Syms, named)
		}) {
			c.rule(s, Error, "import", "`"+s.Name+"` is already imported")
		}
	}
}

// special reports what the functions that V calls by itself cannot have.
func (c *checker) special(d *syntax.FnDecl, ret Type) {
	if d.Receiver != nil || d.Static != nil || d.Lang != "" {
		return
	}
	gives := d.Ret != nil && ret != Void
	switch d.Name.Name {
	case "main":
		if c.unit.Module != "main" {
			return
		}
		if len(d.Params) > 0 {
			c.rule(d.Name, Error, "signature", "`main` takes no arguments: `os.args` has those of the program")
		}
		if gives {
			c.rule(d.Name, Error, "signature", "`main` returns nothing: `exit` gives the code of the program")
		}
		if d.Body == nil {
			c.rule(d.Name, Error, "body", "`main` has no body: add what the program does, as in `fn main() { ... }`")
		}
	case "init":
		if len(d.Params) > 0 {
			return
		}
		if d.Pub {
			c.rule(d.Name, Error, "signature", "`init` cannot be `pub`: V calls it before `main`")
		}
		if gives {
			c.rule(d.Name, Error, "signature", "`init` returns nothing: V calls it before `main`")
		}
	default:
		c.testFn(d, gives)
	}
}

// flagged reports a function that is left out without a flag, although it returns something.
func (c *checker) flagged(d *syntax.FnDecl, ret Type) {
	if d.Ret == nil || ret == Void || len(d.Attrs) == 0 {
		return
	}
	a := d.Attrs[len(d.Attrs)-1]
	text := a.Text(c.unit.File.Src)
	if cond, is := strings.CutPrefix(text, "@[if "); is && strings.HasSuffix(cond, "]") && !strings.ContainsAny(cond, ";\n") {
		c.rule(d.Name, Error, "signature", "a function that is only there with `"+strings.TrimSpace(strings.TrimSuffix(cond, "]"))+"` cannot return anything")
	}
}

// fnRules reports what is wrong with the name of a function.
func (c *checker) fnRules(d *syntax.FnDecl) {
	c.headFn(d)
	if name := Plain(d.Name.Name); d.Lang != "" || name == "" || !isWord(name[0]) {
		if d.Lang == "" && name != "" && d.Body == nil {
			c.rule(d.Name, Error, "body", "the operator `"+name+"` needs a body: what it gives goes between `{` and `}`")
		}
		return
	}
	what := "method"
	if d.Receiver == nil && d.Static == nil {
		what = "function"
		c.notImported(d.Name)
		c.notPrefixed(d.Name)
		if !strings.HasSuffix(c.unit.Path, ".vsh") {
			c.notBrought(d.Name)
		}
	}
	if what == "function" && c.pkg.Name == "main" && len(d.TypeParams) == 0 {
		c.notOfC(d.Name, what, namesInC.functions)
	}
	if mod := c.unit.Module; d.Body != nil && mod != "os" && mod != "strconv" { // what has no body is of other code
		c.lower(d.Name, what)
	}
}

// signature reports what is wrong with what a function takes and returns.
func (c *checker) signature(d *syntax.FnDecl, ret Type) {
	c.paramRules(d.Receiver, d.Params, false)
	c.special(d, ret)
	c.flagged(d, ret)
	c.fnSignature(d, ret)
}

// paramRules reports the names of parameters that cannot be. own is the receiver, nil if none.
func (c *checker) paramRules(own *syntax.Param, list []*syntax.Param, literal bool) {
	seen := map[string]bool{}
	if own != nil {
		list = append([]*syntax.Param{own}, list...)
	}
	if literal && c.unlimitedBody() {
		return
	}
	for _, p := range list {
		if t, ok := p.Type.(*syntax.PrefixType); ok && t.Op == syntax.Not && !literal && !p.Mut && p != own && t.X != nil && !isA[*syntax.FnType](t.X) && !isA[*Fn](c.under(c.typeWritten(t.X))) {
			c.rule(t, Error, "type", "a parameter cannot be a result: take the value itself, or an option, `?`")
		}
		if p.Name == nil || Plain(p.Name.Name) == "_" || p.Name.Name == "" {
			continue
		}
		name := Plain(p.Name.Name)
		if seen[name] {
			c.rule(p.Name, Error, "redefined", "there is already a parameter `"+name+"`")
			continue
		}
		seen[name] = true
		c.notImported(p.Name)
		if !literal {
			c.ownModule(p.Name)
			c.notReserved(p.Name)
		}
	}
}

// loopRules reports what V does not let the variable i of a loop be called.
func (c *checker) loopRules(s *syntax.ForIn, i int) {
	id := s.Vars[i].Name
	name := Plain(id.Name)
	if s.Comptime || name == "_" || c.unlimitedBody() {
		return
	}
	if c.variesIn(s) || c.notReserved(id) {
		c.lower(id, "variable")
	}
}

// constRules reports what V does not let a constant be called.
func (c *checker) constRules(d *syntax.ConstSpec) {
	name := Plain(d.Name.Name)
	if d.Lang != "" || name == "" {
		return
	}
	switch f := c.unit.File; {
	case name == "_":
		c.rule(d.Name, Error, "name", "a constant cannot be called `_`")
	case hasCapital(name) && !f.Translated && (!f.Generated || isCapital(name[0])):
		c.rule(d.Name, Error, "name", "the name of a constant has no capital letters: `"+snake(name)+"`")
	}
	if d.Static != nil {
		return
	}
	c.notReserved(d.Name)
	c.notImported(d.Name)
	if c.pkg.Name != "main" {
		c.ownModule(d.Name)
	}
}

// ofType reads the names of the constant d, which belongs to a type: `const User.max_age = 150`. It reports what V does not let
// it be called.
func (c *checker) ofType(d *syntax.ConstSpec) {
	recv, name := Plain(d.Static.Name), Plain(d.Name.Name)
	o := c.pkg.static(recv, name)
	if o == nil || o.Span != d.Name.Span || o.Unit != c.unit {
		o = c.twin(c.unit, d.Name.Span)
	}
	if o != nil {
		c.def(d.Name, o, nil)
	}
	of := c.pkg.Lookup(recv)
	if of == nil || !of.Kind.IsType() {
		if c.lookupQuiet(recv) != nil || basicType(recv) != nil {
			c.rule(d.Static, Error, "unknown-type", "only a type that this module declares can have constants, and `"+recv+"` is not one of them")
		} else {
			c.rule(d.Static, Error, "unknown-type", "unknown type `"+recv+"`")
		}
		return
	}
	c.use(d.Static, of)
	if name == "" {
		return
	}
	isFn := func(o *Object) bool { return o != nil && o.Kind == FnObj && o.Name == name && receiverOf(o) == recv }
	what := ""
	switch _, _, ranged := c.bounds(named(of, nil)); {
	case slices.Contains(ofEveryType, name):
		c.rule(d.Name, Error, "name", "`"+name+"` is what V tells of every type: give the constant another name")
		return
	case c.pkg.method(recv, name) != nil:
		what = "a method"
	case isFn(c.pkg.static(recv, name)) || slices.ContainsFunc(c.pkg.others, isFn):
		what = "a function"
	case of.Kind == EnumObj && slices.ContainsFunc(c.w.info(of).fields, func(f *Object) bool { return f.Name == name }):
		what = "a value"
	case ranged && slices.Contains([]string{"min", "max", "range"}, name):
		c.rule(d.Name, Error, "redefined", "V gives `"+recv+"` a `"+name+"` already: give the constant another name")
		return
	default:
		return
	}
	c.rule(d.Name, Error, "redefined", "`"+name+"` is already the name of "+what+" of `"+recv+"`")
}

// ofEveryType is what V tells of a type after its name, which no constant can be called.
var ofEveryType = strings.Fields("element_type idx indirections key_type name payload_type pointee_type typ unaliased_typ value_type variant_types")

// OfEveryType reports whether V tells what is called name of every type, so that no constant of one can have that name.
func OfEveryType(name string) bool { return slices.Contains(ofEveryType, name) }

// fieldRules reports fields with the name of another one, or with one that V does not take.
func (c *checker) fieldRules(list []*syntax.Field) {
	seen := map[string]bool{}
	for _, f := range list {
		if f.Name == nil || f.Name.Name == "" {
			continue
		}
		name := Plain(f.Name.Name)
		if seen[name] {
			c.rule(f.Name, Error, "redefined", "there is already a field `"+name+"`")
		}
		seen[name] = true
		if !c.foreign {
			c.lower(f.Name, "field")
			c.notOfC(f.Name, "field", namesInC.fields)
		}
	}
}

// enumRules reports values of an enum with the name or the number of another one.
func (c *checker) enumRules(d *syntax.EnumDecl, objs []*Object) {
	if len(d.Fields) == 0 {
		c.rule(d.Name, Error, "empty", "an enum has at least one value")
	}
	if len(d.Name.Name) == 1 && isCapital(d.Name.Name[0]) {
		c.rule(d.Name, Error, "name", "an enum cannot have a name of one letter: they are for type parameters")
	}
	several, flag := c.repeats(d), hasAttr(d.Attrs, c.unit.File.Src, "flag")
	names, numbers := map[string]bool{}, map[int64]string{}
	comma, moved := false, int64(0) // V takes a comma for one more value, which has no name
	for _, f := range d.Fields {
		name := f.Name.Name // V tells `none` from `@none`
		if name == "" {
			return
		}
		if name[0] != '_' {
			c.lower(f.Name, "value of an enum")
		}
		if d.Choice {
			continue
		}
		if f.Value != nil {
			moved = 0
		}
		var n enumNumber
		if i := slices.IndexFunc(objs, func(o *Object) bool { return o.Node == syntax.Node(f) }); i >= 0 && !several {
			n = c.env.number(objs[i])
		}
		if flag {
			n.n = int64(bits.TrailingZeros64(uint64(n.n)))
		}
		if n.n += moved; d.Base == nil && !flag && n.n > math.MaxInt32 && (f.Value == nil || n.n <= math.MaxUint32) {
			n.n = int64(int32(n.n)) // they are the same for an int
		}
		if names[name] && Plain(name) != "none" {
			c.rule(f.Name, Error, "redefined", "there is already a value `"+name+"`")
		} else if old, is := numbers[n.n]; n.ok && is {
			at := syntax.Node(f.Name)
			if f.Value != nil {
				at = f.Value
			}
			text := "`" + old + "` is already " + strconv.FormatInt(n.n, 10)
			if old == "," {
				text = "V gives the " + strconv.FormatInt(n.n, 10) + " to the comma that is before: an enum has no commas between its values"
			}
			c.rule(at, Error, "redefined", text)
		} else if names[name] = true; n.ok {
			numbers[n.n] = name
		}
		if f.Comma < 0 {
			continue
		}
		at := syntax.Span{P: f.Comma, E: f.Comma + 1}
		if _, is := numbers[n.n+1]; comma || n.ok && is {
			c.rule(at, Error, "redefined", "an enum has no commas between its values: write each one in its line")
		} else if n.ok {
			numbers[n.n+1] = ","
		}
		comma = true
		moved++
	}
}

// target reports x, which op changes, if it is a value and not a place that can hold one.
func (c *checker) target(x syntax.Expr, op syntax.Kind) {
	value := bare(x)
	if p, ok := value.(*syntax.Postfix); ok && (op == syntax.Inc || op == syntax.Dec) && p.Op != syntax.Inc && p.Op != syntax.Dec {
		value = p.X
	}
	switch x := value.(type) {
	case *syntax.Call, *syntax.Lit, *syntax.Binary, *syntax.ArrayLit, *syntax.If, *syntax.Match, *syntax.Unsafe,
		*syntax.FnLit, *syntax.Builtin, *syntax.EnumVal:
	case *syntax.ComptimeCall:
		if x.Name.Name == "res" && op != syntax.Inc && op != syntax.Dec { // what the function is about to give
			return
		}
	case *syntax.Postfix:
		if x.Op != syntax.Inc && x.Op != syntax.Dec {
			return
		}
	case *syntax.Ident:
		if !slices.Contains(atNames, x.Name) {
			return
		}
	case *syntax.StructLit:
		if _, isMap := x.Type.(*syntax.MapType); isMap { // V says nothing of `map[string]int{} = m`
			return
		}
	case *syntax.StringLit:
		if len(x.Parts) > 0 {
			return
		}
	case *syntax.Unary:
		if x.Op == syntax.Star || x.Op == syntax.Power {
			return
		}
	default:
		return
	}
	c.rule(x, Error, "assign", "`"+op.String()+"` needs a variable, and this is only a value")
}

// noVariable reports `f()[0]++`, that changes what only the result of a call has.
func (c *checker) noVariable(x syntax.Expr, op syntax.Kind) {
	i, ok := bare(x).(*syntax.Index)
	if !ok || len(c.tparams) > 0 {
		return
	}
	if call, ok := bare(i.X).(*syntax.Call); ok && !isCast(call) {
		c.rule(x, Error, "assign", "`"+op.String()+"` needs a variable, and this is in the result of `"+calleeName(call)+"()`: keep that in a variable before")
	}
}

// overwritten reports x, which op writes to, if it names a place that V does not let be written.
// V does not look at that in generic code.
func (c *checker) overwritten(x syntax.Expr, op syntax.Kind) {
	if c.silent() || c.unseen() || c.unit.File.Translated || len(c.tparams) > 0 || c.given != nil {
		return
	}
	free := c.unsafe > 0
	switch y := bare(x).(type) {
	case *syntax.Unary:
		if y.Op != syntax.Star {
			return
		}
		if call, ok := bare(y.X).(*syntax.Call); ok && !isCast(call) && !c.isTypeExpr(call.Fn) {
			c.rule(y, Error, "assign", "the result of `"+calleeName(call)+"()` cannot be written to: keep it in a variable before")
		} else if !free {
			c.rule(y, Error, "unsafe", "writing to what a reference points to needs an `unsafe` block")
		}
	case *syntax.Index:
		t := c.info.typeOf(y.X)
		if len(y.Args) == 1 {
			if _, isRange := y.Args[0].(*syntax.Range); isRange {
				own := false
				if n, ok := deref(t).(*Named); ok {
					_, own = c.ownMethod(n, "[]=")
				}
				if !own && known(t) {
					c.rule(y, Error, "assign", "a slice cannot be written to as a whole: write to its elements")
				}
				return
			}
		}
		if c.under(t) == String {
			c.rule(y, Error, "assign", "a string cannot change: `"+op.String()+"` cannot write to its bytes")
		} else if n, ok := deref(t).(*Named); ok {
			c.writesOwn(y, n, op)
		}
	case *syntax.Selector:
		if _, inParens := x.(*syntax.Paren); inParens || free || c.fn != nil && c.fn.unsafe || Plain(y.Sel.Name) != "len" {
			return
		}
		switch t := c.under(c.info.typeOf(y.X)).(type) {
		case *Array:
			c.rule(y.Sel, Error, "assign", "the length of an array cannot be written to")
		case *Basic:
			if t == String {
				c.rule(y.Sel, Error, "assign", "the length of a string cannot be written to")
			}
		}
	}
}
