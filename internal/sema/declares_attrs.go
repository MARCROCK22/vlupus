package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of the attributes: that there is one with that name, that it can be
// where it is, and that it has the values that its struct asks for.

// knownAttrs are the attributes that V and its library read.
var knownAttrs = func() map[string]bool {
	m := map[string]bool{}
	for name := range strings.FieldsSeq(`
		_allow_multiple_values _constructor _destructor _linker_section _naked _pack _packed aligned alias
		assert_continues application attribute autostr c callconv c_anon cbor cbor_rename_all cinit comptime
		comment connect console context_specific c_extern default deprecated deprecated_after delete
		description direct_array_access email env example explicit export flag footer freed fkey generated
		generic get has_default profile verify has_globals head heap host implicit ignore ignore_overflow
		immutable index inject inline inner json json_as_number json_null keep_args_alive len_of live long
		manualfree markused max min minify name must_use never_panics total no_io no_nan naked noalloc
		allocator nosuspend nocopy noescape no_send no_sync noinit noinline no_profile no_trace
		non_exhaustive nonnull noreturn offset omitempty only optional options overflow packed params patch
		post primary private put pb raw references repeats required returns_borrowed returns_owned secret
		section send serial serialize short size skip soa spawn_stack sql sql_insert_only sql_select sql_type
		str strict_map_index sumtype_to sync table tail toml trace translated trusted typedef unique
		unique_key union unsafe unscoped version wasm_import_namespace wire doc xdoc`) {
		m[name] = true
	}
	return m
}()

// attrNames calls f with the attributes of a group that have a name, where they are in text,
// and what follows them.
func attrNames(text string, f func(name string, at int, rest string)) {
	depth := 0
	first := false // at the beginning of an attribute
	for i := 0; i < len(text); i++ {
		switch b := text[i]; {
		case b == '\'' || b == '"' || b == '`':
			for i++; i < len(text) && text[i] != b; i++ {
				if text[i] == '\\' {
					i++
				}
			}
			first = false
		case b == '/' && strings.HasPrefix(text[i:], "//"):
			for i < len(text) && text[i] != '\n' {
				i++
			}
		case b == '/' && strings.HasPrefix(text[i:], "/*"):
			if end := strings.Index(text[i:], "*/"); end > 0 {
				i += end + 1
			}
		case b == '(':
			depth++
		case b == ')':
			depth--
		case depth > 0:
		case b == '[' || b == ';' || b == ',':
			first = true
		case isWord(b):
			j := i
			for j < len(text) && (isWord(text[j]) || text[j] == '.' && j+1 < len(text) && isWord(text[j+1])) {
				j++
			}
			if j < len(text) && (text[j] == '\'' || text[j] == '"') { // r'raw text'
				first, i = false, j-1
				continue
			}
			if name := text[i:j]; first && (name == "pub" || !syntax.Reserved(name)) && (b < '0' || b > '9') {
				f(name, i, text[j:])
			}
			first = false
			i = j - 1
		case b > ' ':
			first = false
		}
	}
}

// attrRules reports what is wrong with the attributes of a declaration. on says what it is, as V
// names it, and id is its name.
func (c *checker) attrRules(list []*syntax.Attr, on string, id *syntax.Ident) {
	if c.given != nil || c.raw != nil || c.unit.File.Translated {
		return
	}
	src := c.unit.File.Src
	if len(list) > 0 && on == "fn" && hasAttr(list, src, "if") { // V may leave the function out
		return
	}
	if on == "field" && len(list) > 0 && strings.HasSuffix(strings.TrimRight(src[:list[0].P], " \t"), "}") {
		return // V does not take what follows a value that ends like this for attributes of the field
	}
	quiet := on == "type" || on == "const" || on == "global" // V does not look at whether there are such attributes
	twice := false                                           // nor for others that there are not
	var uses []*Object
	var spelled []string
	for _, a := range list {
		for _, use := range a.Uses {
			name := syntax.Span{P: int32(use.Type.Pos()), E: int32(use.Type.End())}.Text(src)
			o, sure := c.schema(use.Type)
			if o == nil {
				twice = twice || slices.Contains(spelled, name)
				if spelled = append(spelled, name); twice || !sure {
					c.repeated(use.Type, name, twice)
				}
				continue
			}
			again := slices.ContainsFunc(uses, o.Same)
			if uses = append(uses, o); again && !o.HasAttr("repeatable") {
				c.repeated(use.Type, name, true)
				continue
			}
			c.schemaUse(use, o, name, on)
		}
	}
	for _, a := range list {
		text := a.Text(src)
		attrNames(text, func(name string, at int, rest string) {
			n := syntax.Span{P: a.P + int32(at), E: a.P + int32(at+len(name))}
			last := name[strings.LastIndexByte(name, '.')+1:]
			switch {
			case capitalized(last):
				if !twice && !quiet && !slices.ContainsFunc(a.Uses, func(use *syntax.StructLit) bool {
					if use.Type.Pos() != n.Pos() {
						return false
					}
					o, sure := c.schema(use.Type)
					return o != nil || !sure
				}) {
					c.unknownAttr(n, name)
				}
			case knownAttrs[name]:
				c.placed(n, name, strings.TrimLeft(rest, " \t"), on, id, list)
			case name == "repeatable" && on == "struct" && hasAttr(list, src, "attribute"):
			case text[0] == '[' && on == "field" && a.P > 0 && isWord(src[a.P-1]): // it is of the type, as V sees it
			case !twice && !quiet:
				c.unknownAttr(n, name)
			}
		})
	}
}

func (c *checker) repeated(n syntax.Node, name string, is bool) {
	if is {
		c.rule(n, Error, "attribute", "the attribute `"+name+"` is already there")
	}
}

// schema returns the struct with @[attribute] that x names, nil if there is none. sure is false
// if it may be in what the server does not know.
func (c *checker) schema(x syntax.Expr) (o *Object, sure bool) {
	by := *c.env
	by.c = nil
	if n, ok := by.typ(x).(*Named); ok {
		if o = by.w.decl(by.pkg, n); o == nil {
			return nil, false
		}
		if o.Kind != StructObj || !o.HasAttr("attribute") {
			return nil, true
		}
		return o, true
	}
	switch x := x.(type) {
	case *syntax.Ident:
		return nil, !by.imported(x.Name) && !by.w.elsewhere(by.pkg, x.Name)
	case *syntax.Selector:
		id, ok := x.X.(*syntax.Ident)
		if !ok || x.Sel.Name == "" {
			return nil, false
		}
		m, _ := by.module(Plain(id.Name))
		if m == nil {
			return nil, true
		}
		p := by.at(m.Key)
		return nil, p != nil && !by.w.elsewhere(p, x.Sel.Name)
	}
	return nil, false
}

// attrMembers reports the members that body asks of name, the attributes that a `$for` goes over, and that
// none of them has: those of a struct with @[attribute] need a `$if name is Struct` around.
func (c *checker) attrMembers(name string, list syntax.Expr, body syntax.Node) {
	var of []*Object // what the `$if` around say that it is
	sure := true
	can, exact := c.attrsOf(list) // those that get there: V does not look at a branch that is for none
	var look func(n syntax.Node) bool
	look = func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.ForIn:
			if slices.ContainsFunc(n.Vars, func(v *syntax.Binding) bool { return v.Name.Name == name }) {
				syntax.Walk(n.X, look)
				return false
			}
		case *syntax.Call:
			if sel, ok := n.Fn.(*syntax.Selector); ok && path(sel.X) == name {
				for _, a := range n.Args {
					syntax.Walk(a, look)
				}
				return false
			}
		case *syntax.If:
			defer func(old []*Object) { can = old }(can)
			for _, b := range n.Branches {
				oldOf, oldSure, others := of, sure, can
				if x, ok := b.Cond.(*syntax.Binary); ok && n.Comptime && x.Op == syntax.NotIs && path(x.X) == name {
					if o, _ := c.schema(x.Y); o != nil {
						isIt := func(x *Object) bool { return x != nil && x.Same(o) }
						can = slices.DeleteFunc(slices.Clone(can), isIt)
						others = slices.DeleteFunc(slices.Clone(others), func(x *Object) bool { return !isIt(x) })
						oldOf = append(slices.Clip(of), o) // for what is after this one
					} else {
						sure = false
					}
				} else if x, ok := b.Cond.(*syntax.Binary); ok && n.Comptime && x.Op == syntax.KwIs && path(x.X) == name {
					o, known := c.schema(x.Y)
					if o != nil {
						of = append(slices.Clip(of), o)
						isIt := func(x *Object) bool { return x != nil && x.Same(o) }
						others = slices.DeleteFunc(slices.Clone(can), isIt)
						can = slices.DeleteFunc(slices.Clone(can), func(x *Object) bool { return !isIt(x) })
					} else if known {
						c.rule(x.Y, Error, "unknown-type", "`"+c.text(x.Y)+"` is not a struct with `@[attribute]`")
					}
					sure = sure && o != nil
				} else if b.Cond != nil && hasWord(c.text(b.Cond), name) {
					sure = false
				}
				if b.Body != nil {
					syntax.Walk(b.Body, look)
				}
				of, sure, can = oldOf, oldSure, others
			}
			return false
		case *syntax.Selector:
			if exact && len(can) == 0 {
				return true
			}
			if id, ok := n.X.(*syntax.Ident); !ok || id.Name != name || !sure || slices.Contains([]string{"name", "arg", "has_arg", "kind", ""}, n.Sel.Name) {
				return true
			}
			for _, o := range of {
				if slices.ContainsFunc(c.w.info(o).fields, func(f *Object) bool { return f.Name == Plain(n.Sel.Name) }) {
					return false
				}
			}
			msg := "an attribute has no field `" + n.Sel.Name + "`: those of a struct of yours are there in a `$if " + name + " is Struct { ... }`"
			if len(of) > 0 {
				msg = "the attribute `" + of[len(of)-1].Name + "` has no field `" + n.Sel.Name + "`"
			}
			c.noMember(n, n.Sel, "no-member", msg)
			return false
		}
		return true
	}
	syntax.Walk(body, look)
}

// attrsOf returns the structs with @[attribute] of the attributes of the function or the type x, with a nil if it has any other.
// exact is false if nobody knows which ones it has.
func (c *checker) attrsOf(x syntax.Expr) (list []*Object, exact bool) {
	sel, ok := x.(*syntax.Selector)
	if !ok || c.info == nil {
		return nil, false
	}
	var id *syntax.Ident
	switch x := sel.X.(type) {
	case *syntax.Ident:
		id = x
	case *syntax.Selector:
		id = x.Sel
	default:
		return nil, false
	}
	var o *Object
	for _, u := range slices.Backward(c.info.uses) {
		if u.Span == id.Span {
			o = u.Obj
			break
		}
	}
	if o != nil && o.Kind == AliasObj && !o.Unsure {
		if n, ok := c.w.Under(c.pkg, named(o, nil)).(*Named); ok && len(o.TypeParams()) == 0 {
			if of := c.w.decl(c.pkg, n); of != nil && len(of.Attrs()) > 0 { // V tells their names, and no more
				return []*Object{nil}, true
			}
		}
	}
	if o == nil || o.Kind != FnObj && o.Kind != StructObj && o.Kind != EnumObj || o.Unsure {
		return nil, false
	}
	by := *c
	by.env = c.w.envOf(o)
	for _, a := range o.Attrs() {
		attrNames(a.Text(o.Unit.File.Src), func(_ string, at int, _ string) {
			for _, use := range a.Uses {
				if use.Type.Pos() == int(a.P)+at {
					s, sure := by.schema(use.Type)
					if list = append(list, s); s == nil && !sure {
						o = nil
					}
					return
				}
			}
			list = append(list, nil)
		})
		if o == nil {
			return nil, false
		}
	}
	return list, true
}

// unknownAttr reports the name of an attribute that nothing declares.
func (c *checker) unknownAttr(n syntax.Span, name string) {
	msg := "unknown attribute `" + name + "`"
	if like := c.likeAttr(name); like != "" {
		msg += ": did you mean `" + like + "`?"
	} else {
		msg += ": a struct with `@[attribute]` declares one"
	}
	c.rule(n, Error, "attribute", msg)
}

// likeAttr returns the attribute whose name is the most alike, or nothing.
func (c *checker) likeAttr(name string) (best string) {
	if c.silent() {
		return ""
	}
	low := strings.ToLower(name)
	most := max(1, len(name)/3)
	try := func(other string) {
		far := len(other) - len(name)
		if far > most || -far > most {
			return
		}
		with := strings.ToLower(other)
		n := edits(low, with)
		if with[0] != low[0] {
			n++ // the first letter is seldom the wrong one
		}
		if n < most || n == most && (best == "" || other < best) {
			best, most = other, n
		}
	}
	for other := range knownAttrs {
		try(other)
	}
	for other, o := range c.pkg.names {
		if o.Kind == StructObj && o.HasAttr("attribute") {
			try(other)
		}
	}
	return best
}

// edits counts the letters to add, remove or change to make b of a.
func edits(a, b string) int {
	row := make([]int, len(b)+1)
	for j := range row {
		row[j] = j
	}
	for i := range len(a) {
		diagonal := row[0]
		row[0] = i + 1
		for j := range len(b) {
			n := diagonal
			if a[i] != b[j] {
				n = 1 + min(diagonal, row[j], row[j+1])
			}
			diagonal, row[j+1] = row[j+1], n
		}
	}
	return row[len(b)]
}

// placed reports an attribute of V that cannot be where it is, or with what it has.
func (c *checker) placed(n syntax.Span, name, rest, on string, id *syntax.Ident, list []*syntax.Attr) {
	bad := func(msg string) { c.rule(n, Error, "attribute", msg) }
	alone := !strings.HasPrefix(rest, ":") && !strings.HasPrefix(rest, "(")
	where := func(kind, kinds string) bool {
		if on == kind {
			return true
		}
		bad("the attribute `" + name + "` is only for " + kinds)
		return false
	}
	switch name {
	case "attribute":
		if on != "struct" && id != nil && on != "field" && on != "value" {
			c.rule(id, Error, "attribute", "only a struct can declare an attribute")
		}
	case "send", "sync", "no_send", "no_sync":
		if alone && where("struct", "structs") && name[0] == 's' && hasAttr(list, c.unit.File.Src, "no_"+name) {
			bad("a struct cannot have `" + name + "` and `no_" + name + "`")
		}
	case "immutable", "sql_insert_only":
		if where("field", "the fields of a struct") && !alone {
			bad("the attribute `" + name + "` takes no value")
		}
	case "offset":
		where("field", "the fields of a struct")
	case "size":
		where("struct", "structs")
	case "no_profile", "no_trace":
		if where("fn", "functions") && !alone {
			bad("the attribute `" + name + "` takes no value")
		}
	case "deprecated":
		if text, ok := strings.CutPrefix(rest, ":"); ok {
			if text = strings.TrimLeft(text, " \t"); text != "" && (isWord(text[0]) && !strings.HasPrefix(text, "r'") && !strings.HasPrefix(text, `r"`)) {
				bad("what `deprecated` says is a string: `@[deprecated: 'use other() instead']`")
			}
		}
	case "deprecated_after":
		if !hasAttr(list, c.unit.File.Src, "deprecated") {
			c.note(n, Warning, "attribute", "`deprecated_after` does nothing without `deprecated`")
		}
	case "overflow":
		if msg := policy(rest); on == "fn" && msg != "" && id != nil {
			c.rule(id, Error, "attribute", msg)
		}
	case "export":
		if on == "fn" && alone {
			bad("`export` needs the name for C: `@[export: 'name']`")
		}
	}
}

// schemaUse reports what is wrong with the values that an attribute gives to its struct.
func (c *checker) schemaUse(use *syntax.StructLit, o *Object, name, on string) {
	bad := func(msg string) { c.rule(use.Type, Error, "attribute", msg) }
	if rest, ok := attrAfter(o.Attrs(), o.Unit.File.Src, "attribute"); ok {
		if rest, ok = strings.CutPrefix(strings.TrimLeft(rest, " \t"), ":"); ok {
			if to := strings.Trim(firstWord(rest), "'\""); to != "" && to != on {
				bad("the attribute `" + name + "` is only for `" + to + "`, and this is `" + on + "`")
				return
			}
		}
	}
	d, ok := o.Node.(*syntax.StructDecl)
	if !ok || len(d.TypeParams) > 0 || slices.ContainsFunc(d.Fields, func(f *syntax.Field) bool { return f.Name == nil }) {
		return
	}
	fields := c.w.info(o).fields
	if len(fields) != len(d.Fields) {
		return
	}
	got := map[*Object]bool{}
	n := 0
	for _, a := range use.Fields {
		var f *Object
		if a.Name == nil {
			if n++; n > len(fields) {
				continue
			}
			f = fields[n-1]
		} else {
			i := slices.IndexFunc(fields, func(f *Object) bool { return f.Name == Plain(a.Name.Name) })
			if i < 0 {
				c.rule(a.Name, Error, "attribute", "the attribute `"+name+"` has no field `"+a.Name.Name+"`")
				continue
			}
			if f = fields[i]; got[f] {
				c.rule(a.Name, Error, "attribute", "the field `"+f.Name+"` of `"+name+"` has a value already")
			}
		}
		got[f] = true
		c.schemaValue(a, f)
	}
	if n > len(fields) {
		bad("the attribute `" + name + "` has " + count(len(fields), "field") + ", and it gets " + count(n, "value"))
	}
	for _, f := range fields {
		if x, _ := f.Node.(*syntax.Field); !got[f] && x != nil && x.Default == nil {
			bad("the attribute `" + name + "` needs a value for `" + f.Name + "`")
		}
	}
}

// firstWord returns the first value of what follows the `:` of an attribute.
func firstWord(text string) string {
	text = strings.TrimSpace(text)
	if i := strings.IndexAny(text, ";,]\n"); i >= 0 {
		text = text[:i]
	}
	return strings.TrimSpace(text)
}

// schemaValue reports a value of an attribute that is not of the kind of its field.
func (c *checker) schemaValue(a *syntax.Arg, f *Object) {
	want := c.schemaKind(f.Type)
	if want == "" {
		return
	}
	got := ""
	switch x := a.X.(type) {
	case *syntax.StringLit:
		got = "a string"
	case *syntax.Lit:
		switch x.Kind {
		case syntax.Number:
			got = "an integer"
		case syntax.KwTrue, syntax.KwFalse:
			got = "a boolean"
		}
	case *syntax.Unary: // V reads `-1` as it wants
		return
	case *syntax.EnumVal:
		if got = "a value of an enum"; want == got {
			e := c.under(f.Type).(*Named)
			if !slices.ContainsFunc(c.w.info(c.w.decl(c.pkg, e)).fields, func(v *Object) bool { return v.Name == Plain(x.Name.Name) }) {
				c.rule(a, Error, "attribute", "`"+c.fmt(e)+"` has no value `"+x.Name.Name+"`")
			}
		}
	}
	if got != want {
		c.rule(a, Error, "attribute", "`"+f.Name+"` has to be "+want+", as it is written")
	}
}

// schemaKind says what a field of an attribute takes, nothing if it is not known.
func (c *checker) schemaKind(t Type) string {
	switch u := c.under(t).(type) {
	case *Basic:
		switch class, _ := numeric(u); {
		case u == String:
			return "a string"
		case u == Bool:
			return "a boolean"
		case class == signed || class == unsigned:
			return "an integer"
		}
	case *Named:
		if o := c.w.decl(c.pkg, u); o != nil && o.Kind == EnumObj {
			return "a value of an enum"
		}
	}
	return ""
}

// schemaDecl reports what the struct of an attribute cannot have.
func (c *checker) schemaDecl(d *syntax.StructDecl, fields []*Object) {
	src := c.unit.File.Src
	if d.Lang == "" && hasAttr(d.Attrs, src, "typedef") {
		c.rule(d.Name, Error, "attribute", "only a struct of C can have `typedef`")
	}
	rest, is := attrAfter(d.Attrs, src, "attribute")
	if !is {
		return
	}
	if rest, ok := strings.CutPrefix(strings.TrimLeft(rest, " \t"), ":"); ok {
		switch to := strings.Trim(firstWord(rest), "'\""); to {
		case "", "fn", "struct", "enum", "field", "value", "interface", "module":
		default:
			at := d.Attrs[0]
			c.rule(at, Error, "attribute", "`"+to+"` is not something that an attribute can be for: it can be `fn`, `struct`, `enum`, `field`, `value`, `interface` or `module`")
		}
	}
	if len(d.TypeParams) > 0 {
		c.rule(d.Name, Error, "attribute", "the struct of an attribute has no type parameters")
	}
	for _, f := range d.Fields {
		if f.Name == nil {
			c.rule(f.Type, Error, "attribute", "the struct of an attribute has no other one embedded")
			continue
		}
		if f.Mut {
			c.rule(f.Name, Error, "attribute", "the fields of an attribute cannot be `mut`")
		}
		i := slices.IndexFunc(fields, func(o *Object) bool { return o.Node == syntax.Node(f) })
		if i < 0 || fields[i].Type == nil || c.under(fields[i].Type) == nil || c.under(fields[i].Type) == Char {
			continue
		}
		if c.schemaKind(fields[i].Type) == "" {
			c.rule(f.Name, Error, "attribute", "a field of an attribute is a string, an integer, a boolean or an enum")
		} else if f.Default != nil {
			syntax.Walk(f.Default, func(n syntax.Node) bool {
				call, runs := n.(*syntax.Call)
				if runs && !c.isType(call.Fn) || isA[*syntax.Index](n) {
					c.rule(f.Default, Error, "attribute", "the value of a field of an attribute is read while the code is compiled: write it there, or take a constant")
					return false
				}
				return true
			})
		}
	}
}
