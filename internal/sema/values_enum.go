package sema

import (
	"math"
	"slices"
	"strconv"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// enumValues checks what the values of an enum are given. Their objects are objs.
func (c *checker) enumValues(d *syntax.EnumDecl, own Type, objs []*Object) {
	var base *Basic
	if d.Base != nil {
		base = c.storage(d.Base)
	}
	if d.Choice {
		base = nil
	}
	flag := hasAttr(d.Attrs, c.unit.File.Src, "flag")
	full := false // the value before has the highest number that there is
	sure := true  // the last number that is given is the one that V counts, which knows of its type
	bit, known := int64(-1), true
	for i, f := range d.Fields {
		c.attributes(f.Attrs)
		c.attrRules(f.Attrs, "value", f.Name)
		if i < len(objs) {
			c.def(f.Name, objs[i], nil)
		}
		var t Type
		if f.Value != nil {
			told := c.told()
			t = c.enumValue(d, i, own)
			if x := c.onlyRunning(f.Value, 0); flag && x != nil && !c.failed(told) {
				c.rule(f.Value, Error, "mismatch", "V has to know the bit of `"+f.Name.Name+"` while it compiles, and it does not compute `"+c.text(x)+"`")
			} else if !c.failed(told) {
				if x := c.leftToC(f.Value, 0); x != nil && !flag {
					c.rule(f.Value, Error, "mismatch", "`"+f.Name.Name+"` needs an integer that is known while the code is compiled, which `"+c.text(x)+"` is not")
				}
				c.powers(d, f.Value)
			}
		}
		switch {
		case base == nil:
		case flag:
			if bit++; f.Value != nil {
				bit, known = c.constInt(f.Value)
			}
			room := int64(base.bits)
			if base == Int {
				room = 32
			}
			if base.num == signed && room < 64 {
				room--
			}
			if known && (bit < 0 || bit >= room) {
				c.rule(f, Error, "overflow", "`"+f.Name.Name+"` is the bit "+strconv.FormatInt(bit, 10)+", and the last one of `"+c.source(d.Base)+"` is "+strconv.FormatInt(room-1, 10))
			}
		case f.Value == nil && full:
			c.rule(f.Name, Error, "overflow", "there is no number for `"+f.Name.Name+"`: the value before has the highest one of `"+c.source(d.Base)+"`")
			full = false
		default:
			if f.Value != nil {
				sure = c.isPlainSum(f.Value)
			}
			var n enumNumber
			if sure && i < len(objs) {
				n = c.env.number(objs[i])
			}
			full = c.stores(d.Base, base, f.Value, t, n)
		}
	}
}

// powers reports the powers in x, the number of a value of the enum d, that V cannot compute while it compiles. It leaves the
// other operations to the compiler of C, which has none for this one.
func (c *checker) powers(d *syntax.EnumDecl, x syntax.Expr) {
	syntax.Walk(x, func(n syntax.Node) bool {
		p, ok := n.(*syntax.Binary)
		if !ok || p.Op != syntax.Power {
			return true
		}
		of := c.onlyRunning(p, 0)
		syntax.Walk(p, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.EnumVal:
				if of == nil && c.givenByC(&syntax.Selector{X: d.Name, Sel: n.Name}, 0) {
					of = n
				}
			case *syntax.Lit:
				if of == nil && n.Kind == syntax.Number && isFloat(c.under(c.info.typeOf(n))) {
					of = n
				}
			}
			return of == nil
		})
		if of != nil {
			c.rule(p, Error, "mismatch", "V has to know this power while it compiles, and it does not compute `"+c.text(of)+"`")
		}
		return false
	})
}

// onlyRunning returns what V does not compute, while it compiles, of x, the value of a flag. nil means
// that it does, or that it is not certain.
func (c *checker) onlyRunning(x syntax.Expr, depth int) (found syntax.Expr) {
	runs := func(o *Object) bool {
		if o == nil || o.Kind != ConstObj || depth >= 9 {
			return false
		}
		spec, _ := o.Node.(*syntax.ConstSpec)
		return spec != nil && spec.Value != nil && (c.onlyRunning(spec.Value, depth+1) != nil || c.givenByCall(spec.Value))
	}
	syntax.Walk(x, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Builtin, *syntax.Index:
			found = n.(syntax.Expr)
		case *syntax.If:
			if !n.Comptime {
				found = n
			}
			return false
		case *syntax.Lit:
			if n.Kind == syntax.Rune {
				found = n
			}
		case *syntax.Selector:
			if id, ok := n.X.(*syntax.Ident); ok && id.Name == "C" || n.Sel.Name == "len" || c.givenByC(n, depth) || runs(c.constantNamed(n)) {
				found = n
			}
			return false
		case *syntax.Ident:
			if runs(c.lookup(Plain(n.Name))) {
				found = n
			}
		case *syntax.ComptimeCall:
			return false
		}
		return found == nil
	})
	return found
}

// leftToC returns what the C that V writes cannot compute of x, the value of an enum: V leaves the whole of it to that.
func (c *checker) leftToC(x syntax.Expr, depth int) (found syntax.Expr) {
	left := func(o *Object) bool {
		if o == nil || o.Kind != ConstObj || depth >= 9 {
			return false
		}
		spec, _ := o.Node.(*syntax.ConstSpec)
		if spec == nil || spec.Value == nil {
			return false
		}
		sel, _ := bare(spec.Value).(*syntax.Selector)
		return sel != nil && path(sel.X) == "C" || c.givenByCall(spec.Value) || c.leftToC(spec.Value, depth+1) != nil
	}
	syntax.Walk(x, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.If:
			if !n.Comptime && slices.ContainsFunc(n.Branches, func(b *syntax.IfBranch) bool { return b.Cond != nil && c.hasName(b.Cond) }) {
				found = n
			}
			return !n.Comptime
		case *syntax.Match:
			if !n.Comptime {
				found = n
			}
			return false
		case *syntax.Index:
			found = n
		case *syntax.Builtin:
			if n.Kind == syntax.KwOffsetOf {
				found = n
			}
			return false
		case *syntax.ComptimeCall:
			return false
		case *syntax.Selector:
			if n.Sel.Name == "len" || left(c.constantNamed(n)) {
				found = n
			}
			return false
		case *syntax.Ident:
			if left(c.lookup(Plain(n.Name))) {
				found = n
			}
		}
		return found == nil
	})
	return found
}

// hasName reports whether x names something that is not of C: V or C tell while they compile whether the other conditions are true.
func (c *checker) hasName(x syntax.Expr) (found bool) {
	var fns []syntax.Node
	syntax.Walk(x, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Selector:
			if path(n.X) == "C" {
				return false
			}
		case *syntax.Call:
			if c.whileCompiling(n.Fn) {
				fns = append(fns, n.Fn)
			}
		case *syntax.Ident:
			found = found || !slices.Contains(fns, syntax.Node(n))
		}
		return !found
	})
	return found
}

// givenByC reports whether x is a value of an enum, and its number is one that V does not compute.
func (c *checker) givenByC(x *syntax.Selector, depth int) bool {
	enum := c.env.enumAt(x.X)
	if enum == nil || depth > 8 {
		return false
	}
	for _, f := range c.w.info(enum).fields {
		if f.Name != Plain(x.Sel.Name) {
			continue
		}
		of, _ := f.Node.(*syntax.EnumField)
		return of != nil && of.Value != nil && !c.env.number(f).ok && c.onlyRunning(of.Value, depth+1) != nil
	}
	return false
}

// givenByCall reports whether x is the result of a function.
func (c *checker) givenByCall(x syntax.Expr) bool {
	call, ok := bare(x).(*syntax.Call)
	if !ok {
		return false
	}
	id, ok := call.Fn.(*syntax.Ident)
	if !ok || IsBasic(id.Name) || c.whileCompiling(id) {
		return false
	}
	o := c.lookup(Plain(id.Name))
	return o != nil && o.Kind == FnObj
}

// isPlainSum reports whether all that x has is of type int, so that no part of it wraps around
// before the whole.
func (c *checker) isPlainSum(x syntax.Expr) bool {
	plain := c.info != nil
	syntax.Walk(x, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Lit, *syntax.Paren, *syntax.Unary, *syntax.Binary:
		case *syntax.Ident, *syntax.Selector:
			t := settle(c.info.typeOf(n.(syntax.Expr)))
			plain = plain && (t == Int || n == x && known(t) && (isWhole(c.under(t)) || c.nature(t) == anEnum))
			return false
		case *syntax.Call:
			id, ok := n.Fn.(*syntax.Ident)
			plain = plain && ok && len(n.Args) == 1 && IsBasic(id.Name) && c.isPlainSum(n.Args[0].X)
			return false
		default:
			plain = false
		}
		return plain
	})
	return plain
}

// storage returns the integer that an enum which is stored as an x takes, nil if it cannot be
// stored so.
func (c *checker) storage(x syntax.Expr) *Basic {
	t := c.typ(x)
	if !known(t) {
		return nil
	}
	b, _ := c.under(t).(*Basic)
	id, _ := x.(*syntax.Ident)
	if b != nil && b.bits > 64 {
		return nil
	}
	if b == nil || b.num != signed && b.num != unsigned || b == Char || id != nil && id.Name == "byte" {
		c.rule(x, Error, "mismatch", "an enum is stored as an integer, such as `u8` or `int`, not as `"+c.source(x)+"`")
		return nil
	}
	return b
}

// stores reports the number n of a value of an enum if base, which is written as by, cannot hold
// it. It tells whether no other number goes after it. x, of type t, gives the number, or is nil
// if it is the one after the last.
func (c *checker) stores(by syntax.Expr, base *Basic, x syntax.Expr, t Type, n enumNumber) (full bool) {
	bits, minus := base.bits, base.num == signed || base == Rune
	if base == Int {
		bits = 32
	}
	high, low := uint64(math.MaxUint64)>>(64-bits), uint64(0)
	if minus {
		high >>= 1
		low = high + 1
	}
	fits := true
	if w, ok := writtenIn(x); ok {
		switch {
		case w.huge:
			full = !w.minus && minus && bits == 64 // it was told that it needs more bits
		case w.minus:
			fits = minus && w.n <= low
		case minus && w.n == high: // V does not take it when it is written
			c.rule(x, Error, "overflow", "the highest number that can be written for an enum of `"+c.source(by)+"` is "+strconv.FormatUint(high-1, 10))
			return true
		default:
			fits, full = w.n <= high, w.n == high || minus && bits == 64 && w.n > high
		}
	} else if num, _ := numeric(c.under(settle(t))); n.ok || n.big {
		whole := !minus && bits == 64 && (x == nil || num == unsigned) // n has its bits
		switch {
		case whole:
			full = n.n == -1
		case n.n < 0:
			fits = minus && (bits == 64 || uint64(-n.n) <= low)
		case bits <= 16 || minus && bits == 32: // V does not look at the others
			fits, full = uint64(n.n) <= high, uint64(n.n) == high
		}
	}
	if x == nil || fits {
		return full
	}
	text := "`" + c.source(x) + "` "
	if _, ok := writtenIn(x); !ok {
		text += "is " + strconv.FormatInt(n.n, 10) + ", which "
	}
	c.rule(x, Error, "overflow", text+"does not fit in `"+c.source(by)+"`, which goes "+reach(bits, minus))
	return full
}

// reach tells how far the integers of some bits go.
func reach(bits int, minus bool) string {
	if minus {
		return "from -" + strconv.FormatUint(1<<(bits-1), 10) + " to " + strconv.FormatUint(1<<(bits-1)-1, 10)
	}
	return "from 0 to " + strconv.FormatUint(uint64(1)<<(bits-1)<<1-1, 10)
}

// enumValue types what the value i of an enum is given, which has to be an integer that is known
// while the code is compiled. It can be counted from the values before it, as `.a` or `E.a`.
func (c *checker) enumValue(d *syntax.EnumDecl, i int, own Type) Type {
	f := d.Fields[i]
	short, seen := false, false // V only looks at where the first one is
	syntax.Walk(f.Value, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.EnumVal:
			if short = true; !seen {
				seen = true
				c.isLate(d, i, n, n.Name)
			}
		case *syntax.Selector:
			if id, ok := n.X.(*syntax.Ident); ok && id.Name == d.Name.Name && !seen {
				seen = true
				c.isLate(d, i, n, n.Sel)
			}
		}
		return true
	})
	told := c.told()
	if short { // the operators of numbers are good for the values
		c.mute++
	}
	t := c.value(f.Value, own)
	if short {
		c.mute--
	}
	if c.failed(told) {
		return t
	}
	calls := false
	syntax.Walk(f.Value, func(n syntax.Node) bool {
		if isA[*syntax.ComptimeCall](n) {
			return false
		}
		call, ok := n.(*syntax.Call)
		calls = calls || ok && !isCast(call) && !c.isTypeExpr(call.Fn) && !c.whileCompiling(call.Fn)
		return !calls
	})
	if calls {
		c.rule(f.Value, Error, "mismatch", "`"+f.Name.Name+"` needs an integer that is known while the code is compiled, not the result of a call")
		return nil
	}
	if short || !known(t) {
		return t
	}
	if b, ok := t.(*Basic); !ok || b != IntLit && b.num != signed && b.num != unsigned || b == Char {
		c.rule(f.Value, Error, "mismatch", "`"+f.Name.Name+"` needs an integer, not `"+c.fmt(settle(t))+"`")
	}
	return t
}

// isLate reports n, which takes the value called name to give the number of the value i of the same
// enum, if it does not come before it.
func (c *checker) isLate(d *syntax.EnumDecl, i int, n syntax.Node, name *syntax.Ident) {
	if d.Choice {
		return
	}
	f := d.Fields[i]
	_, short := n.(*syntax.EnumVal)
	switch at := slices.IndexFunc(d.Fields, func(f *syntax.EnumField) bool { return Plain(f.Name.Name) == Plain(name.Name) }); {
	case at > i:
		c.rule(n, Error, "undefined", "`"+name.Name+"` is after `"+f.Name.Name+"`, which can only be given the values before it")
	case at == i && short && syntax.Node(bare(f.Value)) == n && !c.repeats(d):
		c.rule(n, Error, "undefined", "`"+name.Name+"` cannot be given itself")
	case at < 0 && short:
		c.rule(n, Error, "no-member", "`"+d.Name.Name+"` has no value `"+name.Name+"`")
	}
}

// whileCompiling reports whether fn is a function that the compiler can call.
func (c *checker) whileCompiling(fn syntax.Expr) bool {
	var o *Object
	switch fn := fn.(type) {
	case *syntax.Ident:
		o = c.lookupQuiet(Plain(fn.Name))
	case *syntax.ComptimeCall:
		return true
	case *syntax.Selector:
		if isA[*syntax.ComptimeCall](fn.X) {
			return true
		}
		if id, ok := fn.X.(*syntax.Ident); ok && id.Name != "C" && id.Name != "JS" {
			if m, _ := c.env.module(Plain(id.Name)); m != nil {
				if p := c.at(m.Key); p != nil {
					o = p.Function(Plain(fn.Sel.Name))
				} else {
					return true // nobody knows
				}
			}
		}
	}
	if o == nil {
		return false
	}
	d, ok := o.Node.(*syntax.FnDecl)
	return ok && (d.Comptime || o.HasAttr("comptime"))
}

// repeats reports whether two values of an enum can have the same number.
func (c *checker) repeats(d *syntax.EnumDecl) bool {
	return c.unit.File.Translated || hasAttr(d.Attrs, c.unit.File.Src, "_allow_multiple_values")
}

// fromWhat reports what `E.from()` cannot look for in the enum E.
func (c *checker) fromWhat(x *syntax.Call) {
	if c.info == nil {
		return
	}
	a := x.Args[0].X
	t := c.info.typeOf(a)
	n := c.natureOf(a, t)
	switch t := t.(type) {
	case *Option, *Pointer:
		n = aStruct
	case *Basic:
		if t == None || t == Nil {
			n = aStruct
		}
	}
	if _, short := bare(a).(*syntax.EnumVal); short || n == unclear || n == aString || n == aNumber && !isFloat(c.under(t)) || c.under(t) == Rune || !known(t) {
		return
	}
	c.reject(a, "mismatch", "`"+calleeName(x)+"` takes the name or the number of a value, not `"+c.fmt(settle(t))+"`")
}

// isNumberOf warns of the number x that is cast to the enum t, if none of its values has it.
func (c *checker) isNumberOf(x syntax.Expr, t Type) {
	n, ok := c.constInt(x)
	if !ok || c.silent() || c.unlimitedBody() {
		return
	}
	enum, ok := c.under(t).(*Named)
	if !ok {
		return
	}
	o := c.w.decl(c.pkg, enum)
	if o == nil || o.Kind != EnumObj || o.Lang != "" {
		return
	}
	flag, bits := o.HasAttr("flag"), int64(0)
	values := c.w.info(o).fields
	for _, v := range values {
		of := c.env.number(v)
		if !of.ok { // it may be this one
			return
		}
		if !flag && of.n == n {
			return
		}
		bits |= of.n
	}
	text := "`" + strconv.FormatInt(n, 10) + "`"
	switch {
	case len(values) == 0 || flag && n >= 0 && n&^bits == 0:
	case flag:
		c.rule(x, Warning, "range", text+" has bits that no value of `"+c.fmt(t)+"` has")
	default:
		c.rule(x, Warning, "range", text+" is not the number of any value of `"+c.fmt(t)+"`")
	}
}

// noEnum reports the `.name` x where a value of type t, which is no enum, has to be. V makes it a 0
// in many places.
func (c *checker) noEnum(x *syntax.EnumVal, t Type) {
	t, _ = unwrap(t)
	if x.Name.Name == "" || t == nil || !known(t) || !c.ruled() && (c.given == nil || c.silent()) {
		return
	}
	if u := c.under(t); c.given != nil && (isNumber(u) || u == Bool) { // V takes it for a number there
		return
	}
	switch u := c.base(t).(type) {
	case *TypeParam:
		return
	case *Named:
		o := c.w.decl(c.pkg, u)
		if o == nil || o.Kind != StructObj && o.Kind != SumObj && o.Kind != InterfaceObj || o.Lang != "" {
			return
		}
		if o.Kind == SumObj && slices.ContainsFunc(c.w.info(o).variants, func(v Type) bool { return c.enumOf(v) != nil }) {
			c.whichEnum(x)
			return
		}
	}
	c.errorf(x, "enum-value", "`."+x.Name.Name+"` is a value of an enum, and this has to be `"+c.fmt(settle(t))+"`")
}

// onlyEnumWith returns the one enum of the program that has a value called name. V takes `u8(.name)`
// for the first that it finds, or for a 0: what it does has a meaning only if there is no other.
func (c *checker) onlyEnumWith(name string) Type {
	if name == "" {
		return nil
	}
	var only Type
	for _, p := range append(c.w.reach(c.pkg).pkgs, c.w.Builtin) {
		for ; p != nil; p = p.Base {
			for _, o := range p.names {
				if o.Kind != EnumObj || o.Lang != "" || !slices.ContainsFunc(c.w.info(o).fields, func(f *Object) bool { return f.Name == name }) {
					continue
				}
				if only != nil {
					return nil
				}
				only = named(o, nil)
			}
		}
	}
	return only
}

// whichEnum reports the `.name` that x is where nothing tells the enum that it is of. V makes it a 0.
func (c *checker) whichEnum(x syntax.Expr) {
	switch x := bare(x).(type) {
	case *syntax.EnumVal:
		if x.Name.Name == "" { // which the parser reports
			return
		}
		c.rule(x, Error, "no-type", "nothing tells here which enum `."+x.Name.Name+"` is of: write its name before the dot")
	case *syntax.Binary:
		if isShort(x.X) && isShort(x.Y) {
			c.whichEnum(x.X)
		}
	case *syntax.Unsafe:
		c.whichEnumIn(x.Body)
	case *syntax.Lock:
		c.whichEnumIn(x.Body)
	case *syntax.If:
		if !x.Comptime && len(x.Branches) > 0 && !slices.ContainsFunc(x.Branches, func(b *syntax.IfBranch) bool { return !isShortBlock(b.Body) }) {
			c.whichEnumIn(x.Branches[0].Body)
		}
	case *syntax.Match:
		if !x.Comptime && len(x.Branches) > 0 && !slices.ContainsFunc(x.Branches, func(b *syntax.MatchBranch) bool { return !isShortBlock(b.Body) }) {
			c.whichEnumIn(x.Branches[0].Body)
		}
	}
}

// whichEnumIn looks at the value of a block as whichEnum does.
func (c *checker) whichEnumIn(b *syntax.Block) {
	if isShortBlock(b) {
		c.whichEnum(b.Stmts[len(b.Stmts)-1].(*syntax.ExprStmt).X)
	}
}

// addsEnum reports the operation x if it counts with the `.name` that is on its left, and nothing else told that it is
// wrong. V makes it a 0, and it does not compile unless the other side is a number.
func (c *checker) addsEnum(x *syntax.Binary) bool {
	v, ok := bare(x.X).(*syntax.EnumVal)
	if !ok || v.Name.Name == "" || !c.ruled() {
		return false
	}
	switch x.Op {
	case syntax.Plus, syntax.Minus, syntax.Star, syntax.Slash, syntax.Percent, syntax.Shl:
		c.rule(v, Error, "operand", "`."+v.Name.Name+"` is a value of an enum, which `"+x.Op.String()+"` does not take")
		return true
	}
	return false
}
