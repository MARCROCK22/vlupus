package sema

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what can only be told after looking in every place where a name can be: those of C
// that no module declares, and the fields that not all the variants of a sum type have.

// unknownC reports whether nothing in the program declares the name of C. What a module lacks, the
// program that imports it can declare.
func (c *checker) unknownC(name string) bool {
	if !c.inMain() || c.given != nil || c.raw != nil || c.pkg.Name == "builtin" || c.dormant || c.unit.File.Translated || len(c.tparams) > 0 {
		return false
	}
	for _, from := range []*Package{c.pkg, c.w.Builtin, c.w.Package("sync")} { // V brings these by itself
		if from == nil {
			continue
		}
		r := c.w.reach(from)
		if !r.whole {
			return false
		}
		for _, p := range r.pkgs {
			if p.c[name] != nil || p.ctypes[name] != nil || c.w.elsewhereC(p, name) {
				return false
			}
		}
	}
	return true
}

// nameOfC reports x, if it is a name of C that no code declares, where nothing tells its type. V takes
// those that are not all in lowercase for constants.
func (c *checker) nameOfC(x *syntax.Selector) bool {
	if c.nameless == x {
		return true
	}
	of, ok := x.X.(*syntax.Ident)
	name := x.Sel.Name
	if !ok || c.anyC || of.Name != "C" || name == "" || name[0] < 'a' || name[0] > 'z' || name != strings.ToLower(name) ||
		c.typed == x || slices.Contains(c.namesC, name) || !c.unknownC(name) {
		return false
	}
	if !c.silent() { // what it is does not depend on that
		c.nameless = x
	}
	c.errorf(x, "undefined", "undefined name of C `C."+name+"`: declare it, as in `__global C."+name+" int`")
	return true
}

// constantOfC returns the type of x if it is a constant of C that no code declares: V takes them all for integers, of
// the type that is expected if that is one, and some for pointers. In an operation that is given to a function they are
// of type int.
func (c *checker) constantOfC(x *syntax.Selector, want Type) Type {
	if of, ok := x.X.(*syntax.Ident); !ok || of.Name != "C" || c.typed == x || x == c.callee || c.unit.File.Translated {
		return nil
	}
	t := c.macro(x)
	if kind, _ := numeric(c.under(want)); t == Int && (kind == signed || kind == unsigned) && !computesWith(c.passing, x) {
		return want
	}
	return t
}

// beginsWithC reports whether x is a list that begins with a constant of C, or an `if` that gives one of them: then V
// takes it for one of elements of type elem.
func (c *checker) beginsWithC(x syntax.Expr, elem Type) bool {
	list, ok := x.(*syntax.ArrayLit)
	if !ok || len(list.Elems) == 0 || elem == nil {
		return false
	}
	kind, _ := numeric(c.under(elem))
	switch y := list.Elems[0].(type) {
	case *syntax.ArrayLit:
		return c.beginsWithC(y, elemOf(c.under(elem)))
	case *syntax.Selector:
		return (kind == signed || kind == unsigned) && c.constantOfC(y, nil) == Int
	case *syntax.If:
		return (kind == signed || kind == unsigned) && c.macro(y) == Int
	}
	return false
}

// computesWith reports whether x is one of the values that the operation of computes with.
func computesWith(of, x syntax.Expr) bool {
	switch y := of.(type) {
	case *syntax.Unary:
		return y.X == x || computesWith(y.X, x)
	case *syntax.Binary:
		return y.X == x || y.Y == x || computesWith(y.X, x) || computesWith(y.Y, x)
	}
	return false
}

// byItself looks at x, which V reads by itself, although it has to be of some type.
func (c *checker) byItself(x syntax.Expr) {
	if sel, ok := x.(*syntax.Selector); ok {
		c.nameOfC(sel)
	}
}

// notInAll reports the field x, called name, of a value of the sum type t, if some of its variants
// lack it or have it of another type. V gives that of the only one that has it for what is no
// variable, as in `list[0].field`, and through a reference if that one is a struct, as in `(*p).field`.
func (c *checker) notInAll(x *syntax.Selector, t Type, name string) {
	o := c.below(deref(t))
	if o == nil || o.Kind != SumObj || o.Unsure || capitalized(name) || !c.ruled() || len(c.tparams) > 0 {
		return
	}
	n, ok := c.under(deref(t)).(*Named)
	if !ok || !known(n) {
		return
	}
	args := typeArgs(o.TypeParams(), n.Args)
	var first, in, lacks Type                                                                                     // that of the field, the variant where it is, and another one without it
	have, named := 0, isNamed(x.X) || behindStar(x.X) || isA[*syntax.Paren](x.X) && isA[*syntax.Index](bare(x.X)) // V takes `(list[0])` for a variable
	star, ok := bare(x.X).(*syntax.Unary)
	ok = ok && star.Op == syntax.Star
	missing := func(v Type) {
		c.errorf(x.Sel, "no-member", "`"+c.fmt(v)+"`, one of the types of `"+c.fmt(deref(t))+"`, has no field `"+name+"`: find out first which one it is, with `is` or `match`")
	}
	for _, v := range c.w.info(o).variants {
		v = subst(v, args)
		m, f := c.memberDepth(v, name, false, 1)
		switch {
		case f == unsure && !m.part, f == absent && c.memberElsewhere(v, name):
			return
		case named && (f == absent || m.Method || m.part || !c.sharesFields(v)):
			missing(v)
			return
		case f == absent:
			lacks = v
			continue
		case m.Method || m.part || !c.sharesFields(v):
			if !ok || m.Method {
				return
			}
			have++ // V does not look for it there
		case have == 0:
			first, in = m.Type, v
		case known(first) && known(m.Type) && !identical(first, m.Type):
			c.errorf(x.Sel, "no-member", "`"+name+"` is `"+c.fmt(first)+"` in `"+c.fmt(in)+"` and `"+c.fmt(m.Type)+"` in `"+c.fmt(v)+"`: find out first which one it is, with `is` or `match`")
			return
		}
		have++
	}
	if lacks != nil && have > 1 {
		missing(lacks)
	}
}

// isNamed reports whether x is a variable, or a field of one.
func isNamed(x syntax.Expr) bool {
	for {
		switch y := x.(type) {
		case *syntax.Selector:
			x = y.X
		case *syntax.Paren:
			x = y.X
		case *syntax.Ident:
			return true
		default:
			return false
		}
	}
}

// ofOther reports the field x, called name, of what is known to be of type t, which lacks it: m is
// the one that another variant of the sum type has.
func (c *checker) ofOther(x *syntax.Selector, t Type, m *Member, name string) {
	if m.part && !m.Method && known(t) && isNamed(x.X) && c.ruled() && len(c.tparams) == 0 && !c.memberElsewhere(t, name) {
		c.errorf(x.Sel, "no-member", "it is a `"+c.fmt(deref(t))+"` here, which has no field `"+name+"`")
	}
}

// loneLambda reports x, the value of a new variable, if it is a lambda: nothing tells what its
// parameters are.
func (c *checker) loneLambda(x syntax.Expr) {
	if l, ok := bare(x).(*syntax.Lambda); ok && len(l.Params) > 0 && c.ruled() {
		c.errorf(l, "misplaced", "nothing tells the types of what `|...|` takes here: write a function, as in `fn (a int) int { ... }`")
	}
}

// renamedInC reports whether V writes its own functions called name with another name in C, where there is one with that name. It does
// so for a function of C that is called without the `C.`, and then there is none.
func renamedInC(name string) bool {
	if strings.Contains(" "+takenInC+" ", " "+name+" ") {
		return true
	}
	last := len(name) - 1
	return strings.Contains(" "+mathOfC+" ", " "+name+" ") || (name[last] == 'f' || name[last] == 'l') && strings.Contains(" "+mathOfC+" ", " "+name[:last]+" ") // sinf and sinl
}

const (
	takenInC = "abort abs access alloca atexit atoi basename canonicalize clock close connect div drem dup2 execlp execvp fcntl fork getenv " +
		"index j0 j1 jn listen memcmp memcpy memmove memset mktemp open pipe printf raise read realpath register scalb select send " +
		"setenv signal snprintf strcmp strlen strncmp strncpy strrchr strstr truncate unix wait y0 y1 yn"
	mathOfC = "acos acosh asin asinh atan atan2 atanh cbrt ceil copysign cos cosh erf erfc exp exp2 expm1 fabs fdim floor fma fmax " +
		"fmin fmod frexp hypot ldexp lgamma llrint llround log log10 log1p log2 logb lrint lround modf nan nearbyint nextafter " +
		"nexttoward pow remainder remquo rint round scalbln scalbn sin sinh sqrt tan tanh tgamma trunc"
)
