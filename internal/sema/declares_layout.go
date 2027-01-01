package sema

import (
	"math"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of the attributes that are for the C that it writes: where the fields of a
// struct are, the names that it exports, and the structs that C has already.

// layoutSizes are the bytes of the fields that a struct can have if it says where they are.
var layoutSizes = map[string]int64{
	"u8": 1, "i8": 1, "bool": 1, "char": 1, "u16": 2, "i16": 2, "u32": 4, "i32": 4, "rune": 4, "f32": 4, "u64": 8, "i64": 8, "f64": 8,
	"int": 8, "usize": 8, "isize": 8, "u128": 16, "i128": 16,
}

// attrNumber returns the number that the attribute name gives. is tells whether it is there, and ok whether it is a number.
func attrNumber(attrs []*syntax.Attr, src, name string) (n int64, is, ok bool) {
	rest, is := attrAfter(attrs, src, name)
	if !is {
		return 0, false, true
	}
	text, _ := strings.CutPrefix(strings.TrimLeft(rest, " \t"), ":")
	text = firstWord(text)
	n, err := strconv.ParseInt(text, 10, 64)
	return n, true, err == nil && text[0] >= '0' && text[0] <= '9' && len(text) <= 10 && n <= math.MaxInt32
}

// layout reports what is wrong with a struct that says with @[size] or @[offset] where its fields are.
func (c *checker) layout(d *syntax.StructDecl) {
	src := c.unit.File.Src
	offset := func(f *syntax.Field) bool { return len(f.Attrs) > 0 && hasAttr(f.Attrs, src, "offset") }
	size, sized, ok := attrNumber(d.Attrs, src, "size")
	if d.Name == nil || !c.plain() || !sized && !slices.ContainsFunc(d.Fields, offset) {
		return
	}
	bad := func(n syntax.Node, msg string) { c.rule(n, Error, "attribute", msg) }
	number := func(n syntax.Node, name string) {
		bad(n, "`@["+name+"]` needs a number of bytes, as in `@["+name+": 8]`")
	}
	switch {
	case d.Lang != "" || len(d.Fields) == 0 || d.Union || len(d.TypeParams) > 0 || hasAttr(d.Attrs, src, "soa"):
		bad(d.Name, "only a struct of V with fields, and without type parameters, can say where they are")
		return
	case hasAttr(d.Attrs, src, "minify") || hasAttr(d.Attrs, src, "_pack"):
		bad(d.Name, "a struct that says where its fields are cannot be `@[minify]` nor `@[_pack]`")
		return
	case !ok:
		number(d.Name, "size")
		return
	}
	packed := hasAttr(d.Attrs, src, "packed") || hasAttr(d.Attrs, src, "_packed")
	align, aligned, ok := attrNumber(d.Attrs, src, "aligned")
	if rest, _ := attrAfter(d.Attrs, src, "aligned"); aligned && !strings.HasPrefix(strings.TrimLeft(rest, " \t"), ":") {
		align = 16
	} else if !ok {
		number(d.Name, "aligned")
		return
	} else if aligned && (align == 0 || align&(align-1) != 0) {
		bad(d.Name, "a struct is aligned to a power of two, as in `@[aligned: 8]`")
		return
	}
	align = max(align, 1)
	up := func(n, by int64) int64 { return (n + by - 1) / by * by }
	end := int64(0)
	for _, f := range d.Fields {
		at := syntax.Node(f.Type)
		if f.Name != nil {
			at = f.Name
		}
		width, ok := layoutSizes[c.text(f.Type)]
		if !ok || f.Name == nil {
			bad(at, "only numbers, `bool`, `char` and `rune` can be in a struct that says where its fields are, not `"+c.text(f.Type)+"`")
			return
		}
		by := width
		if packed {
			by = 1
		}
		align = max(align, by)
		from := up(end, by)
		if n, is, ok := attrNumber(f.Attrs, src, "offset"); !ok {
			number(at, "offset")
			return
		} else if is {
			from = n
		}
		if from < end {
			bad(at, "the field before ends at the byte "+strconv.FormatInt(end, 10)+": this one cannot be at "+strconv.FormatInt(from, 10))
			return
		}
		if from%by != 0 {
			bad(at, "a `"+c.text(f.Type)+"` is at a multiple of "+strconv.FormatInt(by, 10)+" bytes, unless the struct is `@[packed]`")
			return
		}
		end = from + width
	}
	least := up(end, align)
	if least > math.MaxInt32 {
		bad(d.Name, "a struct that says where its fields are has up to "+strconv.Itoa(math.MaxInt32)+" bytes")
	} else if sized && (size < least || size%align != 0) {
		bad(d.Name, "the size of `"+d.Name.Name+"` has to be "+strconv.FormatInt(least, 10)+" at least, and a multiple of "+strconv.FormatInt(align, 10))
	}
}

// policy reports what the attribute `overflow` of a function says, if that is not what to do when a number does not fit.
func policy(rest string) string {
	text, ok := strings.CutPrefix(rest, ":")
	if !ok {
		return "`overflow` needs what to do when a number does not fit: `@[overflow: 'wrap']` or `@[overflow: 'trap']`"
	}
	if text = strings.Trim(firstWord(text), `'"`); text != "wrap" && text != "trap" {
		return "`overflow` is `'wrap'` or `'trap'`, not `'" + text + "'`"
	}
	return ""
}

// takenByC are the names that C, or the C that V writes, has for something else.
var takenByC = func() map[string]bool {
	m := map[string]bool{}
	for name := range strings.FieldsSeq(`auto break case char const continue default do double else enum extern float for goto if inline int
		long register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while
		i8 i16 i32 i64 u8 byte u16 u32 u64 bool voidptr int_literal float_literal chan string array Array map mapnode DenseArray SortedMap
		__v_option __v_result IError true false elem_size c_name rint y0 y1 yn j0 j1 jn drem scalb`) {
		m[name] = true
	}
	return m
}()

// exportName returns the name that the attribute `export` gives to something for C.
func exportName(attrs []*syntax.Attr, src string) (name string, ok bool) {
	rest, ok := attrAfter(attrs, src, "export")
	if ok {
		rest, ok = strings.CutPrefix(strings.TrimLeft(rest, " \t"), ":")
	}
	return strings.Trim(firstWord(rest), `'"`), ok
}

// exports calls f for what the file exports with a name that C does not take, or that something else has.
func (in *Info) exports(f func(*Unit, Diag)) {
	src := in.Unit.File.Src
	var names map[string]bool
	look := func(name string, at syntax.Span) {
		msg := ""
		if name == "" {
			return
		} else if takenByC[name] || name[0] >= '0' && name[0] <= '9' || strings.ContainsFunc(name, func(r rune) bool { return r > 127 || !isWord(byte(r)) }) {
			msg = "C does not take `" + name + "` for a name"
		} else if names[name] {
			msg = "`" + name + "` is already the name of something else for C"
		}
		if names == nil {
			names = map[string]bool{}
		}
		if names[name] = true; msg != "" {
			f(in.Unit, Diag{Span: at, Severity: Error, Code: "attribute", Msg: msg})
		}
	}
	for _, d := range in.Unit.File.Decls {
		switch d := d.(type) {
		case *syntax.ConstDecl:
			if len(d.Attrs) == 0 {
				continue
			}
			if name, ok := exportName(d.Attrs, src); ok {
				for _, s := range d.Specs {
					look(name, s.Name.Span)
				}
			}
		case *syntax.FnDecl:
			if len(d.Attrs) == 0 || len(d.TypeParams) > 0 || d.Name == nil {
				continue
			}
			if name, ok := exportName(d.Attrs, src); ok {
				look(name, d.Name.Span)
			}
		}
	}
}

// otherView reports whether a and b, two declarations of the same struct of C, cannot both be right: each can have only some of
// its fields, in any order, but what they have has to be the same.
func (w *World) otherView(a, b *Object) bool {
	da, _ := a.Node.(*syntax.StructDecl)
	db, _ := b.Node.(*syntax.StructDecl)
	if da == nil || db == nil {
		return false
	}
	fa, fb := w.info(a).fields, w.info(b).fields
	if len(fa) == 0 || len(fb) == 0 {
		return false
	}
	if da.Union != db.Union {
		return true
	}
	both, inOrder := 0, true
	for i, x := range fa {
		j := slices.IndexFunc(fb, func(y *Object) bool { return y.Name == x.Name })
		if j < 0 {
			continue
		}
		if t, u := w.Under(a.Pkg, x.Type), w.Under(b.Pkg, fb[j].Type); known(t) && known(u) && !identical(t, u) {
			return true
		}
		both++
		inOrder = inOrder && i == j
	}
	return !da.Union && (both < min(len(fa), len(fb)) || len(fa) == len(fb) && !inOrder)
}
