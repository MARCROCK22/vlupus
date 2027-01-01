package ide

import (
	"context"
	"errors"
	"fmt"
	"iter"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Some names cannot change: another language has them, or V itself looks for them.

// stays tells why the name of a declaration has to stay, nil if it can change or if ctx ends
// before what the code of others does with it is known.
func stays(ctx context.Context, s *cache.Snapshot, roots []string, path string, o *sema.Object) error {
	switch {
	case o.Magic:
		return fmt.Errorf("`%s` is provided by the language", o.Name)
	case o.Kind == sema.ModuleObj && alias(o) == nil:
		return errors.New("modules are named after their directory, which this cannot change")
	case language(o) != "":
		return fmt.Errorf("`%s` is a name of %s", o.Name, language(o))
	case o.Unit == nil:
		return fmt.Errorf("`%s` has no declaration", o.Name)
	case special(s.World(s.Config.Target), o, o.Name):
		return fmt.Errorf("`%s` has a meaning of its own", o.Name)
	case o.Unit.Path != path && !inside(roots, o.Unit.Path):
		return fmt.Errorf("`%s` is declared outside of this project, in %s", o.Name, o.Unit.Path)
	}
	if file := ownTemplate(s, o); file != "" {
		return fmt.Errorf("`%s` is also the name of its template, %s", o.Name, filepath.Base(file))
	}
	if ctx.Err() != nil {
		return nil
	}
	if l, ok := inCompiler(ctx, s, roots, o); ok {
		return fmt.Errorf("the compiler of V looks for `%s` by its name, in %s", o.Name, where(l.File, l.Span))
	}
	if l, ok := ofAttribute(ctx, s, roots, path, o); ok {
		return fmt.Errorf("a `$if` can only ask for the `%s` of an attribute, as in %s", strings.Join(attribute, "`, `"), where(l.File, l.Span))
	}
	return nil
}

// attribute has what all the attributes have, which is all that V takes of one in a `$if`.
var attribute = []string{"name", "arg", "has_arg", "kind"}

// ofAttribute tells where a `$if` asks for a field of a struct that is an attribute, by the
// name of what all of them have.
func ofAttribute(ctx context.Context, s *cache.Snapshot, roots []string, path string, o *sema.Object) (Location, bool) {
	if o.Kind != sema.FieldObj || o.Owner == nil || !o.Owner.HasAttr("attribute") || !slices.Contains(attribute, o.Name) {
		return Location{}, false
	}
	refs, _ := uses(ctx, s, candidates(ctx, s, roots, path, o, o.Name), []*sema.Object{o}, false)
	for _, ref := range refs {
		asked := false
		for _, d := range s.Check(ref.File.Path).Unit.File.Decls {
			syntax.Walk(d, func(n syntax.Node) bool {
				if x, ok := n.(*syntax.If); ok && x.Comptime {
					for _, b := range x.Branches {
						asked = asked || b.Cond != nil && b.Cond.Pos() <= ref.Span.Pos() && ref.Span.End() <= b.Cond.End()
					}
				}
				return n.Pos() <= ref.Span.Pos() && ref.Span.End() <= n.End()
			})
		}
		if asked {
			return ref.Location, true
		}
	}
	return Location{}, false
}

// together tells why the first of some members, which have to share their name, cannot
// have another one: the name of one of the others has to stay. It is nil if ctx ends first.
func together(ctx context.Context, s *cache.Snapshot, roots []string, path string, all []*sema.Object) error {
	for _, o := range all[1:] {
		if err := stays(ctx, s, roots, path, o); err != nil {
			of := ownerName(o)
			if o.Owner == nil {
				if t, ok := s.World(s.Config.Target).OwnerOf(o).(*sema.Named); ok {
					of += "." + t.Name
				}
			}
			return fmt.Errorf("`%s` goes with the one of `%s`, and %v", o.Name, of, err)
		}
		if ctx.Err() != nil {
			return nil
		}
	}
	return nil
}

// language returns the one that the name of o belongs to, "" if it is V.
func language(o *sema.Object) string {
	if o.Lang != "" || o.Owner == nil {
		return o.Lang
	}
	if o.Kind == sema.FieldObj { // its struct may have no name, inside of one of C
		for _, d := range o.Unit.File.Decls {
			if d, ok := d.(*syntax.StructDecl); ok && d.Pos() <= o.Span.Pos() && o.Span.Pos() < d.End() {
				return d.Lang // the C code has the fields too
			}
		}
	}
	return o.Owner.Lang
}

// special reports whether V itself looks for something such as o by that name. The
// program would go on compiling with another one, and do something else.
func special(w *sema.World, o *sema.Object, name string) bool {
	if name == "" { // it is not written yet
		return false
	}
	switch o.Kind {
	case sema.StructObj:
		return name == "Context" && w.GivesContext(o)
	case sema.FnObj:
		switch name {
		case "main", "init", "cleanup":
			return true
		case "testsuite_begin", "testsuite_end", "before_each", "after_each":
			return project.IsTest(filepath.Base(o.Unit.Path))
		}
	case sema.MethodObj:
		if !isWord(name[0]) { // an operator
			return true
		}
		sig := w.Signature(o)
		if name == "html" && len(sig.Params) == 1 && sema.GivesPage(sig.Ret) {
			return true // $veb.html() calls it
		}
		if len(sig.Params) > 0 {
			return false
		}
		switch name {
		case "str", "free": // how a value is printed, and what frees it
			return true
		case "drop": // what destroys a value that nobody has any more
			return sig.Ret == sema.Void
		case "next": // for x in iterator {}
			_, iterates := sig.Ret.(*sema.Option)
			return iterates
		}
	}
	return false
}

// inCompiler tells where the compiler of V has the name of something of its library in a
// text, such as 'array.filter' or 'time__Time'. That is how it finds what the programs
// need, and what has a meaning that its code does not tell.
func inCompiler(ctx context.Context, s *cache.Snapshot, roots []string, o *sema.Object) (Location, bool) {
	dir := filepath.Join(s.Config.VRoot, "vlib", "v")
	if s.Config.VRoot == "" || isLocal(o) || !project.Within(o.Unit.Path, filepath.Dir(dir)) ||
		o.Unit.Module == "main" || project.IsTest(filepath.Base(o.Unit.Path)) {
		return Location{}, false
	}
	if !inside(roots, dir) {
		roots = []string{dir}
	}
	naming := func(names ...string) []string {
		return slices.DeleteFunc(s.Naming(ctx, roots, nil, names...), func(path string) bool {
			rel, ok := strings.CutPrefix(path, dir+string(filepath.Separator))
			return !ok || strings.Contains(rel, "test")
		})
	}
	full := o.Name
	w := s.World(s.Config.Target)
	t := w.OwnerOf(o)
	member, of := t != nil, ""
	switch t := t.(type) {
	case *sema.Named:
		of = t.Name
	case *sema.Basic:
		of = t.Name
	}
	if member {
		full = of + "." + full
	}
	texts := []string{o.Unit.Module + "." + full}
	inC := []string{strings.ReplaceAll(texts[0], ".", "__")}
	if o.Unit.Module == "builtin" { // nobody has to name it
		texts = append(texts, full)
		if member {
			inC = append(inC, of+"__"+o.Name)
			if _, basic := t.(*sema.Basic); !basic && o.Kind != sema.EnumValueObj && len(naming(of)) > 0 {
				texts = append(texts, o.Name)
			}
		}
	}
	short, whole := []string{o.Name}, slices.Clone(inC)
	generic := len(o.TypeParams()) > 0
	if generic { // an instance is called name_T_int
		short = append(short, o.Name+"_T_")
		for _, name := range inC {
			whole = append(whole, name+"_T_")
		}
	}
	owner := o.Unit.Module[strings.LastIndexByte(o.Unit.Module, '.')+1:]
	near := []string{owner}
	if member {
		near = []string{of, prefixC(o.Unit.Module) + of}
		self := w.DeclOf(o.Pkg, t)
		o.Pkg.Names(func(g *sema.Object) { // mod__global.name
			if g.Kind == sema.GlobalObj && self != nil && self.Same(w.DeclOf(o.Pkg, w.TypeOf(g))) {
				global := prefixC(o.Unit.Module) + g.Name
				inC, near = append(inC, global+"."+o.Name, global+"->"+o.Name), append(near, global)
			}
		})
	}
	near = naming(append(near, whole...)...)
	all := append(slices.Clip(inC), texts...)
	for _, path := range naming(append(short, whole...)...) {
		_, named := slices.BinarySearch(near, path)
		if !named && o.Unit.Module != "builtin" {
			continue // it has the name, but not that of its type or its module
		}
		if ctx.Err() != nil {
			return Location{}, false
		}
		f := s.File(path)
		src := f.Text()
		if named && o.Kind != sema.EnumValueObj && (member || o.Name != owner) {
			if at, ok := withOwner(f, o.Unit.Module, of, o.Name); ok {
				return at, true
			}
		}
		if named {
			if at, ok := composed(f, strings.TrimSuffix(o.Unit.Module+"."+of, "."), o.Name); ok {
				return at, true
			}
		}
		// All of them end with the name, so one look at the file is enough.
		for at := 0; ; {
			i := strings.Index(src[at:], o.Name)
			if i < 0 {
				break
			}
			if at += i + len(o.Name); at == len(src) {
				break
			}
			instance := generic && strings.HasPrefix(src[at:], "_T_")
			if isWord(src[at]) && !instance {
				continue
			}
			for i, name := range all {
				from := at - len(name)
				if from < 1 || src[from:at] != name || strings.HasPrefix(strings.TrimSpace(src[strings.LastIndexByte(src[:from], '\n')+1:from]), "//") {
					continue
				}
				before, quoted := src[from-1], src[at] == '\'' || src[at] == '"' || instance
				// It writes @{mod.name(x)} in place of what a template has.
				written := src[at] == '(' && name != o.Name && (strings.HasSuffix(src[:from], `\${`) || strings.HasSuffix(src[:from], `@{`))
				if i < len(inC) && !isWord(before) || quoted && (before == '\'' || before == '"' || before == '.' && name != o.Name) || written {
					return Location{f, syntax.Span{P: int32(from), E: int32(at)}}, true
				}
			}
		}
	}
	return Location{}, false
}

// prefixC returns what the names of a module start with in C.
func prefixC(mod string) string { return mod[strings.LastIndexByte(mod, '.')+1:] + "__" }

// withOwner finds the name of something in a text, in a function that has that of its type in
// another, or that of its module if of is empty: V makes a value of the type there, or writes
// it in C as (mod__Type){.name = 1}, where mod__ may be a constant, as x->name, and as x.name if
// x is a variable of the type.
func withOwner(f *cache.File, mod, of, name string) (Location, bool) {
	quoted := func(text, name string) int {
		return max(strings.Index(text, "'"+name+"'"), strings.Index(text, `"`+name+`"`))
	}
	prefix, full := prefixC(mod), mod
	if of != "" {
		full += "." + of
	}
	constant := quoted(f.Text(), prefix) >= 0
	owned := func(text string) bool {
		return quoted(text, full) >= 0 || of != "" && (mod == "builtin" && quoted(text, of) >= 0 ||
			strings.Contains(text, "("+prefix+of+"){") || constant && strings.Contains(text, "}"+of+"){"))
	}
	variable := prefix + of + " " // mod__Type x = f(); and then x.name
	if !owned(f.Text()) && (of == "" || !strings.Contains(f.Text(), variable)) {
		return Location{}, false
	}
	for _, d := range f.Unit().File.Decls {
		text := f.Text()[d.Pos():d.End()]
		if of != "" && strings.Contains(text, variable) {
			for _, l := range words(f, syntax.Span{P: int32(d.Pos()), E: int32(d.End())}, name) {
				x, ok := strings.CutSuffix(f.Text()[d.Pos():l.Span.Pos()], ".")
				if x = x[strings.LastIndexAny(x, " (")+1:]; ok && x != "" && strings.Contains(text, variable+x+" ") {
					return l, true
				}
			}
		}
		at := quoted(text, name) + 1
		if of != "" {
			for _, in := range []struct{ before, after string }{{"{.", " = "}, {" .", " = "}, {"->", ")"}, {"->", " "}, {"->", ";"}} {
				if i := strings.Index(text, in.before+name+in.after); at == 0 && i >= 0 {
					at = i + len(in.before)
				}
			}
		}
		if at > 0 && owned(text) {
			at += d.Pos()
			return Location{f, syntax.Span{P: int32(at), E: int32(at + len(name))}}, true
		}
	}
	return Location{}, false
}

// composed finds a name where the compiler puts it after that of its type or module, as in
// 'mod.Type.${method}': in that function, in a line that calls it, in the value of a variable
// or of a field that it is called with, or in the function that this one gets its value from.
func composed(f *cache.File, typ, name string) (Location, bool) {
	src := f.Text()
	if !strings.Contains(src, "'"+typ+".${") {
		return Location{}, false
	}
	for _, d := range f.Unit().File.Decls {
		_, given, ok := strings.Cut(src[d.Pos():d.End()], "'"+typ+".${")
		fn, isFn := d.(*syntax.FnDecl)
		if !ok || !isFn {
			continue
		}
		given, _, _ = strings.Cut(given, "}")
		_, field, _ := strings.Cut(given, ".")
		for at := 0; ; at += len(name) {
			i := strings.Index(src[at:], "'"+name+"'")
			if i < 0 {
				break
			}
			at += i + 1
			line := src[strings.LastIndexByte(src[:at], '\n')+1 : at]
			if d.Pos() < at && at < d.End() || strings.Contains(line, fn.Name.Name+"(") || passed(f, at, fn.Name.Name) || field != "" && strings.Contains(line, field+":") {
				return Location{f, syntax.Span{P: int32(at), E: int32(at + len(name))}}, true
			}
		}
		for _, asked := range calledWith(src, fn.Name.Name) {
			for at := range wordsIn(src, asked+" := ") {
				from, _, isCall := strings.Cut(src[at+len(asked)+len(" := "):], "(")
				if !isCall || from == "" || strings.ContainsFunc(from, func(r rune) bool { return r > 127 || !isWord(byte(r)) }) {
					continue
				}
				for _, d := range f.Unit().File.Decls {
					g, ok := d.(*syntax.FnDecl)
					if !ok || g.Name.Name != from {
						continue
					}
					if i := strings.Index(src[d.Pos():d.End()], "'"+name+"'"); i >= 0 {
						at := d.Pos() + i + 1
						return Location{f, syntax.Span{P: int32(at), E: int32(at + len(name))}}, true
					}
				}
			}
		}
	}
	return Location{}, false
}

// calledWith returns the names after the first dot in the lines that call a function, from there
// on: method for f(x.method).
func calledWith(src, fn string) (names []string) {
	for at := range wordsIn(src, fn+"(") {
		line, _, _ := strings.Cut(src[at+len(fn)+1:], "\n")
		for {
			_, after, ok := strings.Cut(line, ".")
			if !ok {
				break
			}
			end := 0
			for end < len(after) && isWord(after[end]) {
				end++
			}
			if line = after; end > 0 {
				if !slices.Contains(names, after[:end]) {
					names = append(names, after[:end])
				}
				break
			}
		}
	}
	return names
}

// wordsIn finds the places where text is in src, not after a part of a word.
func wordsIn(src, text string) iter.Seq[int] {
	return func(yield func(int) bool) {
		for at := 0; ; at += len(text) {
			i := strings.Index(src[at:], text)
			if i < 0 {
				return
			}
			if at += i; (at == 0 || !isWord(src[at-1])) && !yield(at) {
				return
			}
		}
	}
}

// passed reports whether a function is called with the variable whose value has something at off.
func passed(f *cache.File, off int, fn string) bool {
	path := f.Unit().File.PathTo(off)
	return slices.ContainsFunc(path, func(n syntax.Node) bool {
		d, ok := n.(*syntax.DefineStmt)
		return ok && len(d.Vars) == 1 && regexp.MustCompile(`\b`+fn+`\(.*\b`+d.Vars[0].Name.Name+`\b`).MatchString(f.Text()[d.End():path[0].End()])
	})
}

// ownTemplate returns the template that V finds by the name of a function, "" if it has
// none.
func ownTemplate(s *cache.Snapshot, o *sema.Object) (file string) {
	d, ok := o.Node.(*syntax.FnDecl)
	if !ok || !hasTemplate(o.Unit.File.Src[d.Pos():d.End()]) {
		return ""
	}
	in := s.Check(o.Unit.Path)
	if in == nil {
		return ""
	}
	for _, d := range in.Unit.File.Decls {
		if fn, ok := d.(*syntax.FnDecl); ok && fn.Name.Span == o.Span {
			templatesOf(s, in, s.File(o.Unit.Path), d, func(_ syntax.Span, path string, own bool) {
				if own {
					file = path
				}
			})
		}
	}
	return file
}
