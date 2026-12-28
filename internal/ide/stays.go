package ide

import (
	"context"
	"errors"
	"fmt"
	"path/filepath"
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Some names cannot change: another language has them, or V itself looks for them.

// stays tells why the name of a declaration has to stay, nil if it can change.
func stays(s *cache.Snapshot, roots []string, path string, o *sema.Object) error {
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
	if l, ok := inCompiler(s, roots, o); ok {
		return fmt.Errorf("the compiler of V looks for `%s` by its name, in %s", o.Name, where(l.File, l.Span))
	}
	if file := ownTemplate(s, o); file != "" {
		return fmt.Errorf("`%s` is also the name of its template, %s", o.Name, filepath.Base(file))
	}
	return nil
}

// together tells why the first of some members, which have to share their name, cannot
// have another one: the name of one of the others has to stay.
func together(s *cache.Snapshot, roots []string, path string, all []*sema.Object) error {
	for _, o := range all[1:] {
		if err := stays(s, roots, path, o); err != nil {
			return fmt.Errorf("`%s` goes with the one of `%s`, and %v", o.Name, ownerName(o), err)
		}
	}
	return nil
}

// language returns the one that the name of o belongs to, "" if it is V.
func language(o *sema.Object) string {
	if o.Lang == "" && o.Owner != nil {
		return o.Owner.Lang // the C code has the fields too
	}
	return o.Lang
}

// special reports whether V itself looks for something such as o by that name. The
// program would go on compiling with another one, and do something else.
func special(w *sema.World, o *sema.Object, name string) bool {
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
func inCompiler(s *cache.Snapshot, roots []string, o *sema.Object) (Location, bool) {
	dir := filepath.Join(s.Config.VRoot, "vlib", "v")
	if s.Config.VRoot == "" || isLocal(o) || !project.Within(o.Unit.Path, filepath.Dir(dir)) ||
		o.Unit.Module == "main" || project.IsTest(filepath.Base(o.Unit.Path)) {
		return Location{}, false
	}
	if !inside(roots, dir) {
		roots = []string{dir}
	}
	naming := func(names ...string) []string {
		return slices.DeleteFunc(s.Naming(context.Background(), roots, nil, names...), func(path string) bool {
			rel, ok := strings.CutPrefix(path, dir+string(filepath.Separator))
			return !ok || strings.Contains(rel, "test")
		})
	}
	full := o.Name
	t, member := s.World(s.Config.Target).OwnerOf(o).(*sema.Named)
	if member {
		full = t.Name + "." + full
	}
	texts := []string{o.Unit.Module + "." + full}
	inC := []string{strings.ReplaceAll(texts[0], ".", "__")}
	if o.Unit.Module == "builtin" { // nobody has to name it
		texts = append(texts, full)
		if member {
			inC = append(inC, t.Name+"__"+o.Name)
			if o.Kind != sema.EnumValueObj && len(naming(t.Name)) > 0 {
				texts = append(texts, o.Name)
			}
		}
	}
	all := append(inC, texts...)
	short, whole := []string{o.Name}, slices.Clip(inC)
	generic := len(o.TypeParams()) > 0
	if generic { // an instance is called name_T_int
		short = append(short, o.Name+"_T_")
		for _, name := range inC {
			whole = append(whole, name+"_T_")
		}
	}
	whole = slices.Clip(whole)
	owner := o.Unit.Module[strings.LastIndexByte(o.Unit.Module, '.')+1:]
	if member {
		owner = t.Name
	}
	near := naming(append(whole, owner, prefixC(o.Unit.Module)+owner)...)
	for _, path := range naming(append(whole, short...)...) {
		_, named := slices.BinarySearch(near, path)
		if !named && o.Unit.Module != "builtin" {
			continue // it has the name, but not that of its type or its module
		}
		f := s.File(path)
		src := f.Text()
		if named && member && o.Kind != sema.EnumValueObj {
			if at, ok := withType(f, o.Unit.Module, t.Name, o.Name); ok {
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
				if from < 1 || src[from:at] != name {
					continue
				}
				before, quoted := src[from-1], src[at] == '\'' || src[at] == '"' || instance
				if i < len(inC) && !isWord(before) || quoted && (before == '\'' || before == '"' || before == '.' && name != o.Name) {
					return Location{f, syntax.Span{P: int32(from), E: int32(at)}}, true
				}
			}
		}
	}
	return Location{}, false
}

// prefixC returns what the names of a module start with in C.
func prefixC(mod string) string { return mod[strings.LastIndexByte(mod, '.')+1:] + "__" }

// withType finds the name of a member in a text, in a function that has that of its type in
// another: V makes a value of the type there, or writes it in C as (mod__Type){.name = 1},
// where mod__ may be a constant.
func withType(f *cache.File, mod, of, name string) (Location, bool) {
	quoted := func(text, name string) int {
		return max(strings.Index(text, "'"+name+"'"), strings.Index(text, `"`+name+`"`))
	}
	prefix := prefixC(mod)
	constant := quoted(f.Text(), prefix) >= 0
	typed := func(text string) bool {
		return quoted(text, mod+"."+of) >= 0 || mod == "builtin" && quoted(text, of) >= 0 ||
			strings.Contains(text, "("+prefix+of+"){") || constant && strings.Contains(text, "}"+of+"){")
	}
	if !typed(f.Text()) {
		return Location{}, false
	}
	for _, d := range f.Unit().File.Decls {
		text := f.Text()[d.Pos():d.End()]
		at := quoted(text, name)
		for _, before := range []string{"{.", " ."} {
			if at < 0 {
				if at = strings.Index(text, before+name+" = "); at >= 0 {
					at++
				}
			}
		}
		if at >= 0 && typed(text) {
			at += d.Pos() + 1
			return Location{f, syntax.Span{P: int32(at), E: int32(at + len(name))}}, true
		}
	}
	return Location{}, false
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
			templates(s, s.File(o.Unit.Path), d, func(_ syntax.Span, path string, own bool) {
				if own {
					file = path
				}
			})
		}
	}
	return file
}
