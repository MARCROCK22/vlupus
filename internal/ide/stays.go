package ide

import (
	"context"
	"errors"
	"fmt"
	"path/filepath"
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
	if s.Config.VRoot == "" || isLocal(o) || !project.Within(o.Unit.Path, filepath.Dir(dir)) {
		return Location{}, false
	}
	full := o.Name
	if t, ok := s.World(s.Config.Target).OwnerOf(o).(*sema.Named); ok {
		full = t.Name + "." + full
	}
	texts := []string{o.Unit.Module + "." + full}
	if o.Unit.Module == "builtin" { // nobody has to name it
		texts = append(texts, full)
		if o.Kind != sema.EnumValueObj {
			texts = append(texts, o.Name)
		}
	}
	inC := []string{o.Name}
	for _, text := range texts {
		if strings.Contains(text, ".") {
			inC = append(inC, strings.ReplaceAll(text, ".", "__"))
		}
	}
	if !inside(roots, dir) {
		roots = []string{dir}
	}
	for _, path := range s.Naming(context.Background(), roots, nil, inC...) {
		rel, err := filepath.Rel(dir, path)
		if err != nil || strings.HasPrefix(rel, "..") || strings.Contains(rel, "test") {
			continue
		}
		f := s.File(path)
		src := f.Text()
		all := syntax.Span{E: int32(len(src))}
		for _, name := range inC[1:] {
			if found := words(f, all, name); len(found) > 0 {
				return found[0], true
			}
		}
		for _, name := range texts {
			for _, l := range words(f, all, name) {
				before, after := src[:l.Span.P], src[l.Span.E:]
				if (strings.HasSuffix(before, "'") || strings.HasSuffix(before, `"`) || name != o.Name && strings.HasSuffix(before, ".")) &&
					(strings.HasPrefix(after, "'") || strings.HasPrefix(after, `"`)) {
					return l, true
				}
			}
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
