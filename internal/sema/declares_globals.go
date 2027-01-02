package sema

import (
	"sync"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// This file has what V asks of the names of a whole module: a constant whose value needs itself,
// one that is not at the top level, and a variable with the name of a global.

// globals are the global variables that a file can use without their module, by name.
type globals struct {
	once sync.Once
	of   map[string]*Object
}

// global finds the one called name. V knows those of everything that it compiles: here only what
// the file imports counts.
func (in *Info) global(name string) *Object {
	g := &in.globals
	g.once.Do(func() {
		add := func(p *Package) {
			for ; p != nil && !p.every; p = p.Base {
				for _, o := range p.globals {
					if !o.Unsure && !o.rare && !o.flagged() && o.Lang == "" {
						if g.of == nil {
							g.of = map[string]*Object{}
						}
						g.of[o.Name] = o
					}
				}
			}
		}
		add(in.World.Builtin)
		for _, im := range in.Unit.Imports {
			if key := in.World.Resolve(in.Unit, im.Path); key != "" && len(im.guards) == 0 {
				add(in.World.from(in.Pkg, key))
			}
		}
		add(in.Pkg)
	})
	return g.of[name]
}

// hides reports a local with the name of a global.
func (c *checker) hides(id *syntax.Ident, name string) {
	if c.info == nil || c.mute > 0 || c.info.in.global(name) == nil || !c.ruled() {
		return
	}
	c.rule(id, Error, "redefined", "`"+name+"` is already the name of a global variable: use another one")
}

// needless reports the capture of a global, which any function can use.
func (c *checker) needless(id *syntax.Ident) bool {
	if c.info == nil || c.info.in.global(Plain(id.Name)) == nil || !c.ruled() {
		return false
	}
	c.rule(id, Error, "capture", "`"+id.Name+"` is a global variable: use it without capturing it")
	return true
}

// inner reports constants declared inside a function.
func (c *checker) inner(d *syntax.ConstDecl) {
	if c.ruled() {
		c.rule(d, Error, "misplaced", "a constant can only be declared outside of functions: use `:=` here")
	}
}

// circular reports the constant d if its value needs itself. Its value has used what is in uses.
func (c *checker) circular(d *syntax.ConstSpec, uses []Use) {
	var own *Object
	for _, u := range uses {
		o := u.Obj
		if o == nil || o.Kind != ConstObj || o.Pkg != c.pkg && o.Pkg != c.pkg.Base || o.Lang != "" {
			continue
		}
		if !c.ruled() {
			return
		}
		if o.Node != syntax.Node(d) && o.ends() {
			continue
		}
		if own == nil {
			if own = c.pkg.Lookup(Plain(d.Name.Name)); d.Static != nil {
				own = c.pkg.static(Plain(d.Static.Name), Plain(d.Name.Name))
			}
			if own == nil || own.Node != syntax.Node(d) || own.twin || own.Unsure {
				return
			}
		}
		at := syntax.Node(nil)
		addressed := false
		syntax.Walk(d.Value, func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.FnLit, *syntax.Lambda:
				return o == own // V looks there for its name alone
			case *syntax.Unary:
				addressed = addressed || n.Op == syntax.Amp && n.Pos() <= u.Span.Pos() && u.Span.End() <= n.End()
			case *syntax.Ident:
				if n.Span == u.Span {
					at = n
				}
			}
			return at == nil
		})
		if at == nil || o == own && addressed && fixedList(d.Value) || o != own && !o.needs(own, map[*Object]bool{}) {
			continue
		}
		c.rule(at, Error, "constant-cycle", "the value of `"+own.Full()+"` depends on itself")
		return
	}
}

// fixedList reports whether x is a list with a fixed length, which can hold references to itself.
func fixedList(x syntax.Expr) bool {
	l, ok := x.(*syntax.ArrayLit)
	return ok && l.Fixed
}

type (
	constNeeds struct{ o *Object }
	constEnds  struct{ o *Object }
)

// needed returns the constants of its module that the value of the constant o names.
func (o *Object) needed() []*Object {
	d, ok := o.Node.(*syntax.ConstSpec)
	if !ok || d.Value == nil || o.twin || o.Unsure {
		return nil
	}
	return o.Pkg.Keep(constNeeds{o}, func() any {
		var out []*Object
		local := false
		var look func(n syntax.Node) bool
		look = func(n syntax.Node) bool {
			switch n := n.(type) {
			case *syntax.FnLit, *syntax.Lambda, *syntax.EnumVal:
				return false
			case *syntax.Binding:
				local = true
			case *syntax.Selector:
				if id, ok := n.X.(*syntax.Ident); ok {
					if x := o.Pkg.static(Plain(id.Name), Plain(n.Sel.Name)); x != nil && x.Kind == ConstObj {
						out = append(out, x)
					}
				}
				syntax.Walk(n.X, look)
				return false
			case *syntax.Arg:
				syntax.Walk(n.X, look)
				return false
			case *syntax.Call:
				if id, ok := n.Fn.(*syntax.Ident); ok && o.Pkg.Function(id.Name) != nil {
					for _, a := range n.Args {
						syntax.Walk(a, look)
					}
					return false
				}
			case *syntax.Ident:
				if x := o.Pkg.Lookup(Plain(n.Name)); x != nil && x.Kind == ConstObj && x.Lang == "" {
					out = append(out, x)
				}
			}
			return !local
		}
		syntax.Walk(d.Value, look)
		if local { // that may have the name of a constant
			return []*Object(nil)
		}
		return out
	}).([]*Object)
}

// ends reports whether the value of the constant o leads to no cycle.
func (o *Object) ends() bool { return o.endsAfter(nil) }

func (o *Object) endsAfter(asked map[*Object]bool) bool {
	if asked[o] {
		return false
	}
	if v, ok := o.Pkg.kept.Load(constEnds{o}); ok {
		return v.(bool)
	}
	needed := o.needed()
	if len(needed) == 0 {
		return true
	}
	if asked == nil {
		asked = map[*Object]bool{}
	}
	asked[o] = true
	ends := true
	for _, x := range needed {
		ends = ends && x.endsAfter(asked)
	}
	delete(asked, o)
	o.Pkg.kept.Store(constEnds{o}, ends)
	return ends
}

// needs reports whether the value of the constant o needs that of x. seen are those that have
// been looked at.
func (o *Object) needs(x *Object, seen map[*Object]bool) bool {
	seen[o] = true
	for _, y := range o.needed() {
		if y == x || !seen[y] && !y.ends() && y.needs(x, seen) {
			return true
		}
	}
	return false
}
