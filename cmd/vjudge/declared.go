package main

import (
	"os"
	"runtime"
	"slices"
	"strings"
	"sync"
	"unicode"

	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// declared is a name that something declares.
type declared struct {
	spot
	kind  string      // field, method, fn, value, type, local or label
	lang  string      // C or JS
	owner string      // the type that has it, if any does
	typ   string      // its type as the code writes it, the whole signature for a function
	ups   []string    // the types that a type embeds or is made of
	sum   bool        // it is one of ups
	value syntax.Expr // where it takes its type from if it has none
	item  bool        // it is one of those of value
	in    syntax.Node // what a local can be used in, nil for the whole of a script
	from  int         // and from where
	apart bool        // it is in a $if
	mod   string      // the module of the file
}

// declarations lists what the files declare for others, by name.
func declarations(c *corpus) map[string][]declared {
	out := map[string][]declared{}
	var mu sync.Mutex
	var wg sync.WaitGroup
	work := make(chan string)
	for range runtime.GOMAXPROCS(0) {
		wg.Go(func() {
			for p := range work {
				src, _ := os.ReadFile(p)
				list := declaredIn(syntax.Parse(string(src)), c.rel(p))
				mu.Lock()
				for name, all := range list {
					for _, d := range all {
						if d.kind != "local" && d.kind != "label" {
							d.value = nil // it would keep the tree of the file
							out[name] = append(out[name], d)
						}
					}
				}
				mu.Unlock()
			}
		})
	}
	for _, p := range c.all {
		work <- p
	}
	close(work)
	wg.Wait()
	return out
}

// declaredIn lists what a file declares, by name.
func declaredIn(f *syntax.File, path string) map[string][]declared {
	f.Fill()
	out := map[string][]declared{}
	apart := false
	add := func(id *syntax.Ident, d declared) {
		if id != nil {
			d.spot, d.apart, d.mod = spot{path, id.Pos()}, apart, moduleOf(f)
			name := strings.TrimPrefix(id.Name, "@")
			out[name] = append(out[name], d)
		}
	}
	text := func(x syntax.Expr) string {
		if x == nil {
			return ""
		}
		return f.Src[x.Pos():x.End()]
	}
	texts := func(list []syntax.Expr) (out []string) {
		for _, x := range list {
			out = append(out, text(x))
		}
		return out
	}
	sig := func(fn *syntax.FnDecl) string { return "fn " + f.Src[fn.Name.Pos():max(fn.Name.End(), fn.Sig.End())] }
	face := ""         // the interface that the methods belong to
	var fn syntax.Node // the function that a label belongs to
	label := func(id *syntax.Ident) { add(id, declared{kind: "label", in: fn}) }
	var visit func(n, in syntax.Node)
	visit = func(n, in syntax.Node) {
		params := func(list []*syntax.Param) {
			for _, p := range list {
				add(p.Name, declared{kind: "local", typ: text(p.Type), in: in, from: p.Pos()})
			}
		}
		types := func(list []*syntax.Ident) {
			for _, id := range list {
				add(id, declared{kind: "local", in: n, from: n.Pos()})
			}
		}
		fields := func(list []*syntax.Field, lang, owner string) (ups []string) {
			for _, x := range list {
				id := x.Name
				if id == nil { // it embeds a type, which gives it the name
					ups = append(ups, text(x.Type))
					id = last(x.Type)
				}
				add(id, declared{kind: "field", lang: lang, owner: owner, typ: text(x.Type)})
			}
			return ups
		}
		switch n := n.(type) {
		case *syntax.ConstSpec:
			d := declared{kind: "value", lang: n.Lang, typ: text(n.Type), value: n.Value}
			if n.Static != nil {
				d.owner = n.Static.Name
			}
			add(n.Name, d)
		case *syntax.GlobalSpec:
			add(n.Name, declared{kind: "value", lang: n.Lang, typ: text(n.Type), value: n.Value})
		case *syntax.StructDecl:
			ups := fields(n.Fields, n.Lang, nameOf(n.Name))
			add(n.Name, declared{kind: "type", lang: n.Lang, ups: ups})
			types(n.TypeParams)
		case *syntax.InterfaceDecl:
			ups := append(fields(n.Fields, n.Lang, nameOf(n.Name)), texts(n.Embeds)...)
			add(n.Name, declared{kind: "type", lang: n.Lang, ups: ups})
			types(n.TypeParams)
			face = nameOf(n.Name)
			defer func() { face = "" }()
		case *syntax.TypeDecl:
			add(n.Name, declared{kind: "type", lang: n.Lang, ups: texts(n.Variants), sum: len(n.Variants) > 1})
			types(n.TypeParams)
			isCall := func(x syntax.Expr) bool { _, ok := x.(*syntax.Call); return ok }
			for _, v := range n.Variants { // type Opt[T] = Some(T) | None
				if c, ok := v.(*syntax.Call); ok {
					v = c.Fn
				} else if !slices.ContainsFunc(n.Variants, isCall) {
					continue
				}
				if id, ok := v.(*syntax.Ident); ok {
					add(id, declared{kind: "field", owner: nameOf(n.Name), typ: nameOf(n.Name)})
				}
			}
		case *syntax.EnumDecl:
			add(n.Name, declared{kind: "type"})
			for _, x := range n.Fields {
				add(x.Name, declared{kind: "field", owner: nameOf(n.Name), typ: nameOf(n.Name)})
			}
		case *syntax.LabelStmt:
			label(n.Name)
		case *syntax.FnDecl:
			d := declared{kind: "fn", lang: n.Lang, typ: sig(n)}
			in = n
			defer func(old syntax.Node) { fn = old }(fn)
			fn = n
			if n.Receiver != nil {
				_, d.owner = split(text(n.Receiver.Type))
				d.kind = "method"
				params([]*syntax.Param{n.Receiver})
				if x, ok := bare(n.Receiver.Type).(*syntax.Index); ok { // the T of `fn (x Foo[[]T]) name()`
					for _, a := range x.Args {
						syntax.Walk(a, func(a syntax.Node) bool {
							if id, ok := a.(*syntax.Ident); ok && len(id.Name) == 1 {
								types([]*syntax.Ident{id})
							}
							return true
						})
					}
				}
			} else if n.Static != nil {
				d.owner = n.Static.Name
			}
			if face != "" {
				d.kind, d.owner = "method", face
			}
			add(n.Name, d)
			types(n.TypeParams)
			params(n.Params)
		case *syntax.StructLit:
			if _, ok := n.Type.(*syntax.StructType); ok { // struct { a: 1 }
				for _, a := range n.Fields {
					add(a.Name, declared{kind: "field", owner: "struct"})
				}
			}
		case *syntax.FnLit:
			for _, id := range n.TypeParams {
				if !slices.ContainsFunc(out[id.Name], func(d declared) bool { return d.in != nil && id.Pos() < d.in.End() }) {
					types([]*syntax.Ident{id}) // the function around does not have it
				}
			}
			in = n
			params(n.Params)
			defer func(old syntax.Node) { fn = old }(fn)
			fn = n
		case *syntax.FnType:
			in = n
			params(n.Params)
		case *syntax.Lambda:
			in = n
			for _, b := range n.Params {
				add(b.Name, declared{kind: "local", in: in, from: b.Pos()})
			}
		case *syntax.DefineStmt:
			for i, b := range n.Vars {
				d := declared{kind: "local", in: in, from: n.End()}
				if len(n.Vars) == len(n.Rhs) {
					d.value = n.Rhs[i]
				}
				add(b.Name, d)
			}
		case *syntax.Guard:
			for _, b := range n.Vars {
				d := declared{kind: "local", in: in, from: n.End()}
				if len(n.Vars) == 1 {
					d.value = n.X
				}
				add(b.Name, d)
			}
		case *syntax.ForIn:
			in = n
			label(n.Label)
			for i, b := range n.Vars {
				d := declared{kind: "local", in: in, from: n.X.End()}
				if sel, ok := n.X.(*syntax.Selector); ok && n.Comptime {
					d.typ = reflected[sel.Sel.Name]
				} else if i == len(n.Vars)-1 {
					d.value, d.item = n.X, true
				}
				add(b.Name, d)
			}
		case *syntax.MatchBranch:
			in = n
			for _, x := range n.Conds { // Shape.Circle(radius) {
				c, ok := x.(*syntax.Call)
				if !ok || last(c.Fn) == nil || !unicode.IsUpper(rune(last(c.Fn).Name[0])) {
					continue
				}
				for _, a := range c.Args {
					if id, ok := a.X.(*syntax.Ident); ok {
						add(id, declared{kind: "local", in: in, from: id.Pos()})
					}
				}
			}
		case *syntax.For:
			in = n
			label(n.Label)
		case *syntax.Block, *syntax.IfBranch, *syntax.SelectBranch:
			in = n
		}
		syntax.Children(n, func(x syntax.Node) { visit(x, in) })
	}
	for _, d := range f.Decls {
		_, apart = d.(*syntax.ComptimeIfDecl)
		visit(d, nil)
	}
	return out
}

// reflected has the types of builtin that tell what a type has: $for x in T.fields.
var reflected = map[string]string{"fields": "FieldData", "methods": "FunctionData", "values": "EnumData",
	"attributes": "VAttribute", "variants": "VariantData", "params": "FunctionParam"}

func moduleOf(f *syntax.File) string {
	if f.Module == nil {
		return "main"
	}
	return f.Module.Name.Name
}

func nameOf(id *syntax.Ident) string {
	if id == nil {
		return "struct"
	}
	return strings.TrimPrefix(id.Name, "@")
}

// last returns the name of a type without its module.
func last(x syntax.Expr) *syntax.Ident {
	switch x := bare(x).(type) {
	case *syntax.Ident:
		return x
	case *syntax.Selector:
		return x.Sel
	case *syntax.Index:
		return last(x.X)
	}
	return nil
}

// bare returns a type without its `&`, `?` and the like.
func bare(x syntax.Expr) syntax.Expr {
	for {
		p, ok := x.(*syntax.PrefixType)
		if !ok {
			return x
		}
		x = p.X
	}
}

// local returns what declares a local that a place of the file can use: the last one
// before it.
func (n *namesOf) local(name string, off int) (out declared, ok bool) {
	for _, d := range n.own[name] {
		if d.kind == "local" && (d.from <= off || d.off == off) && (d.in == nil || d.in.Pos() <= off && off < d.in.End()) && (!ok || d.off > out.off) {
			out, ok = d, true
		}
	}
	return out, ok
}

// declared tells what declares the name that is at a place.
func (n *namesOf) declared(at spot, name string) declared {
	list := n.known
	if at.path == n.rel {
		list = n.own
	}
	for _, d := range list[strings.TrimPrefix(name, "@")] {
		if d.spot == at {
			return d
		}
	}
	return declared{spot: at, kind: "local"}
}
