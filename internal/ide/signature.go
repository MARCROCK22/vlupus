package ide

import (
	"slices"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Signature describes the call around a place.
type Signature struct {
	Label  string
	Params [][2]int // where each parameter is in Label
	Active int      // the parameter being written
	Doc    string
}

// SignatureHelp describes the innermost call whose arguments contain off.
func SignatureHelp(s *cache.Snapshot, path string, off int) *Signature {
	v, off := near(s, path, off)
	if v == nil {
		return nil
	}
	call := v.in.WrittenCall(off)
	if call == nil || call.Fn == nil {
		return nil
	}
	nodes := v.in.Unit.File.PathTo(off)
	for i := len(nodes) - 1; i >= 0 && nodes[i] != syntax.Node(call.Call); i-- {
		switch n := nodes[i].(type) {
		case *syntax.Block: // inside the body of a callback the outer call no longer matters
			if int(n.P) < off && (off < n.End() || n.RBrace < 0) {
				return nil
			}
		case *syntax.Call: // nothing is known of this one, unless it is a cast
			if _, cast := sema.AsType(v.in.TypeOf(n.Fn)); !cast && int(n.LParen) < off && (off < n.End() || n.RParen < 0) {
				return nil
			}
		}
	}
	out := &Signature{Doc: docOf(call.Obj)}
	// What a declaration says is there also when the type is not known.
	decl := &syntax.FnDecl{}
	if call.Obj != nil {
		if d, ok := call.Obj.Node.(*syntax.FnDecl); ok {
			decl = d
		}
	}
	written := func(x syntax.Expr) string {
		if x == nil {
			return ""
		}
		return strings.Join(strings.Fields(call.Obj.Unit.File.Src[x.Pos():x.End()]), " ")
	}
	var b strings.Builder
	name := call.Name[strings.LastIndexByte(call.Name, '.')+1:]
	if call.Obj != nil {
		name = call.Obj.Name
	}
	b.WriteString("fn ")
	b.WriteString(name)
	b.WriteByte('(')
	for i, p := range call.Fn.Params {
		if i > 0 {
			b.WriteString(", ")
		}
		from := b.Len()
		b.WriteString(p.Prefix())
		if p.Name != "" {
			b.WriteString(p.Name)
			b.WriteByte(' ')
		}
		text := ""
		if p.Type != nil {
			text = v.fmt(p.Type)
		}
		switch {
		case len(decl.Params) == len(call.Fn.Params) && (text == "" || strings.HasSuffix(text, "struct") || strings.Contains(text, "unknown")): // with its fields
			b.WriteString(written(decl.Params[i].Type))
		case call.Fn.Variadic && i == len(call.Fn.Params)-1:
			b.WriteString("...")
			fallthrough
		default:
			b.WriteString(text)
		}
		if p.Name == "" && b.Len() == from {
			b.WriteString("any")
		}
		label := strings.TrimSuffix(b.String(), " ")
		b.Reset()
		b.WriteString(label)
		out.Params = append(out.Params, [2]int{from, b.Len()})
	}
	b.WriteString(")")
	result := written(decl.Ret)
	if text := v.fmt(call.Fn.Ret); call.Fn.Ret != nil && (result == "" || !strings.Contains(text, "unknown")) {
		result = text
	}
	if result != "" {
		b.WriteByte(' ')
		b.WriteString(result)
	}
	out.Label = b.String()

	var last *syntax.Arg // that begins before off
	for _, a := range call.Call.Args {
		if a.Pos() > off {
			break
		}
		if last != nil && (last.Name == nil || a.Name == nil) { // `name: value` arguments fill one struct
			out.Active++
		}
		last = a
	}
	// A line can end without a comma.
	if last != nil && last.Name == nil && last.End() < off && strings.Contains(v.in.Unit.File.Src[last.End():off], ",") {
		out.Active++
	}
	if at, are := call.ByName(v.in.World, v.in.Pkg); are && last != nil {
		if i := slices.Index(call.Call.Args, last); at[i] >= 0 {
			out.Active = at[i]
		}
	}
	out.Active = min(out.Active, max(0, len(out.Params)-1)) // variadic
	return out
}
