package ide

import (
	"strings"

	"github.com/MARCROCK22/vlupus/internal/cache"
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
	call := v.in.CallAt(off)
	if call == nil || call.Fn == nil {
		return nil
	}
	// Inside the body of a callback the outer call no longer matters.
	nodes := v.in.Unit.File.PathTo(off)
	for i := len(nodes) - 1; i >= 0 && nodes[i] != syntax.Node(call.Call); i-- {
		if b, ok := nodes[i].(*syntax.Block); ok && int(b.P) < off {
			return nil
		}
	}
	out := &Signature{Doc: docOf(call.Obj)}
	var b strings.Builder
	name := call.Name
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
		if p.Mut {
			b.WriteString("mut ")
		}
		if p.Name != "" {
			b.WriteString(p.Name)
			b.WriteByte(' ')
		}
		if call.Fn.Variadic && i == len(call.Fn.Params)-1 {
			b.WriteString("...")
		}
		if p.Type != nil {
			b.WriteString(v.fmt(p.Type))
		} else if p.Name == "" {
			b.WriteString("any")
		}
		label := strings.TrimSuffix(b.String(), " ")
		b.Reset()
		b.WriteString(label)
		out.Params = append(out.Params, [2]int{from, b.Len()})
	}
	b.WriteString(")")
	if r := v.fmt(call.Fn.Ret); call.Fn.Ret != nil && r != "" {
		b.WriteByte(' ')
		b.WriteString(r)
	}
	out.Label = b.String()

	for i, a := range call.Call.Args {
		next := off
		if i+1 < len(call.Call.Args) {
			next = min(off, call.Call.Args[i+1].Pos())
		}
		if a.End() < next && strings.Contains(v.in.Unit.File.Src[a.End():next], ",") {
			out.Active = i + 1
		}
	}
	out.Active = min(out.Active, max(0, len(out.Params)-1)) // variadic, or options by name
	return out
}
