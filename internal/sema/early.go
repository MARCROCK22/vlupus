package sema

import (
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// early follows a function that runs while the code is compiled, as far as what it is given says where it goes.
type early struct {
	*env
	with  map[string]any // what its parameters and its variables are: an int64, a float64, a letter, a bool or a string, or nil if nobody knows
	depth int
	left  *int        // how many statements it follows yet
	does  string      // what it does for sure and cannot then, as in "calls `println`"
	fails string      // what it returns for sure instead of a value: "none" or "an error"
	gives any         // what it returns, nil if nobody knows
	lost  bool        // whether something in the statement may leave the function
	nest  int         // how many calls it is in
	whole bool        // it is the value of a constant, which nothing leaves
	at    syntax.Node // what does it
	// calls has what the calls of the statement give, so that none is followed twice.
	calls map[*syntax.Call]answer
}

// An answer is what a call gives: fails is what it returns instead of a value.
type answer struct {
	gives any
	fails string
}

// deepest is how many calls V goes into while it compiles, one inside of another.
const deepest = 63

// stepsAtMost is how many steps V follows while it compiles. Each turn of a loop takes three, and at least one more for each statement.
const stepsAtMost = 1000000

// A letter is one of the bytes of a text. Nobody works with it here, because V does in a byte.
type letter int64

// elements are those of a list of which only its length is known.
type elements int64

// A variant is one of the values of an enum, by its name.
type variant string

// early is what follows a function that is called here.
func (c *checker) early() *early {
	left := 3000
	return &early{env: c.env, depth: deepest + 1, left: &left}
}

// A step tells what comes after a statement.
type step int

const (
	stepOn   step = iota
	stepNext      // `continue`
	stepOut       // `break`
	stepBack      // and what is after a loop does not run either
	stepLost      // nobody knows what runs
)

func (e *early) call(o *Object, args []*syntax.Arg) any { return e.callOn(nil, o, args) }

// callOn is call for a method of the text on, if that is not nil. It returns what the function gives, if that is known.
func (e *early) callOn(on any, o *Object, args []*syntax.Arg) any {
	if o == nil || (o.Kind == MethodObj) != (on != nil) || o.Kind != FnObj && o.Kind != MethodObj || o.Unit == nil || e.depth == 0 {
		return nil
	}
	if key := o.Pkg.Key; o.Pkg != e.pkg && o.Pkg != e.w.Builtin && !slices.ContainsFunc([]string{"math", "strings", "time", "rand"}, func(m string) bool { return key == e.w.Resolve(e.unit, m) }) {
		return nil
	}
	d, ok := o.Node.(*syntax.FnDecl)
	if !ok || d.Body == nil {
		return nil
	}
	if o.Pkg == e.w.Builtin && on == nil {
		switch o.Name {
		case "isnil", "error", "error_with_code", "int_str", "i64_str", "u64_str", "str": // V answers these by itself
			return nil
		}
		if whenRun(o.Name) {
			e.does = "calls `" + o.Name + "`"
			return nil
		}
	}
	if o.Pkg == e.w.Builtin && o.Name == "str" && on != nil { // and this
		if isA[string](on) {
			return on
		}
		return nil
	}
	if e.nest >= deepest {
		e.does = "has more than " + strconv.Itoa(deepest) + " calls one inside of another"
		return nil
	}
	o.Unit.File.FillIn(d.Body.Span)
	in := early{env: e.w.envOf(o), left: e.left, nest: e.nest + 1, with: map[string]any{}}
	sure := true // whether all that it is given is known
	if d.Receiver != nil && d.Receiver.Name != nil && on != nil {
		in.with[d.Receiver.Name.Name] = on
	}
	for i, p := range d.Params {
		if p.Name != nil {
			in.with[p.Name.Name] = nil
		}
		if isVariadic(p) && p.Name != nil && !slices.ContainsFunc(args, func(a *syntax.Arg) bool { return a.Spread || a.Name != nil }) {
			in.with[p.Name.Name] = elements(max(len(args)-i, 0))
			continue
		}
		if p.Name == nil || p.Mut || i >= len(args) || args[i].Spread || args[i].Name != nil {
			sure = false
			continue
		}
		in.with[p.Name.Name] = asType(e.value(args[i].X), p.Type)
		sure = sure && in.with[p.Name.Name] != nil
	}
	if in.depth = e.depth - 1; !sure { // it may never stop
		in.depth = max(e.depth-deepest/7, 0)
	}
	if in.run(d.Body.Stmts) != stepBack {
		in.fails, in.gives = "", nil // those of another that it calls
	}
	e.does, e.fails = in.does, in.fails
	if in.does != "" {
		return nil
	}
	return asType(in.gives, d.Ret)
}

// asType is the value v once it is given to what has the type t, nil if nobody knows.
func asType(v any, t syntax.Expr) any {
	id, ok := t.(*syntax.Ident)
	if !ok {
		return v
	}
	if basics[id.Name] == nil && id.Name != "string" && !isA[variant](v) { // one of the program, which may have its own methods
		return nil
	}
	switch id.Name {
	case "f64":
		if n, ok := v.(int64); ok {
			return float64(n)
		}
	case "f32":
		return nil
	case "int", "i32":
		if n, ok := v.(int64); ok && int64(int32(n)) != n {
			return nil
		}
	case "u8", "byte":
		if n, ok := v.(int64); ok {
			if n < 0 || n > 255 {
				return nil
			}
			return letter(n)
		}
	}
	return v
}

// run follows these statements.
func (e *early) run(stmts []syntax.Stmt) step {
	for i, s := range stmts {
		if *e.left--; *e.left < 0 {
			return stepLost
		}
		next := stepOn
		e.calls = nil
		switch s := s.(type) {
		case *syntax.Defer:
			way := e.way()
			way.run(s.Body.Stmts)
			e.does = way.does
		case *syntax.ExprStmt:
			switch x := s.X.(type) {
			case *syntax.If:
				if x.Comptime {
					next = e.compiled(x, stmts[i+1:])
				} else {
					next = e.branch(x, stmts[i+1:])
				}
			case *syntax.Match:
				if x.Comptime {
					return stepLost
				}
				next = e.matched(x, stmts[i+1:])
			case *syntax.Unsafe:
				next = e.run(x.Body.Stmts)
			case *syntax.Postfix:
				syntax.Walk(x.X, e.look)
				if x.Op == syntax.Inc || x.Op == syntax.Dec {
					op := syntax.Plus
					if x.Op == syntax.Dec {
						op = syntax.Minus
					}
					e.change(x.X, work(op, e.value(x.X), int64(1)))
				}
			default:
				syntax.Walk(s, e.look)
				e.ran(s.X)
			}
		case *syntax.AssignStmt:
			syntax.Walk(s, e.look)
			for _, x := range s.Rhs {
				e.ran(x)
			}
			if len(s.Lhs) == 1 && len(s.Rhs) == 1 {
				v := e.value(s.Rhs[0])
				if op, ok := compound[s.Op]; ok {
					v = work(op, e.value(s.Lhs[0]), v)
				} else if s.Op != syntax.Assign {
					v = nil
				}
				e.change(s.Lhs[0], v)
				break
			}
			for _, x := range s.Lhs {
				e.change(x, nil)
			}
		case *syntax.DefineStmt:
			for _, x := range s.Rhs {
				syntax.Walk(x, e.look)
			}
			for i, v := range s.Vars {
				if e.with[v.Name.Name] = nil; len(s.Rhs) == len(s.Vars) {
					e.ran(s.Rhs[i])
					e.with[v.Name.Name] = e.value(s.Rhs[i])
				}
			}
		case *syntax.Return:
			syntax.Walk(s, e.look)
			e.fails, e.gives = "", nil
			if next = stepBack; len(s.Results) == 1 {
				e.fails = failure(s.Results[0])
				e.gives = e.value(s.Results[0])
			}
		case *syntax.Assert:
			if syntax.Walk(s.X, e.look); e.does == "" && e.value(s.X) == false {
				e.does = "has an `assert` that fails"
			}
		case *syntax.Branch:
			switch {
			case s.Kind == syntax.KwGoto:
				e.does = "has a `goto`"
			case s.Label != nil:
				next = stepLost
			case s.Kind == syntax.KwBreak:
				next = stepOut
			case s.Kind == syntax.KwContinue:
				next = stepNext
			default:
				next = stepLost
			}
		case *syntax.Asm:
			e.does = "has code of the machine"
		case *syntax.ForIn:
			next = e.each(s)
		case *syntax.For:
			next = e.loop(s)
		default:
			return stepLost
		}
		if e.does != "" {
			return stepBack
		}
		if e.lost {
			return stepLost
		}
		if next != stepOn {
			return next
		}
	}
	return stepOn
}

// compound are the operators of the assignments that work with what the variable has.
var compound = map[syntax.Kind]syntax.Kind{
	syntax.PlusAssign: syntax.Plus, syntax.MinusAssign: syntax.Minus, syntax.StarAssign: syntax.Star,
	syntax.SlashAssign: syntax.Slash, syntax.PercentAssign: syntax.Percent,
}

// way is e for one of the ways that it may go on.
func (e *early) way() *early {
	in := *e
	in.calls = maps.Clone(e.calls)
	in.with = maps.Clone(e.with)
	if in.with == nil {
		in.with = map[string]any{}
	}
	return &in
}

// ways is run for when nobody knows which one of these bodies runs before rest: it does what all of them end up doing.
func (e *early) ways(bodies [][]syntax.Stmt, rest []syntax.Stmt) step {
	does := ""
	for _, body := range bodies {
		in := e.way()
		if in.run(body) == stepOn && in.does == "" {
			in.run(rest)
		}
		if in.does == "" {
			return stepLost
		}
		if does == "" {
			does = in.does
		}
	}
	e.does = does
	return stepBack
}

// change gives the value v to the variable x, if it is one. What it had is forgotten if v is nil.
func (e *early) change(x syntax.Expr, v any) {
	for {
		switch y := x.(type) {
		case *syntax.Ident:
			e.with[y.Name] = v
			return
		case *syntax.Index:
			if isA[elements](e.value(y.X)) { // it is as long as before
				return
			}
			x, v = y.X, nil
		case *syntax.Selector:
			x, v = y.X, nil
		case *syntax.Paren:
			x = y.X
		default:
			return
		}
	}
}

// forget drops what was known of the variables that something in n changes.
func (e *early) forget(n syntax.Node) {
	syntax.Walk(n, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.AssignStmt:
			for _, x := range n.Lhs {
				e.change(x, nil)
			}
		case *syntax.DefineStmt:
			for _, v := range n.Vars {
				e.with[v.Name.Name] = nil
			}
		case *syntax.Postfix:
			if n.Op == syntax.Inc || n.Op == syntax.Dec {
				e.change(n.X, nil)
			}
		case *syntax.Arg:
			if n.Mut {
				e.change(n.X, nil)
			}
		case *syntax.Binary:
			if n.Op == syntax.Shl {
				e.change(n.X, nil)
			}
		case *syntax.Call:
			if on, ok := n.Fn.(*syntax.Selector); ok && isA[elements](e.value(on.X)) && !slices.Contains(onlyRead, on.Sel.Name) {
				e.change(on.X, nil)
			}
		case *syntax.MutExpr:
			e.change(n.X, nil)
		}
		return true
	})
}

// ran is forget for x, which has been computed once: it knows how long a list is after `list << 1` or `list.pop()`.
func (e *early) ran(x syntax.Expr) {
	of, n := syntax.Expr(nil), any(nil)
	switch x := x.(type) {
	case *syntax.Binary:
		if v := e.value(x.Y); x.Op == syntax.Shl && v != nil && !isA[elements](v) { // a list is one element, or all that it has
			of, n = x.X, int64(1)
		}
	case *syntax.Call:
		sel, ok := x.Fn.(*syntax.Selector)
		if !ok {
			break
		}
		var first, last any
		for i, a := range x.Args {
			if last = e.value(a.X); i == 0 {
				first = last
			}
		}
		switch of = sel.X; sel.Sel.Name {
		case "pop", "pop_left", "delete", "delete_last":
			n = int64(-1)
		case "delete_many":
			if more, ok := last.(int64); ok {
				n = -more
			}
		case "insert", "prepend":
			if last != nil && !isA[elements](last) {
				n = int64(1)
			}
		case "clear", "trim":
			if now, ok := e.value(of).(elements); ok && sel.Sel.Name == "clear" {
				n = -int64(now)
			} else if to, known := first.(int64); ok && known {
				n = min(to-int64(now), 0)
			}
		case "sort", "reverse_in_place":
			n = int64(0)
		}
	}
	id, ok := of.(*syntax.Ident)
	if !ok {
		e.forget(x)
		return
	}
	now, ok := e.value(id).(elements)
	more, known := n.(int64)
	if e.forget(x); ok && known && int64(now)+more >= 0 {
		e.change(id, now+elements(more))
	}
}

// onlyRead are the methods that leave the list as it is.
var onlyRead = strings.Fields("map filter any all count contains index first last clone join str sorted reverse repeat")

// each follows a loop over numbers or over the bytes of a text.
func (e *early) each(s *syntax.ForIn) step {
	syntax.Walk(s.X, e.look)
	if e.does != "" {
		return stepBack
	}
	if s.Comptime {
		e.does = "has a `$for`, which V does not follow then"
		return stepBack
	}
	if text, ok := e.value(s.X).(string); ok && len(s.Vars) <= 2 {
		return e.turns(s.Body, func(i int64) bool {
			if i >= int64(len(text)) {
				return false
			}
			if len(s.Vars) == 2 {
				e.with[s.Vars[0].Name.Name] = i
			}
			e.with[s.Vars[len(s.Vars)-1].Name.Name] = letter(text[i])
			return true
		}, nil)
	}
	if n, ok := e.value(s.X).(elements); ok && len(s.Vars) <= 2 {
		return e.turns(s.Body, func(i int64) bool {
			if len(s.Vars) == 2 {
				e.with[s.Vars[0].Name.Name] = i
			}
			e.with[s.Vars[len(s.Vars)-1].Name.Name] = nil
			return i < int64(n)
		}, nil)
	}
	r, ok := s.X.(*syntax.Range)
	if !ok || len(s.Vars) != 1 {
		return e.past(s, s.Body)
	}
	low, a := e.value(r.Lo).(int64)
	high, b := e.value(r.Hi).(int64)
	if !a || !b {
		return e.past(s, s.Body)
	}
	if (high-low)*int64(3+len(s.Body.Stmts)) > stepsAtMost && !leaves(s.Body, true) && !breaks(s.Body.Stmts) {
		e.does = "takes more than the 1000000 steps that V gives to it"
		return stepBack
	}
	return e.turns(s.Body, func(i int64) bool {
		e.with[s.Vars[0].Name.Name] = low + i
		return low+i < high
	}, nil)
}

// loop follows a loop with a condition, or without one.
func (e *early) loop(s *syntax.For) step {
	if s.Init != nil {
		if e.run([]syntax.Stmt{s.Init}); e.does != "" {
			return stepBack
		}
	}
	if (s.Cond == nil || isTrue(s.Cond)) && !leaves(s.Body, true) && !breaks(s.Body.Stmts) {
		e.does = "never ends"
		return stepBack
	}
	unknown := false
	next := e.turns(s.Body, func(int64) bool {
		if s.Cond == nil {
			return true
		}
		syntax.Walk(s.Cond, e.look)
		switch e.value(s.Cond) {
		case true:
			return e.does == ""
		case false:
			return false
		}
		unknown = e.does == ""
		return false
	}, s.Post)
	if e.does != "" {
		return stepBack
	}
	if unknown {
		return e.past(s, s.Body)
	}
	return next
}

func isTrue(x syntax.Expr) bool {
	l, ok := bare(x).(*syntax.Lit)
	return ok && l.Kind == syntax.KwTrue
}

// past goes on after the loop s, when nobody knows how many times its body runs.
func (e *early) past(s syntax.Stmt, body *syntax.Block) step {
	if leaves(body, true) {
		return stepLost
	}
	e.forget(s)
	return stepOn
}

// turns is run for the body of a loop while more says so. It does not follow a long one to its end.
func (e *early) turns(body *syntax.Block, more func(i int64) bool, post syntax.Stmt) step {
	for i := int64(0); more(i); i++ {
		if i > 100 {
			if leaves(body, true) {
				return stepLost
			}
			e.forget(body)
			if post != nil {
				e.forget(post)
			}
			return stepOn
		}
		switch next := e.run(body.Stmts); next {
		case stepOut:
			return stepOn
		case stepBack, stepLost:
			return next
		}
		if post != nil {
			e.run([]syntax.Stmt{post})
		}
		if e.does != "" {
			return stepBack
		}
	}
	return stepOn
}

// branch is run for the branch of x that is taken, before rest.
func (e *early) branch(x *syntax.If, rest []syntax.Stmt) step {
	for i, b := range x.Branches {
		if b.Cond == nil {
			return e.run(b.Body.Stmts)
		}
		if syntax.Walk(b.Cond, e.look); e.does != "" {
			return stepBack
		}
		e.forget(b.Cond)
		switch e.value(b.Cond) {
		case true:
			return e.run(b.Body.Stmts)
		case false:
			continue
		}
		var ways [][]syntax.Stmt
		for _, b := range x.Branches[i:] {
			ways = append(ways, b.Body.Stmts)
		}
		if x.Branches[len(x.Branches)-1].Cond != nil {
			ways = append(ways, nil)
		}
		return e.ways(ways, rest)
	}
	return stepOn
}

// compiled is branch for an `$if`.
func (e *early) compiled(x *syntax.If, rest []syntax.Stmt) step {
	var ways [][]syntax.Stmt
	other := x.Branches[len(x.Branches)-1].Cond != nil // whether V may take none
	for i, b := range x.Branches {
		switch BranchTruth(x, i, e.w.Target) {
		case project.Yes:
			return e.run(b.Body.Stmts)
		case project.Maybe:
			if asksFlag(b.Cond) { // nobody gives it unless they say so
				continue
			}
			ways = append(ways, b.Body.Stmts)
		}
	}
	if len(ways) == 0 {
		return stepOn
	}
	if other {
		ways = append(ways, nil)
	}
	return e.ways(ways, rest)
}

// asksFlag reports whether cond, of a `$if`, is a flag that only whoever compiles gives.
func asksFlag(cond syntax.Expr) bool {
	switch x := bare(cond).(type) {
	case *syntax.Ident:
		return x.Name == "fast_math"
	case *syntax.Postfix:
		return x.Op == syntax.Question
	}
	return false
}

// failure tells what x is, if it is what an option or a result has instead of a value.
func failure(x syntax.Expr) string {
	switch x := bare(x).(type) {
	case *syntax.Lit:
		if x.Kind == syntax.KwNone {
			return "`none`"
		}
	case *syntax.Call:
		if f, ok := x.Fn.(*syntax.Ident); ok && f.Name == "error" {
			return "an error"
		}
	}
	return ""
}

// matched is branch for a `match`.
func (e *early) matched(x *syntax.Match, rest []syntax.Stmt) step {
	if syntax.Walk(x.Subject, e.look); e.does != "" {
		return stepBack
	}
	is := e.value(x.Subject)
	known := is != nil
	var ways [][]syntax.Stmt
	for _, b := range x.Branches {
		ways = append(ways, b.Body.Stmts)
		if b.Else && known {
			return e.run(b.Body.Stmts)
		}
		for _, cond := range b.Conds {
			switch equal(is, e.value(cond)) {
			case true:
				if known {
					return e.run(b.Body.Stmts)
				}
			case nil:
				known = false
			}
		}
	}
	return e.ways(ways, rest)
}

// look finds the calls in n that are made whatever its values are.
func (e *early) look(n syntax.Node) bool {
	if e.does != "" || e.lost {
		return false
	}
	switch n := n.(type) {
	case *syntax.If:
		next := stepLost
		if n.Comptime {
			next = e.compiled(n, nil)
		} else {
			next = e.branch(n, nil)
		}
		e.lost = e.does == "" && next != stepOn && leaves(n, false)
		return false
	case *syntax.Match:
		if !n.Comptime {
			next := e.matched(n, nil)
			e.lost = e.does == "" && next != stepOn && leaves(n, false)
		}
		return false
	case *syntax.OrExpr:
		syntax.Walk(n.X, e.look)
		e.lost = e.does == "" && leaves(n.Body, false)
		return false
	case *syntax.FnLit:
		return false
	case *syntax.Lambda:
		e.does = "is a lambda, which V only takes when the program runs"
	case *syntax.Builtin:
		switch n.Kind {
		case syntax.KwDump, syntax.KwIsRefType, syntax.KwOffsetOf:
			e.does = "calls `" + n.Kind.String() + "`"
		}
		e.found(n)
		return false
	case *syntax.Spawn:
		e.does = "starts a thread"
	case *syntax.Lock:
		e.does = "locks a variable"
	case *syntax.Select:
		e.does = "waits for a channel"
	case *syntax.Ident:
		if _, local := e.with[n.Name]; !local && e.global(n.Name) {
			e.does = "reads the global variable `" + n.Name + "`"
		}
	case *syntax.Index:
		e.does = e.misses(n)
	case *syntax.For, *syntax.ForIn, *syntax.Defer: // in a block that gives a value
		e.lost = true
		return false
	case *syntax.Postfix:
		if (n.Op == syntax.Question || n.Op == syntax.Not) && !isA[*syntax.ArrayLit](n.X) {
			syntax.Walk(n.X, e.look)
			if call, ok := bare(n.X).(*syntax.Call); ok && e.whole && e.does == "" && e.calls[call].fails != "" {
				e.does = "gives " + e.calls[call].fails
				e.found(n.X)
			}
			e.lost = e.does == "" && !e.whole
			return false
		}
	case *syntax.Unary:
		switch n.Op {
		case syntax.Amp:
			e.does = "takes an address"
		case syntax.Star:
			e.does = "reads what is at an address"
		case syntax.Arrow:
			e.does = "reads from a channel"
		case syntax.Ellipsis:
			e.does = "gives the elements of a list with `...`"
		}
	case *syntax.Selector:
		if _, text := e.value(n.X).(string); text && n.Sel.Name == "str" {
			e.does = "asks where a text is in memory"
		} else if id, ok := n.X.(*syntax.Ident); ok && id.Name == "C" {
			if e.whole { // V computes that constant when the program starts
				return false
			}
			e.does = "asks C for a value"
		} else if e.readsAnother(n) {
			e.does = "reads the bits of a value as another type"
		}
		e.found(n)
		if e.does == "" {
			syntax.Walk(n.X, e.look)
		}
		return false
	case *syntax.EnumVal:
		return false
	case *syntax.Arg:
		syntax.Walk(n.X, e.look)
		return false
	case *syntax.Binary:
		if (n.Op == syntax.Slash || n.Op == syntax.Percent) && e.value(n.Y) == int64(0) && isA[int64](e.value(n.X)) {
			e.does = "divides by 0"
		}
		if n.Op == syntax.AndAnd || n.Op == syntax.OrOr {
			syntax.Walk(n.X, e.look)
			if e.does == "" && !e.lost && e.value(n.X) == (n.Op == syntax.AndAnd) {
				syntax.Walk(n.Y, e.look)
			}
			return false
		}
	case *syntax.Call:
		switch fn := n.Fn.(type) {
		case *syntax.Ident:
		case *syntax.Selector:
			syntax.Walk(fn.X, e.look)
		default:
			syntax.Walk(fn, e.look)
		}
		sel, _ := n.Fn.(*syntax.Selector)
		sorts := sel != nil && (sel.Sel.Name == "sort" || sel.Sel.Name == "sorted")
		for _, a := range n.Args {
			if sorts && isA[*syntax.Lambda](a.X) { // it takes these
				continue
			}
			if syntax.Walk(a.X, e.look); a.Spread && e.does == "" {
				e.does = "gives the elements of a list with `...`"
				e.found(a.X)
			}
		}
		if e.does == "" && !e.lost {
			e.fails = ""
			if v := e.follow(n); e.does == "" {
				if e.calls == nil {
					e.calls = map[*syntax.Call]answer{}
				}
				e.calls[n] = answer{v, e.fails}
			}
		}
		e.found(n)
		return false
	}
	e.found(n)
	return e.does == ""
}

// found keeps n if it is the first one that does what V cannot do then.
func (e *early) found(n syntax.Node) {
	if e.does != "" && e.at == nil {
		e.at = n
	}
}

// lacks tells what the method called name of the list x cannot do then.
func (e *early) lacks(x syntax.Expr, name string) string {
	n, ok := e.value(x).(elements)
	switch {
	case !ok:
	case n == 0 && (name == "first" || name == "last"):
		return "asks for an element of a list that has none"
	case name == "repeat" || name == "drop":
		return "calls `" + name + "` of a list"
	case n > 0 && name == "join":
		return "calls `join`, which asks for memory"
	}
	return ""
}

// isEnum reports whether name is an enum of the package.
func (e *early) isEnum(name string) bool {
	o := e.pkg.Lookup(Plain(name))
	return o != nil && isA[*syntax.EnumDecl](o.Node)
}

// misses tells what x asks for, if that is not in the list or the text.
func (e *early) misses(x *syntax.Index) string {
	if len(x.Args) != 1 {
		return ""
	}
	var n int64
	of := "a list of "
	switch v := e.value(x.X).(type) {
	case elements:
		n = int64(v)
	case string:
		n, of = int64(len(v)), "a text of "
	default:
		return ""
	}
	of += strconv.FormatInt(n, 10)
	r, ok := x.Args[0].(*syntax.Range)
	if !ok {
		if i, ok := e.value(x.Args[0]).(int64); ok && (i < 0 || i >= n) {
			return "asks for the element " + strconv.FormatInt(i, 10) + " of " + of
		}
		return ""
	}
	low, high := any(int64(0)), any(n)
	if r.Lo != nil {
		low = e.value(r.Lo)
	}
	if r.Hi != nil {
		high = e.value(r.Hi)
	}
	a, first := low.(int64)
	b, second := high.(int64)
	if first && second && (a < 0 || b > n || a > b) {
		return "asks for what is from " + strconv.FormatInt(a, 10) + " to " + strconv.FormatInt(b, 10) + " in " + of
	}
	return ""
}

// readsAnother reports whether x is a field of a union that is written there with a value for another one.
func (e *early) readsAnother(x *syntax.Selector) bool {
	lit, ok := x.X.(*syntax.StructLit)
	if !ok || len(lit.Fields) != 1 || lit.Fields[0].Name == nil || lit.Fields[0].Name.Name == x.Sel.Name {
		return false
	}
	id, ok := lit.Type.(*syntax.Ident)
	if !ok {
		return false
	}
	o := e.pkg.Lookup(id.Name)
	if o == nil {
		return false
	}
	d, ok := o.Node.(*syntax.StructDecl)
	return ok && d.Union
}

// global reports whether name is a variable of the package that is not in a function.
func (e *early) global(name string) bool {
	o := e.pkg.Lookup(name)
	if o == nil {
		o = e.w.Builtin.Lookup(name)
	}
	return o != nil && o.Kind == GlobalObj
}

// leaves reports whether something in n may leave the function or the loop around it. loop says that n is the body of that loop.
func leaves(n syntax.Node, loop bool) (found bool) {
	syntax.Walk(n, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Return:
			found = true
		case *syntax.Branch:
			found = found || !loop || n.Label != nil || n.Kind != syntax.KwBreak && n.Kind != syntax.KwContinue
		case *syntax.Postfix:
			found = found || n.Op == syntax.Question || n.Op == syntax.Not
		case *syntax.FnLit, *syntax.Lambda:
			return false
		}
		return !found
	})
	return found
}

// follow goes into the function that x calls, and returns what it gives, if that is known.
func (e *early) follow(x *syntax.Call) any {
	switch fn := x.Fn.(type) {
	case *syntax.Ident:
		if len(x.Args) == 1 && basics[fn.Name] != nil {
			return inType(fn, e.value(x.Args[0].X))
		}
		if f := e.pkg.Lookup(Plain(fn.Name)); f != nil {
			return e.call(f, x.Args)
		}
		if f := e.w.Builtin.Lookup(Plain(fn.Name)); f != nil {
			return e.call(f, x.Args)
		}
		if whenRun(fn.Name) {
			e.does = "calls `" + fn.Name + "`"
		}
	case *syntax.Selector:
		switch on := e.value(fn.X).(type) {
		case string:
			return e.callOn(on, e.w.Builtin.method("string", fn.Sel.Name), x.Args)
		case letter:
			return e.callOn(on, e.w.Builtin.method("u8", fn.Sel.Name), x.Args)
		case int64:
			if name := fn.Sel.Name; on != 0 && (name == "hex" || name == "hex2") || name == "hex_full" { // all the integers have them
				e.does = "calls `" + name + "`, which asks for memory"
			}
			return nil
		}
		if e.does = e.lacks(fn.X, fn.Sel.Name); e.does != "" {
			return nil
		}
		of, ok := fn.X.(*syntax.Ident)
		if !ok {
			return nil
		}
		if _, local := e.with[of.Name]; local {
			return nil
		}
		if name := Plain(of.Name) + "." + fn.Sel.Name; (fn.Sel.Name == "from" || fn.Sel.Name == "zero") && e.isEnum(of.Name) && e.pkg.statics[methodKey{Plain(of.Name), fn.Sel.Name}] == nil {
			e.does = "calls `" + name + "`"
			return nil
		}
		if m, _ := e.module(Plain(of.Name)); m != nil && (m.Lang == "C" || asksMachine(e.env, m, fn.Sel.Name)) {
			e.does = "calls `" + of.Name + "." + fn.Sel.Name + "`"
		} else if m != nil && m.Key != "" {
			if p := e.w.from(e.pkg, m.Key); p != nil {
				return e.call(p.Lookup(Plain(fn.Sel.Name)), x.Args)
			}
		}
	}
	return nil
}

// inType is the value v as one of the type t, nil if nobody knows.
func inType(t *syntax.Ident, v any) any {
	if b, ok := v.(letter); ok && t.Name != "u8" && t.Name != "byte" {
		v = int64(b)
	}
	switch t.Name {
	case "int", "i32", "i64", "rune", "f64", "u8", "byte":
		return asType(v, t)
	case "u32", "u64", "usize":
		if n, ok := v.(int64); ok && n >= 0 {
			return n
		}
	}
	return nil
}

// simply gives what the letters that are written with a \ are.
var simply = strings.NewReplacer(`\n`, "\n", `\t`, "\t", `\v`, "\v", `\f`, "\f", `\r`, "\r", `\'`, "'", `\"`, `"`)

// whenRun reports whether name is a function of builtin that V does not call while it compiles: those that write, and those that ask
// for memory or copy it.
func whenRun(name string) bool {
	for _, begin := range []string{"malloc", "vcalloc", "realloc", "memdup", "vmemcpy", "vmemmove", "vmemset", "vmemcmp"} {
		if strings.HasPrefix(name, begin) {
			return true
		}
	}
	return slices.Contains(onlyWhenRun, name)
}

var onlyWhenRun = strings.Fields(`print println eprint eprintln exit panic free tos tos2 tos3 tos4 tos5 tos_clone cstring_to_vstring`)

// value is what x is, when all that it has is written or given: an int64, a float64, a letter, a bool or a string. It is nil if nobody knows.
func (e *early) value(x syntax.Expr) any {
	switch x := bare(x).(type) {
	case *syntax.Lit:
		switch x.Kind {
		case syntax.KwTrue, syntax.KwFalse:
			return x.Kind == syntax.KwTrue
		case syntax.Rune:
			if r, ok := runeOf(x.Text); ok {
				return int64(r)
			}
		case syntax.Number:
			if n, huge, ok := integerOf(x.Text); ok {
				if !huge && int64(n) >= 0 {
					return int64(n)
				}
				return nil
			}
			if f, err := strconv.ParseFloat(strings.ReplaceAll(x.Text, "_", ""), 64); err == nil {
				return f
			}
		}
	case *syntax.StringLit:
		if text := e.unit.File.Src[x.Pos():x.End()]; x.Prefix == 0 && len(x.Parts) == 0 && len(text) > 1 {
			if text = simply.Replace(text[1 : len(text)-1]); !strings.Contains(text, `\`) {
				return text
			}
		}
	case *syntax.EnumVal:
		return variant(x.Name.Name)
	case *syntax.ArrayLit:
		if !slices.ContainsFunc(x.Elems, func(e syntax.Expr) bool { u, ok := e.(*syntax.Unary); return ok && u.Op == syntax.Ellipsis }) {
			return elements(len(x.Elems))
		}
	case *syntax.StructLit:
		l, ok := x.Type.(*syntax.ArrayType)
		if !ok || l.Len != nil || l.Packed {
			break
		}
		for _, f := range x.Fields {
			if f.Name != nil && f.Name.Name == "len" {
				if n, ok := e.value(f.X).(int64); ok && n >= 0 {
					return elements(n)
				}
				return nil
			}
		}
		return elements(0)
	case *syntax.Ident:
		if v, local := e.with[x.Name]; local || e.depth == 0 {
			return v
		}
		if o := e.pkg.Lookup(x.Name); o != nil && o.Kind == ConstObj && o.Unit != nil {
			if spec, ok := o.Node.(*syntax.ConstSpec); ok && spec.Value != nil {
				in := early{env: e.w.envOf(o), depth: e.depth - 1, left: e.left}
				return in.value(spec.Value)
			}
		}
	case *syntax.Selector:
		if o := e.constantOfType(x); o != nil && e.depth > 0 {
			if spec, ok := o.Node.(*syntax.ConstSpec); ok && spec.Value != nil {
				in := early{env: e.w.envOf(o), depth: e.depth - 1, left: e.left}
				return in.value(spec.Value)
			}
		}
		if of, ok := x.X.(*syntax.Ident); ok && e.isEnum(of.Name) {
			return variant(x.Sel.Name)
		}
		if x.Sel.Name != "len" {
			break
		}
		switch v := e.value(x.X).(type) {
		case string:
			return int64(len(v))
		case elements:
			return int64(v)
		}
	case *syntax.Index:
		if len(x.Args) != 1 {
			break
		}
		of := e.value(x.X)
		n, isList := of.(elements)
		if r, ok := x.Args[0].(*syntax.Range); ok && isList {
			low, high := any(int64(0)), any(int64(n))
			if r.Lo != nil {
				low = e.value(r.Lo)
			}
			if r.Hi != nil {
				high = e.value(r.Hi)
			}
			a, first := low.(int64)
			b, second := high.(int64)
			if first && second && 0 <= a && a <= b && b <= int64(n) {
				return elements(b - a)
			}
			break
		}
		text, ok := of.(string)
		if !ok {
			break
		}
		if r, ok := x.Args[0].(*syntax.Range); ok {
			low, high := any(int64(0)), any(int64(len(text)))
			if r.Lo != nil {
				low = e.value(r.Lo)
			}
			if r.Hi != nil {
				high = e.value(r.Hi)
			}
			a, first := low.(int64)
			b, second := high.(int64)
			if first && second && 0 <= a && a <= b && b <= int64(len(text)) {
				return text[a:b]
			}
			break
		}
		if i, ok := e.value(x.Args[0]).(int64); ok && 0 <= i && i < int64(len(text)) {
			return letter(text[i])
		}
	case *syntax.Call:
		if *e.left <= 0 {
			break
		}
		if sel, ok := x.Fn.(*syntax.Selector); ok && slices.Contains([]string{"map", "clone", "reverse", "sorted"}, sel.Sel.Name) {
			if n, ok := e.value(sel.X).(elements); ok {
				return n
			}
		}
		if r, done := e.calls[x]; done {
			if r.fails != "" {
				return nil
			}
			return r.gives
		}
		in := e.way()
		in.fails = ""
		if v := in.follow(x); in.does == "" && in.fails == "" {
			return v
		}
	case *syntax.Unsafe:
		if last := lastOf(x.Body); last != nil && len(x.Body.Stmts) == 1 {
			return e.value(last)
		}
	case *syntax.If:
		if x.Comptime {
			break
		}
		for _, b := range x.Branches {
			if b.Cond != nil {
				if is := e.value(b.Cond); is == false {
					continue
				} else if is != true {
					break
				}
			}
			if last := lastOf(b.Body); last != nil && len(b.Body.Stmts) == 1 {
				return e.value(last)
			}
			break
		}
	case *syntax.Unary:
		switch v := e.value(x.X).(type) {
		case bool:
			if x.Op == syntax.Not {
				return !v
			}
		case int64:
			if x.Op == syntax.Minus {
				return -v
			}
		case float64:
			if x.Op == syntax.Minus {
				return -v
			}
		}
	case *syntax.Binary:
		a := e.value(x.X)
		if x.Op == syntax.KwIn || x.Op == syntax.NotIn {
			return e.among(a, x.Y, x.Op == syntax.KwIn)
		}
		if x.Op == syntax.AndAnd && a == false || x.Op == syntax.OrOr && a == true {
			return a
		}
		b := e.value(x.Y)
		if a == nil || b == nil {
			return nil
		}
		if x.Op == syntax.AndAnd || x.Op == syntax.OrOr {
			return b
		}
		return work(x.Op, a, b)
	}
	return nil
}

// among tells whether a is one of those of the list, or that it is not if in is false. It is nil if nobody knows.
func (e *early) among(a any, list syntax.Expr, in bool) any {
	l, ok := bare(list).(*syntax.ArrayLit)
	if !ok {
		return nil
	}
	known := true
	for _, x := range l.Elems {
		switch equal(a, e.value(x)) {
		case true:
			return in
		case nil:
			known = false
		}
	}
	if !known {
		return nil
	}
	return !in
}

// equal tells whether two values are the same, nil if nobody knows.
func equal(a, b any) any {
	if a == nil || b == nil {
		return nil
	}
	return work(syntax.Eq, a, b)
}

// work is what the operator gives for two values, nil if nobody knows.
func work(op syntax.Kind, a, b any) any {
	byLetter := isA[letter](a) || isA[letter](b)
	a, b = plainly(a, b)
	switch l := a.(type) {
	case bool:
		if r, ok := b.(bool); ok {
			switch op {
			case syntax.Eq:
				return l == r
			case syntax.Ne:
				return l != r
			}
		}
	case string:
		if r, ok := b.(string); ok {
			switch op {
			case syntax.Eq:
				return l == r
			case syntax.Ne:
				return l != r
			case syntax.Plus:
				return l + r
			}
		}
	case variant:
		if r, ok := b.(variant); ok {
			switch op {
			case syntax.Eq:
				return l == r
			case syntax.Ne:
				return l != r
			}
		}
	case float64:
		if r, ok := b.(float64); ok {
			switch op {
			case syntax.Plus:
				return l + r
			case syntax.Minus:
				return l - r
			case syntax.Star:
				return l * r
			case syntax.Slash:
				if r != 0 {
					return l / r
				}
			}
			return ordered(op, l, r)
		}
	case int64:
		if r, ok := b.(int64); ok {
			if is := ordered(op, l, r); is != nil || byLetter {
				return is
			}
			return worked(op, l, r)
		}
	}
	return nil
}

// plainly returns two values as numbers of one kind, if they are numbers.
func plainly(a, b any) (any, any) {
	for _, v := range []*any{&a, &b} {
		if n, ok := (*v).(letter); ok {
			*v = int64(n)
		}
	}
	if n, ok := a.(int64); ok && isA[float64](b) {
		a = float64(n)
	}
	if n, ok := b.(int64); ok && isA[float64](a) {
		b = float64(n)
	}
	return a, b
}

// ordered is what the operator op, that compares, gives for two numbers, nil if it is another one.
func ordered[T int64 | float64](op syntax.Kind, a, b T) any {
	switch op {
	case syntax.Eq:
		return a == b
	case syntax.Ne:
		return a != b
	case syntax.Lt:
		return a < b
	case syntax.Le:
		return a <= b
	case syntax.Gt:
		return a > b
	case syntax.Ge:
		return a >= b
	}
	return nil
}

// worked is what the operator gives for two integers, nil if it is too much or another operator.
func worked(op syntax.Kind, a, b int64) any {
	n := int64(1 << 31)
	if max(a, b) > n || min(a, b) < -n {
		return nil
	}
	switch op {
	case syntax.Plus:
		n = a + b
	case syntax.Minus:
		n = a - b
	case syntax.Star:
		n = a * b
	case syntax.Slash:
		if b != 0 {
			n = a / b
		}
	case syntax.Percent:
		if b != 0 {
			n = a % b
		}
	}
	if n >= 1<<31 || n <= -1<<31 {
		return nil
	}
	return n
}
