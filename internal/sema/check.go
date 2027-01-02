package sema

import (
	"iter"
	"maps"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Severity ranks a Diag.
type Severity uint8

const (
	Error Severity = iota + 1
	Warning
	Notice // what V only mentions
)

// Diag is a problem found in a file.
type Diag struct {
	Span     syntax.Span
	Severity Severity
	Code     string
	Msg      string
	soft     bool // it only counts when the file has no syntax errors
}

// Use is an occurrence of a name that was resolved.
type Use struct {
	Span syntax.Span
	Obj  *Object // nil where Role tells, but for an embedded struct
	Type Type    // the type here, after smart casts and generic arguments
	Def  bool    // the declaration itself
	Part bool    // a field that only one of the variants of a sum type has
	Role Role
}

// Role is what a name is where that is not what declares it.
type Role uint8

const (
	Declared  Role = iota
	Field          // an embedded struct, or a field that several types have
	Method         // one that several types have
	OwnField       // of the compiler
	OwnMethod      // of the compiler
	Flag           // such as linux in `$if linux`
	Integer        // such as u24, a type that has its name from how many bits it has
)

// shared is an occurrence of the name of a member that a value of several types has in each.
type shared struct {
	span syntax.Span
	objs []*Object
}

// Scope is a region of a function and the names declared in it.
type Scope struct {
	Parent *Scope
	Span   syntax.Span
	Vars   []*Object
	types  []*Object // declared in it
	casts  []cast
	muted  []*Object // what `if mut x is T` lets change here although it was not declared `mut`
	fn     bool      // a function literal, which only sees what it captures
	loop   bool      // holds the variables of a `for ... in`
	branch int32     // of an `if` or a `match`: the same for those that V lets see what it knows of the others
	thin   bool      // V has none here: what it holds is of the block in it
	blank  int32     // where it has the first `_ :=`
}

type cast struct {
	path string
	t    Type
	any  []Type // the types it can be, when they are several
	also []Type // those that a value of the interface t can have here, each of which has what t lacks
	// late tells that the cast comes from a statement before, as in
	// `if v !is T { return }`, not from the branch that the code is in.
	late   bool
	copied bool  // a copy has the type of the cast too, although it is late
	opened bool  // an option that is not none
	anew   bool  // it was assigned: what was known of its fields does not count, nor of it if t is nil
	empty  bool  // an option that is none, until something is assigned to it
	each   bool  // it is one of those that it can be: see asEach
	plain  bool  // an `if` tells that it is not none, and V takes it for a plain value
	split  bool  // it is asked in a branch for several types, where V does not use the answer: see splits
	again  bool  // the same of an element of a list of interfaces, which V uses, but not for a copy of it
	from   int32 // where it begins to hold
}

type typed struct {
	x syntax.Expr
	t Type
}

// Gap is what a match does not cover, as its branches would name it.
type Gap struct {
	Match   *syntax.Match
	Missing []string
	Valued  bool // the branches must have a value
}

// CallInfo is a resolved call.
type CallInfo struct {
	Call *syntax.Call
	Obj  *Object
	Name string
	Fn   *Fn
}

// AsType returns the type that t names when it stands for a type, not a value.
func AsType(t Type) (Type, bool) {
	v, ok := t.(*typeValue)
	if !ok {
		return nil, false
	}
	return v.T, true
}

// AsModule returns the key of the package t stands for.
func AsModule(t Type) (string, bool) {
	m, ok := t.(*moduleRef)
	if !ok || m.Lang != "" {
		return "", false
	}
	return m.Key, true
}

// Visible calls f for the variables and the types that are declared around off and can be
// used there, innermost first. The next one with the same name is only hidden if f takes it.
func (s *Scope) Visible(off int, f func(*Object, Type) bool) {
	seen := map[string]bool{}
	casts := map[string]Type{}
	crossed := false
	for ; s != nil; s = s.Parent {
		for _, k := range slices.Backward(s.casts) {
			if _, ok := casts[k.path]; !ok && int(k.from) <= off {
				casts[k.path] = k.t
			}
		}
		for _, o := range s.Vars {
			if o.Span.P < int32(off) && !seen[o.Name] && o.Name != "_" && !crossed {
				t := o.Type
				if c := casts[o.Name]; c != nil { // or it is one of several things
					t = c
				}
				seen[o.Name] = f(o, t)
			}
		}
		for _, o := range s.types {
			if o.Span.P < int32(off) && !seen[o.Name] {
				seen[o.Name] = f(o, nil)
			}
		}
		crossed = crossed || s.fn
	}
}

// Narrowed reports whether the code at off knows more of what is written as path, such as a.b, than
// what its declaration says.
func (s *Scope) Narrowed(path string, off int) bool {
	for ; s != nil; s = s.Parent {
		if slices.ContainsFunc(s.casts, func(k cast) bool { return k.path == path && int(k.from) <= off }) {
			return true
		}
	}
	return false
}

type fnInfo struct {
	name   string
	ret    Type
	main   bool // main and tests may propagate errors, and so may the functions in them
	lambda bool
	gives  bool // it is a lambda that gives something, whatever it is
	recv   Type // the receiver of a generic method
	body   []syntax.Stmt
	own    []*syntax.Ident // its type parameters, without those of the receiver
	// unsafe is of a function that is `@[unsafe]`, where anything can be changed too.
	unsafe, noreturn bool
	// optional is of one that V leaves out without a flag, whose code it does not read then: @[if flag].
	optional bool
	// wraps is of one whose numbers go around when they do not fit: @[ignore_overflow] and @[overflow: wrap].
	wraps  bool
	within int  // how many `unsafe` blocks there are around a closure
	never  bool // it is a closure in a function that is `@[noreturn]`
	// lost tells that what follows depends on a mistake before, such as a name that does not
	// exist in `x != none`. Only names that do not exist are reported there.
	lost   bool
	self   *syntax.Param // the receiver of a method `str`, see again
	selves []*Object     // the variables that hold the same
}

type checker struct {
	*env
	info      *part // nil when only the type of an expression is wanted
	scope     *Scope
	fn        *fnInfo
	mute      int  // above zero, problems are not reported
	single    bool // a branch for several types is being read again with one of them: see asEach
	onlyNames int  // above zero, only the names that are not there are reported
	each      *each
	// loose is where V goes on although something is missing or left over, and doubt tells
	// that one of them touches what is being checked, so that nothing about it is certain.
	loose []syntax.Span
	doubt bool
	// eachOf is the function that a method of a list is given in generic code, where V finds out its types.
	eachOf syntax.Expr
	// forC is a function that goes where one of C can be, as it takes the same.
	forC syntax.Expr
	// precomputes says that the declaration has something that V computes while it compiles.
	precomputes bool
	// unrun has what is for when the code is compiled and V does not come to, in the value of a constant. See allEarly.
	unrun   map[syntax.Node]bool
	casts   int    // how many smart casts are in force
	ignored string // the path whose smart cast does not count while its type is read
	// kept has what ends a branch where an interface is known to hold it, and whether that is a branch of an `if`. See keepsEnd.
	kept map[syntax.Expr]bool
	// last is what the last name stood for and lastEnd where it ends, without info.
	last    *Object
	lastEnd int32
	// typeArgs is the index whose left side is being typed: x.name[T] may be a
	// generic method.
	typeArgs  *syntax.Index
	recvArgs  []Type               // those of the type that declares the method in typeArgs
	explicit  map[string]Type      // the type arguments of name[T], once it has been typed
	callee    syntax.Expr          // what the call being typed calls
	converted *syntax.Lit          // the number that is given to a conversion
	typed     syntax.Expr          // what is a type, although it is written like a value
	which     syntax.Expr          // what `is` asks for, the only place for the name of a variant
	promising bool                 // in the conditions of a function, or of a `spec fn`
	defers    deferral             // whether it is in a `defer`, and which
	branch    syntax.Expr          // what the branch of a match that is being read asks for
	asked     syntax.Expr          // what an `or`, a `!` or a `?` is for
	typing    syntax.Expr          // what `typeof` is for
	left      syntax.Expr          // what `_` gets
	sorts     syntax.Expr          // the lambda of a `sort`, which V writes where the call is
	mayMut    syntax.Expr          // a `mut x` in a place where V takes one
	beside    *syntax.Binary       // the last operator
	spawning  syntax.Expr          // the call that runs in another thread
	sent      syntax.Expr          // what is sent to a channel: a `?` after it is for the channel
	sure      syntax.Expr          // an element of a map that is assigned to, or only used if it is there
	pointing  map[*Object]bool     // whether a struct has references in it
	enclosed  syntax.Expr          // what the last parentheses that were read have
	within    syntax.Expr          // the last value that is only a part of another one, or in a block that gives it
	tied      syntax.Expr          // the last method used as a value that changes a variable
	ties      []*Object            // the variables with one of those
	made      syntax.Expr          // the type of a literal, or its name
	nameOnly  bool                 // V finds the types of the modules that are imported without their module
	imports   []*syntax.ImportDecl // the ones that have been used
	// ends is the last call to a function that never returns.
	ends       *syntax.Call
	self       *syntax.Param             // the receiver of the method being read
	decl       *syntax.FnDecl            // the function being read
	recv       Type                      // what the last selector was applied to
	locked     []string                  // the paths that `lock` statements around have made mutable
	making     bool                      // what is read is between the parentheses of a type `$comptime(...)`
	bases      []string                  // what these are reached through, which cannot change
	reading    []bool                    // which of them can only be read
	locks      int                       // how many of those statements there are
	sharing    bool                      // a variable that is `shared` was seen
	farther    bool                      // a variable of a loop that is `far` was seen
	loops      int                       // nesting of loops inside the function
	labels     []*Object                 // those of the loops around, the innermost last
	unsafe     int                       // nesting of unsafe blocks, where anything can be changed
	exact      bool                      // no letter stands for a part of the type that is being read
	around     int                       // those of them that are around the `defer` that is being checked
	assigned   *syntax.Ident             // the name that `=` is about to change
	writes     syntax.Expr               // the same of anything else
	defining   []*syntax.Binding         // the names that `a, b :=` is about to declare
	ranging    *syntax.Range             // the one that is about to be read where V takes one
	handed     syntax.Expr               // what a `return` gives as it is
	filled     syntax.Expr               // what a field of a struct is given
	pushed     syntax.Expr               // what `<<` puts in a list
	putIn      syntax.Expr               // what a field or something else is given, without the `unsafe` around
	arrow      syntax.Expr               // what a lambda gives, which may be for what it does
	rescues    *syntax.Match             // the one that an `or`, a `?` or a `!` comes after: it is for what is matched
	rescued    Type                      // what that is without its error
	behindRef  *syntax.OrExpr            // the one that `&` is before
	namesC     []string                  // the names of C that nobody declares, where something tells their type
	unrolled   int                       // how many `$for` it is in
	ofEach     string                    // the variable of the last one of those
	apartEach  bool                      // it is in what is given to a variable and depends on that, where V lets the names be declared again
	refusal    syntax.Expr               // the call of nothing with which a generic function refuses the other types
	field      oneField                  // the field for which the body of a `$for` is being read
	anyC       bool                      // a name of C may be one that nobody declares
	nameless   *syntax.Selector          // the last of them where nothing did
	givenTo    syntax.Expr               // what a function is given
	orGives    syntax.Expr               // what the block of an `or` ends with
	valueOfMap syntax.Expr               // a value of a map
	castFrom   syntax.Expr               // what a type is called with, or what each element of a list begins with
	castTo     Type                      // that type
	inPlace    syntax.Expr               // what a field is given without its name
	equated    syntax.Expr               // what `=` gives to one variable, field or the like
	orOfMap    bool                      // whether that is for a key that a map does not have
	fellow     syntax.Expr               // one of several values: of those that are returned together, or of the later ones for a `...T`
	element    syntax.Expr               // one of a list that nothing tells the type of
	entered    syntax.Expr               // a value of a map that nothing tells the type of
	judged     syntax.Expr               // what tells the type of a variable, or of what has a field or is dumped
	twice      map[*Object]*syntax.Unary // the variables with the address of what an interface is known to hold
	drawn      map[*Object]drawn         // the variables made from a field that is known to be something
	oneOf      syntax.Expr               // one of the arguments for a `...T`
	passing    syntax.Expr               // the last operation that was given to a function
	strange    []string                  // the letters that the head of the function has for types and nobody declares
	heading    headed                    // what is being declared, while its types are read
	bare       []bareFn                  // the functions with type parameters that are named as values
	holding    int                       // nesting of what is compared by held
	lending    bool                      // checking a `mut` argument, which can have all its methods
	receiving  bool                      // checking what a branch of a select waits for
	matched    *matched
	instance   map[string]Type // what the type parameters are in a branch of $if T is string
	comparing  []comparison    // what has been asked to answer one question
	names      *namesRead      // of the function where a variable was last found unused
	// typeParams are those of tparams that are written here.
	typeParams []*Object
	limits     map[string]*limit // what those with a constraint can be
	place      place
	several    syntax.Expr // the value of several variables
	constant   bool        // in the value of a constant, or of one of an enum
	lines      bool        // the block that comes is of one: V takes the values that it ends with, one in each line
	loosely    syntax.Expr // the type whose arguments can be anything
	foreign    bool        // in a struct of C, whose names are not those of V
	raw        *reading    // of a generic function by what its type parameters can be
	lax        bool        // nobody looks at what the code does with type parameters
	unlimited  bool        // it is an instance of a function without constraints
	asks       bool        // where nothing is reported, a type parameter is given to something with constraints
	conditions []condition
	unbuilt    map[syntax.Span]*Object // what this file declares for any platform
	shared     map[*Object]string      // the immutable variable whose data a `mut` one has
	// only, if it is not zero, is the place that matters. What cannot change the
	// meaning of what is written there is left out.
	only int32
}

// condition is a variable that holds what x tells.
type condition struct {
	of *Object
	x  syntax.Expr
}

// apart reports whether n does not hold the place that matters.
func (c *checker) apart(n syntax.Node) bool {
	return c.only > 0 && (n.End() < int(c.only) || int(c.only) < n.Pos())
}

// inFull calls f, which checks n, so that it finds all that is wrong there although only a place
// after it matters: the type of n depends on it.
func (c *checker) inFull(n syntax.Node, f func()) {
	if c.apart(n) {
		defer func(only int32) { c.only = only }(c.only)
		c.only = 0
	}
	f()
}

// quiet returns a checker that types expressions without recording anything.
func (e *env) quiet() *checker {
	silent := *e
	silent.c = nil
	return &checker{env: &silent, mute: 1, scope: &Scope{}, fn: &fnInfo{main: true}}
}

// silent reports whether problems are not reported: they have been silenced, or only
// what can be written at a place is wanted.
func (c *checker) silent() bool { return c.mute > 0 || c.only > 0 || c.info == nil }

// certain are the kinds of report that hold in a statement where V goes on although something is
// missing or left over: whatever it takes the statement for, this is in it.
var certain = map[string]bool{"cast": true, "count": true, "index": true, "no-member": true, "no-value": true, "propagate": true, "undefined": true, "unhandled": true, "unknown-type": true}

func (c *checker) report(n syntax.Node, sev Severity, code, msg string) {
	if c.mute > 0 || c.doubt && !certain[code] || c.info == nil || c.onlyNames > 0 && code != "undefined" { // when only a place matters, what follows depends on it too
		return
	}
	if c.fn != nil && c.fn.lost && sev == Error && code != "undefined" && code != "unknown-type" { // V stops there
		return
	}
	c.info.diags = append(c.info.diags, Diag{Span: syntax.Span{P: int32(n.Pos()), E: int32(n.End())}, Severity: sev, Code: code, Msg: oneLine(msg)})
}

// oneLine returns msg with `...` for what goes on in other lines, as it may have code of the file.
func oneLine(msg string) string {
	first, rest, several := strings.Cut(msg, "\n")
	if !several {
		return msg
	}
	last := rest[strings.LastIndexByte(rest, '\n')+1:]
	return strings.TrimRight(first, " \t\r") + " ... " + strings.TrimLeft(last, " \t\r")
}

// namesOnly silences all but the names that are not there, until the function it returns is called.
func (c *checker) namesOnly() (done func()) {
	if len(c.tparams) > 0 {
		c.mute++
		return func() { c.mute-- }
	}
	c.onlyNames++
	return func() { c.onlyNames-- }
}

// severally silences what depends on the type that the code is compiled for, as it is for several,
// until the function it returns is called. The names that are not there are wrong for all of them.
func (c *checker) severally() (done func()) {
	quiet := &c.onlyNames
	if c.mute > 0 || c.given != nil || c.raw != nil { // somebody else tells
		quiet = &c.mute
	}
	*quiet++
	return func() { *quiet-- }
}

// told returns how many things have been reported.
func (c *checker) told() int {
	if c.info == nil {
		return 0
	}
	return len(c.info.diags)
}

// usesHere are the names that have been read so far. There are none while only the type of something is wanted.
func (c *checker) usesHere() []Use {
	if c.info == nil {
		return nil
	}
	return c.info.uses
}

// failed tells whether there is an error among what has been reported after the first told.
func (c *checker) failed(told int) bool {
	return c.told() > told && slices.ContainsFunc(c.info.diags[told:], func(d Diag) bool { return d.Severity == Error })
}

// reported tells whether the last report is about the end of x, and later than the first told.
func (c *checker) reported(told int, code string, x syntax.Expr) bool {
	n := c.told()
	return n > told && c.info.diags[n-1].Code == code && c.info.diags[n-1].Span.End() == x.End()
}

// soft marks what f reports as something that may just follow from a syntax error
// anywhere in the file.
func (c *checker) soft(f func()) {
	if c.silent() {
		return
	}
	c.mark(f, func(d *Diag) { d.soft = true })
}

// mark changes what f reports.
func (c *checker) mark(f func(), by func(*Diag)) {
	if c.silent() {
		f()
		return
	}
	from := len(c.info.diags)
	f()
	for i := range c.info.diags[from:] {
		by(&c.info.diags[from+i])
	}
}

func (c *checker) errorf(n syntax.Node, code, msg string) { c.report(n, Error, code, msg) }

func (c *checker) use(id *syntax.Ident, o *Object) { c.useAs(id, o, nil) }

func (c *checker) useAs(id *syntax.Ident, o *Object, t Type) {
	o.markUsed()
	if id.Name != "" && id.Name[0] == '@' || int(o.Span.E-o.Span.P) > len(o.Name) {
		c.escaped(id, o)
	}
	if c.info != nil {
		c.info.uses = append(c.info.uses, Use{Span: id.Span, Obj: o, Type: t})
	} else {
		c.last, c.lastEnd = o, id.Span.E
	}
}

// escaped reports id, which names o, if only one of the two begins with an @, or if it does and is no
// word of V. V has `@type` and `type` for two names, except for the methods and the values of enums.
func (c *checker) escaped(id *syntax.Ident, o *Object) {
	name := Plain(id.Name)
	if name != o.Name || o.Lang != "" || o.Owner != nil && o.Owner.Lang != "" || name[0] == '@' {
		return
	}
	at, reserved := id.Name != name, syntax.Reserved(name)
	switch o.Kind {
	case EnumValueObj:
	case VarObj, ParamObj, ConstObj, GlobalObj, FnObj, FieldObj:
		if o.Spelled() != id.Name {
			c.rule(id, Error, "undefined", "there is no `"+id.Name+"`: it is declared as `"+o.Spelled()+"`")
			return
		}
		if o.Kind == FnObj || o.Kind == FieldObj {
			return
		}
	default:
		return
	}
	if at && !reserved {
		c.rule(id, Error, "undefined", "an `@` only goes before the words of V: give it another name, without one")
	}
}

// useMember records the use of a member, which has no declaration if the compiler provides it.
func (c *checker) useMember(id *syntax.Ident, m *Member) {
	switch {
	case m.Obj != nil:
		c.tieVariants(m)
		c.useAs(id, m.Obj, m.Type)
		if c.info != nil && m.Obj.Kind.IsType() {
			c.info.uses[len(c.info.uses)-1].Role = Field
		}
	case m.Method:
		c.role(id, OwnMethod, m.Type)
	default:
		c.role(id, OwnField, m.Type)
	}
}

// role records the use of a name that has no declaration, or several.
func (c *checker) role(id *syntax.Ident, r Role, t Type) {
	if c.info != nil {
		c.info.uses = append(c.info.uses, Use{Span: id.Span, Type: t, Role: r})
	}
}

// retype gives another type to the use of the last name of x, which is recorded already.
func (c *checker) retype(x syntax.Expr, t Type) {
	x = bare(x)
	id, _ := x.(*syntax.Ident)
	if s, ok := x.(*syntax.Selector); ok {
		id = s.Sel
	}
	if c.info == nil || id == nil {
		return
	}
	for i := len(c.info.uses) - 1; i >= 0; i-- {
		if u := &c.info.uses[i]; u.Span == id.Span {
			u.Type = t
			return
		}
	}
}

// markUsed only touches locals, which belong to a single checker.
func (o *Object) markUsed() {
	if o.Kind == VarObj || o.captured {
		o.used = true
	}
}

func (c *checker) def(id *syntax.Ident, o *Object, t Type) {
	if c.info != nil && id != nil && id.Name != "" {
		c.info.uses = append(c.info.uses, Use{Span: o.Span, Obj: o, Type: t, Def: true})
	}
}

// builtHere evaluates the `// vtest build: linux && !arm64` of a test. As in V it can be
// anywhere, as long as it begins a line, and the last one counts.
func builtHere(f *syntax.File, t project.Target) bool {
	const words = "// vtest build:"
	if !strings.Contains(f.Src, words) { // which saves to look into the functions
		return true
	}
	f.Fill()
	for _, cm := range slices.Backward(f.Comments()) {
		cond, ok := strings.CutPrefix(f.Src[cm.Pos:cm.End], words)
		if !ok || cm.Pos > 0 && f.Src[cm.Pos-1] != '\n' {
			continue
		}
		cond, _, _ = strings.Cut(cond, "//")
		g := syntax.Parse("$if " + strings.TrimSpace(cond) + " {\n}\n")
		if len(g.Decls) == 1 {
			if d, ok := g.Decls[0].(*syntax.ComptimeIfDecl); ok && len(g.Errors()) == 0 {
				return BranchTruth(d.If, 0, t) != project.No
			}
		}
		break
	}
	return true
}

func (c *checker) importDecl(d *syntax.ImportDecl) {
	i := slices.IndexFunc(c.unit.Imports, func(im Import) bool { return im.Decl == d })
	if i < 0 {
		return
	}
	im := &c.unit.Imports[i]
	c.importRules(d, im)
	key := c.w.Resolve(c.unit, im.Path)
	last := d.Path[len(d.Path)-1]
	if d.Alias != nil {
		last = d.Alias
	}
	o := &Object{Kind: ModuleObj, Name: im.Name, Import: key, Unit: c.unit, Node: d, Span: last.Span}
	c.def(last, o, nil)
	if key == "" {
		c.soft(func() {
			if c.w.Builtin.Key != "" && !c.w.Exists(c.unit, im.Path) {
				c.report(im.span(), Error, "import", "cannot find module `"+im.Path+"`")
			}
		})
		return
	}
	p := c.at(key)
	if p == nil {
		return
	}
	c.oldModule(im, p)
	for _, s := range d.Syms {
		if o := p.Lookup(Plain(s.Name)); o != nil {
			c.use(s, o)
			c.checkPub(s, o)
			if o.Kind == ConstObj {
				c.rule(s, Error, "import", "a constant cannot be imported by its name: it is `"+im.Name+"."+o.Name+"`")
			}
		} else if s.Name != "" && !c.elsewhere(p, Plain(s.Name)) {
			c.errorf(s, "undefined", "module `"+im.Path+"` has no `"+s.Name+"`")
		}
	}
}

func (c *checker) topLevel(stmts []syntax.Stmt) {
	for _, s := range stmts {
		switch d := s.(type) {
		case *syntax.ModuleDecl:
			c.lower(d.Name, "module")
		case *syntax.HashStmt, *syntax.EmptyStmt, *syntax.BadStmt:
		case *syntax.ImportDecl:
			c.importDecl(d)
		case *syntax.ComptimeIfDecl:
			for i, b := range d.If.Branches {
				if BranchTruth(d.If, i, c.w.Target) == project.Yes {
					c.topLevel(b.Body.Stmts)
				} else {
					c.asleep(func() { c.topLevel(b.Body.Stmts) })
				}
			}
		case *syntax.FnDecl:
			c.guarded(d, func() {
				c.asks = false
				c.fnDecl(d)
				c.constrained(d)
			})
		case *syntax.StructDecl:
			c.guarded(d, func() { c.structDecl(d) })
		case *syntax.InterfaceDecl:
			c.guarded(d, func() { c.interfaceDecl(d) })
		case *syntax.EnumDecl:
			c.anyC = true // it takes any name of C for a number
			c.constant = true
			c.guarded(d, func() { c.enumDecl(d) })
			c.anyC, c.constant = false, false
		case *syntax.TypeDecl:
			c.guarded(d, func() {
				c.attributes(d.Attrs)
				c.attrRules(d.Attrs, "type", d.Name)
				c.defTop(d.Name)
				if d.Lang == "" {
					c.capital(d.Name, "a type")
				}
				c.takenType(d.Name, d.Lang, d.TypeParams)
				c.typeDecl(d, c.declared(d.Name))
			})
		case *syntax.ConstDecl:
			c.attributes(d.Attrs)
			c.attrRules(d.Attrs, "const", nil)
			for _, spec := range d.Specs {
				c.guarded(spec, func() {
					c.attributes(spec.Attrs)
					if spec.Static != nil {
						c.ofType(spec)
					} else {
						c.defTop(spec.Name)
					}
					c.constRules(spec)
					if spec.Type != nil {
						c.typ(spec.Type)
					}
					if spec.Value != nil {
						used := len(c.info.uses)
						c.typeless(spec.Value)
						c.constant = true
						told := c.told()
						runs := c.startsEarly(spec.Value)
						t := c.value(spec.Value, nil)
						if c.constant, c.unrun = false, nil; runs && !c.failed(told) {
							c.allEarly(spec.Value, t)
						}
						if s, ok := t.(*Tuple); ok {
							c.severalValues(spec.Value, s)
						} else if t == Void && c.ruled() {
							c.noValue(spec.Value)
						} else if t == IntLit {
							c.tooHigh(spec.Value)
						}
						if !c.failed(told) {
							c.noConstant(spec.Value)
						}
						c.circular(spec, c.info.uses[used:])
					}
				})
			}
		case *syntax.GlobalDecl:
			c.attrRules(d.Attrs, "global", nil)
			for _, spec := range d.Specs {
				c.guarded(spec, func() {
					c.defTop(spec.Name)
					if spec.Lang == "" {
						c.lower(spec.Name, "global variable")
						if c.pkg.Name == "main" {
							c.notOfC(spec.Name, "global variable", namesInC.globals)
						}
					}
					var t Type
					if spec.Type != nil {
						t = c.typ(spec.Type)
					}
					if spec.Value != nil {
						if spec.Type == nil {
							c.typeless(spec.Value)
						}
						told := c.told()
						c.value(spec.Value, t)
						if !c.failed(told) {
							c.noGlobal(spec.Value)
						}
					}
				})
			}
		case *syntax.ExprStmt:
			if m, ok := d.X.(*syntax.Match); ok && m.Comptime {
				c.asleep(func() {
					for _, b := range m.Branches {
						c.topLevel(b.Body.Stmts)
					}
				})
				continue
			}
			c.guarded(s, func() { c.stmt(s) })
		default:
			c.guarded(s, func() { c.stmt(s) })
		}
	}
}

func (c *checker) typeDecl(d *syntax.TypeDecl, o *Object) {
	c.withParams(d.Span, identNames(d.TypeParams), d.TypeParams, func() {
		c.constraints(d.TypeParams, d.Constraints)
		if !d.Named() {
			c.rangeRules(d)
			c.typeRules(d, o)
			for _, v := range d.Variants {
				c.typ(v)
			}
			c.heading = headed{}
			return
		}
		c.namedRules(o)
		for _, v := range d.Variants {
			if call, ok := v.(*syntax.Call); ok {
				for _, a := range call.Args {
					c.typ(a.X)
				}
			}
		}
		if o != nil {
			for _, v := range c.w.info(o).names {
				c.def(&syntax.Ident{Name: v.Name}, v, v.Type)
			}
		}
	})
}

// localType declares a type inside a function.
func (c *checker) localType(k Kind, id *syntax.Ident, n syntax.Stmt) *Object {
	o := &Object{Kind: k, Name: Plain(id.Name), Pkg: c.pkg, Unit: c.unit, Span: id.Span, Node: n}
	c.near = append(slices.Clip(c.near), o)
	o.near = c.near
	if c.scope != nil {
		c.scope.types = append(c.scope.types, o)
	}
	c.def(id, o, nil)
	return o
}

// asleep runs f for code that is for another platform or flag.
func (c *checker) asleep(f func()) {
	old := c.dormant
	c.dormant = true
	c.mute++
	f()
	c.mute--
	c.dormant = old
}

// guarded runs f without reporting when n contains a syntax error.
func (c *checker) guarded(n syntax.Node, f func()) {
	bad, loose := c.unit.File.Damaged(n)
	if bad {
		c.mute++
		defer func() { c.mute-- }()
	}
	if len(loose) > 0 {
		c.loose = loose
		c.doubt = true
		if d, ok := n.(*syntax.FnDecl); ok && d.Body != nil {
			c.doubt = c.doubtful(n.Pos(), d.Body.Pos())
		} else if d, ok := n.(*syntax.StructDecl); ok {
			c.doubt = c.unclear(d)
		}
		defer func() { c.loose, c.doubt = nil, false }()
	}
	c.precomputes = false
	f()
	if c.precomputes && !bad {
		c.leavesCompile(n)
	}
	if len(c.bare) > 0 {
		c.bareFns()
	}
}

// doubtful reports whether V goes on between two places although something is missing or left
// over there.
func (c *checker) doubtful(from, to int) bool {
	return slices.ContainsFunc(c.loose, func(s syntax.Span) bool { return s.Pos() <= to && from <= s.End() })
}

// withParams calls f with some type parameters in scope. ids are those that the list of
// the declaration has.
func (c *checker) withParams(span syntax.Span, names []string, ids []*syntax.Ident, f func()) {
	if len(names) == 0 {
		f()
		return
	}
	old, objs, limits := c.tparams, c.typeParams, c.limits
	c.tparams = slices.Concat(old, names)
	if c.info != nil {
		c.info.tpars = append(c.info.tpars, tparamRange{span, names})
	}
	for _, id := range ids {
		c.def(id, c.typeParam(id), nil)
	}
	f()
	c.tparams, c.typeParams, c.limits = old, objs, limits
}

// typeParam declares the type parameter that id names.
func (c *checker) typeParam(id *syntax.Ident) *Object {
	o := &Object{Kind: TypeParamObj, Name: id.Name, Unit: c.unit, Span: id.Span, Node: id}
	c.typeParams = append(slices.Clip(c.typeParams), o)
	return o
}

// useParam records that id names a type parameter.
func (c *checker) useParam(id *syntax.Ident) {
	for _, o := range slices.Backward(c.typeParams) {
		if o.Name == id.Name {
			c.info.uses = append(c.info.uses, Use{Span: id.Span, Obj: o, Def: id.Span == o.Span})
			return
		}
	}
}

// constraints reads what some type parameters, those that were declared last, have to be.
func (c *checker) constraints(params []*syntax.Ident, list []syntax.Expr) {
	if len(list) == 0 {
		return
	}
	by := *c.env
	by.c = nil
	limits := maps.Clone(c.limits)
	if limits == nil {
		limits = map[string]*limit{}
	}
	for _, x := range list {
		i, t := constrained(params, x), by.typ(x)
		c.typeParams[len(c.typeParams)-len(params)+i].Type = t
		if l := by.limit(t); l != nil {
			limits[params[i].Name] = l
		}
	}
	c.limits = limits
	for _, x := range list { // one can ask for something of the others
		c.typ(x)
		if g, ok := x.(*syntax.Index); ok && c.info != nil {
			for i := range c.info.diags { // V refuses nothing for what its arguments are
				if d := &c.info.diags[i]; d.Code == "unknown-type" && d.Span.Pos() > g.X.End() && d.Span.End() <= g.End() {
					d.Severity = Warning
				}
			}
		}
		if l := limits[params[constrained(params, x)].Name]; l != nil && l.endless {
			c.limitf(x, "`"+c.fmt(l.by)+"` cannot be a constraint: it holds itself with bigger arguments, without end")
		}
	}
}

// defTop records the declaration of a top-level name.
func (c *checker) defTop(id *syntax.Ident) {
	if o := c.declared(id); o != nil {
		c.def(id, o, nil)
	}
}

// attributes reads the attributes that structs declare. V has rules of its own for
// them, so nothing is reported.
func (c *checker) attributes(list []*syntax.Attr) {
	c.mute++
	for _, a := range list {
		for _, use := range a.Uses {
			c.record(use, c.structLit(use, nil))
		}
	}
	c.mute--
}

func (c *checker) structDecl(d *syntax.StructDecl) {
	c.attributes(d.Attrs)
	c.attrRules(d.Attrs, "struct", d.Name)
	c.defTop(d.Name)
	c.takenType(d.Name, d.Lang, d.TypeParams)
	if d.Lang == "" {
		c.capital(d.Name, "a struct")
	}
	c.layout(d)
	o := c.declared(d.Name)
	if o != nil && len(d.Attrs) > 0 {
		c.schemaDecl(d, c.w.info(o).fields)
	}
	c.structBody(d, o)
}

func (c *checker) structBody(d *syntax.StructDecl, o *Object) {
	var fields []*Object
	if o != nil {
		fields = c.w.info(o).fields
	}
	defer func(old bool) { c.foreign = old }(c.foreign)
	c.foreign = c.foreign || d.Lang != "" // so are the structs in its fields
	c.fieldRules(d.Fields)
	c.structRules(d, o)
	c.fieldNotes(d, fields)
	c.implementsRules(d, o)
	c.withParams(d.Span, identNames(d.TypeParams), d.TypeParams, func() {
		c.constraints(d.TypeParams, d.Constraints)
		for _, x := range d.Implements {
			c.typ(x)
		}
		defer func(old headed) { c.heading = old }(c.heading)
		if d.Name != nil && d.Lang == "" {
			c.heading = headed{what: "struct", name: d.Name, own: len(d.TypeParams) > 0, noAny: true}
		}
		c.fields(d.Fields, fields, false)
		c.invariant(d, o)
	})
}

func (c *checker) declared(id *syntax.Ident) *Object {
	name := Plain(id.Name)
	for _, o := range []*Object{c.pkg.Lookup(name), c.pkg.Function(name), c.pkg.lookupC(name), c.pkg.typeC(name)} {
		if o != nil && o.Span == id.Span && o.Unit == c.unit {
			return o
		}
	}
	return c.twin(c.unit, id.Span)
}

// twin returns the declaration at a place of u that is not the one its package has for
// that name: a further one, or one in a branch for another platform.
func (c *checker) twin(u *Unit, at syntax.Span) *Object {
	for _, list := range [][]*Object{c.pkg.again, c.pkg.others} {
		for _, o := range list {
			if o.Span == at && o.Unit == u {
				return o
			}
		}
	}
	if c.unbuilt == nil {
		c.unbuilt = map[syntax.Span]*Object{}
		p := NewPackage(c.pkg.Key, c.pkg.Dir, c.pkg.Name, []*Unit{u}, c.pkg, project.Target{})
		for _, list := range []iter.Seq[*Object]{maps.Values(p.names), maps.Values(p.fns), maps.Values(p.c), maps.Values(p.ctypes), maps.Values(p.methods), maps.Values(p.statics)} {
			for o := range list {
				c.unbuilt[o.Span] = o
			}
		}
		for _, o := range slices.Concat(p.again, p.others) {
			c.unbuilt[o.Span] = o
		}
	}
	return c.unbuilt[at]
}

// fields reads the fields of a struct, or those that an interface asks for.
func (c *checker) fields(fields []*syntax.Field, objs []*Object, asked bool) {
	var t Type
	for i, f := range fields {
		if i == 0 || f.Type != fields[i-1].Type { // not after the first of `a, b int`
			defer c.attributes(f.Attrs)
			if !asked {
				c.attrRules(f.Attrs, "field", f.Name)
			}
			t = c.typ(f.Type)
			if !asked {
				c.fieldTypeRules(f, t)
				c.hashable(f.Type, t)
			}
		}
		if f.Name != nil {
			for _, o := range objs {
				if o.Span == f.Name.Span {
					c.def(f.Name, o, t)
				}
			}
		}
		if f.Default != nil {
			in := c.heading
			c.heading = headed{}
			if l, ok := f.Default.(*syntax.StructLit); ok {
				if id, ok := l.Type.(*syntax.Ident); ok && slices.Contains(c.tparams, id.Name) {
					c.rule(l, Error, "field-default", "a field cannot be a `"+id.Name+"{}` by default: leave it out, which gives the same, or write it where the struct is made")
				}
			}
			got := c.value(f.Default, t)
			if got != nil {
				if o := c.structOf(t); o != nil && o.HasAttr("nocopy") {
					c.rule(f.Default, Error, "copy", "`"+o.Name+"` is `@[nocopy]`, so a field cannot have one by default: use a reference, or write it where the struct is made")
				}
			}
			if got == None {
				c.noneByDefault(f.Default, t)
			} else if l, ok := bare(f.Default).(*syntax.ArrayLit); ok && isParam(t) && len(l.Elems) == 0 && c.ruled() {
				c.errorf(l, "field-default", "`[]` says nothing of what it holds, and `"+c.fmt(t)+"` may be no list: leave it out, which gives the same")
			} else if u, ok := bare(f.Default).(*syntax.Unary); ok && u.Op == syntax.Amp && isParam(t) && isA[*syntax.StructLit](bare(u.X)) && c.ruled() {
				c.errorf(f.Default, "field-default", "`"+c.fmt(t)+"` may be no reference, so V does not take one for it")
			} else if in, wrapped := unwrap(t); wrapped && isParam(in) && null(unwrapUnsafe(f.Default)) == "nil" && c.ruled() {
				c.errorf(f.Default, "field-default", "`"+c.fmt(in)+"` may be no reference, so V does not take `nil` for it: leave it out, which gives `none`")
			} else if isParam(t) && null(unwrapUnsafe(f.Default)) == "nil" && c.ruled() {
				c.errorf(f.Default, "field-default", "`"+c.fmt(t)+"` may be no reference, so V does not take `nil` for it: leave it out, or make it an option, `?"+c.fmt(t)+"`")
			} else if !c.noAddressByDefault(f.Default, t, got) && !c.noFunction(nil, f.Default, t, got, "field default") {
				c.assign(f.Default, t, got, "field default")
				c.numberForPointer(f.Default, t, got)
				if i := slices.IndexFunc(objs, func(o *Object) bool { return f.Name != nil && o.Span == f.Name.Span }); i >= 0 {
					c.defaults(f.Default, objs[i], t, got)
				}
			}
			c.heading = in
		}
	}
}

func (c *checker) interfaceDecl(d *syntax.InterfaceDecl) {
	c.attributes(d.Attrs)
	c.attrRules(d.Attrs, "interface", d.Name)
	c.defTop(d.Name)
	c.takenType(d.Name, d.Lang, nil)
	c.memberRules(d)
	if d.Lang == "" {
		c.capital(d.Name, "an interface")
		for _, f := range d.Fields { // V says nothing of those that are repeated
			if f.Name != nil {
				c.lower(f.Name, "field")
				if n := f.Name.Name; c.unit.File.Generated && (n == "_typ" || n == "_object" || n == "_object_is_boxed") {
					c.rule(f.Name, Error, "name", "every value of an interface has a `"+n+"` in C already: give the field another name")
				}
			}
		}
		for _, m := range d.Methods {
			c.lower(m.Name, "method")
		}
	}
	o := c.declared(d.Name)
	var in typeInfo
	if o != nil {
		in = *c.w.info(o)
	}
	c.withParams(d.Span, identNames(d.TypeParams), d.TypeParams, func() {
		c.constraints(d.TypeParams, d.Constraints)
		var whole []syntax.Expr // those that are a `spec interface`
		c.mark(func() {         // V does not look for them
			for _, x := range d.Embeds {
				if n, ok := c.typ(x).(*Named); ok {
					if e := c.w.decl(c.pkg, n); e != nil && e.Kind == InterfaceObj && hasContracts(e) {
						whole = append(whole, x)
					}
				}
			}
		}, func(d *Diag) {
			if d.Code != "constraint" {
				d.Severity = Warning
			}
		})
		for _, x := range whole {
			c.rule(x, Error, "interface", "a `spec interface` cannot be embedded")
		}
		c.interfaceRules(d, o)
		c.heading = headed{what: "interface", name: d.Name, own: len(d.TypeParams) > 0, noAny: true}
		defer func() { c.heading = headed{} }()
		c.fields(d.Fields, in.fields, true)
		for i, m := range d.Methods {
			c.attributes(m.Attrs)
			if i < len(in.methods) {
				c.def(m.Name, in.methods[i], nil)
			}
			c.heading.noAny = false
			if len(m.Contracts) > 0 {
				s := c.open(m)
				c.contracts(m, c.params(m.Params, m.Ret))
				c.close(s)
				continue
			}
			c.fnType(m.Params, m.Ret)
		}
	})
}

func (c *checker) enumDecl(d *syntax.EnumDecl) {
	c.attributes(d.Attrs)
	c.attrRules(d.Attrs, "enum", d.Name)
	c.defTop(d.Name)
	c.takenType(d.Name, "", nil)
	c.capital(d.Name, "an enum")
	c.enumBody(d, c.declared(d.Name))
}

func (c *checker) enumBody(d *syntax.EnumDecl, o *Object) {
	var own Type
	var objs []*Object
	if o != nil {
		own, objs = named(o, nil), c.w.info(o).fields
	}
	c.enumRules(d, objs)
	c.enumValues(d, own, objs)
}

func (c *checker) open(n syntax.Node) *Scope {
	s := &Scope{Parent: c.scope, Span: syntax.Span{P: int32(n.Pos()), E: int32(n.End())}}
	c.scope = s
	if c.info != nil {
		c.info.scopes = append(c.info.scopes, region{s.Span, s})
	}
	return s
}

func (c *checker) close(s *Scope) {
	c.unused(s)
	for _, o := range s.muted {
		o.Mut = false
	}
	c.casts -= len(s.casts)
	c.scope = s.Parent
}

func (c *checker) unused(s *Scope) {
	for _, o := range s.Vars {
		if o.Kind == VarObj && !o.used && !o.captured && !o.Magic && o.Name[0] != '_' && !c.silent() && !project.IsTest(filepath.Base(c.unit.Path)) && !c.readByName(o, s) {
			c.soft(func() { c.report(o.Span, Warning, "unused-variable", "unused variable `"+o.Name+"`") })
		}
	}
}

// readByName reports whether V takes the variable o of s for used because of another one: it
// looks for the name in all of the function, or in the loop that it belongs to. It does not
// look for variables outside of functions.
func (c *checker) readByName(o *Object, s *Scope) bool {
	var in *syntax.FnDecl // nil in a script
	for _, d := range c.info.stmts {
		if d.Pos() > o.Span.Pos() || o.Span.End() > d.End() {
			continue
		}
		switch d := d.(type) {
		case *syntax.FnDecl:
			if d.Receiver != nil && nameless(d.Receiver.Type) {
				return true // V takes it for a method of a generic type
			}
			in = d
		case *syntax.ConstDecl, *syntax.GlobalDecl, *syntax.StructDecl, *syntax.EnumDecl:
			return true
		}
	}
	if c.names == nil || c.names.in != in {
		c.names = c.namesOf(in)
	}
	return slices.ContainsFunc(c.names.read[o.Name], func(n nameRead) bool {
		return !s.loop || n.always || o.Span.End() < n.at.Pos() && n.at.End() <= s.Span.End()
	})
}

// namesRead are the names that V finds in a function, or in what a script has outside of them.
type namesRead struct {
	in   *syntax.FnDecl
	read map[string][]nameRead
}

type nameRead struct {
	at     syntax.Span
	always bool // it counts for the variables of any loop too
}

func (c *checker) namesOf(d *syntax.FnDecl) *namesRead {
	names := &namesRead{d, map[string][]nameRead{}}
	skipped := false // V looks for the name in all that a $if leaves out, for that of a loop too
	read := func(id *syntax.Ident, always bool) {
		name := Plain(id.Name)
		names.read[name] = append(names.read[name], nameRead{id.Span, always})
	}
	third := func(vars []*syntax.Binding) { // in a, b, c := f() V takes the third name for a value
		for i := 2; i < len(vars); i += 2 {
			read(vars[i].Name, true)
		}
	}
	var look func(n syntax.Node) bool
	look = func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.If:
			for i, b := range n.Branches {
				if n.Comptime && !skipped && BranchTruth(n, i, c.w.Target) != project.Yes {
					skipped = true
					syntax.Walk(b.Body, look)
					skipped = false
				}
			}
		case *syntax.Ident:
			read(n, skipped)
		case *syntax.Selector:
			syntax.Walk(n.X, look)
			return false
		case *syntax.Arg:
			syntax.Walk(n.X, look)
			return false
		case *syntax.Binding, *syntax.Param, *syntax.EnumVal:
			return false
		case *syntax.DefineStmt:
			if len(n.Rhs) == 1 {
				third(n.Vars)
			}
		case *syntax.Guard:
			third(n.Vars)
		case *syntax.AssignStmt:
			for _, l := range n.Lhs {
				if _, ok := l.(*syntax.Ident); !ok || n.Op != syntax.Assign {
					syntax.Walk(l, look)
				}
			}
			for _, r := range n.Rhs {
				syntax.Walk(r, look)
			}
			return false
		}
		return true
	}
	if d != nil {
		syntax.Walk(d.Body, look)
		return names
	}
	for _, s := range c.info.stmts {
		switch s.(type) {
		case *syntax.FnDecl, *syntax.ConstDecl, *syntax.GlobalDecl, *syntax.StructDecl, *syntax.EnumDecl:
		default:
			syntax.Walk(s, look)
		}
	}
	return names
}

// nameless tells []T and map[K]V from the types with a name.
func nameless(t syntax.Expr) bool {
	switch t := t.(type) {
	case *syntax.PrefixType:
		return nameless(t.X)
	case *syntax.ArrayType, *syntax.MapType:
		return true
	}
	return false
}

func (c *checker) declare(o *Object) *Object {
	c.scope.Vars = append(c.scope.Vars, o)
	return o
}

// bind declares the local that id names.
func (c *checker) bind(id *syntax.Ident, k Kind, t Type, mut bool) *Object {
	o := &Object{Kind: k, Name: Plain(id.Name), Unit: c.unit, Span: id.Span, Node: id, Type: t, Mut: mut, Unsure: c.doubt}
	if o.Name == "" {
		return o
	}
	c.declare(o)
	if o.Name != "_" {
		c.def(id, o, t)
		c.hides(id, o.Name)
	}
	return o
}

// magic declares a variable that nobody writes. at is what brings it, nil for nothing.
func (c *checker) magic(name string, t Type, at syntax.Node) {
	c.declare(&Object{Kind: VarObj, Name: name, Type: t, Magic: true, Mut: true, used: true, Node: at,
		Span: syntax.Span{P: c.scope.Span.P, E: c.scope.Span.P}})
}

// local finds a local variable. captured is false when a function literal lies
// between the name and its declaration.
func (c *checker) local(name string) (o *Object, captured bool) {
	captured = true
	for s := c.scope; s != nil; s = s.Parent {
		for _, o := range slices.Backward(s.Vars) {
			if o.Name == name {
				return o, captured
			}
		}
		if s.fn {
			captured = false
		}
	}
	return nil, true
}

// hidden finds the variable of the same function that a new one called name
// would hide, which V does not allow.
func (c *checker) hidden(name string) *Object {
	if old, near := c.local(name); old != nil && near && !old.Magic && !old.loose {
		return old
	}
	return nil
}

// redefines reports whether `name :=` is an error here. It is not for what a
// closure captures, nor in an unsafe block inside another one, nor in the blocks of a generic function.
func (c *checker) redefines(name string) bool {
	old := c.hidden(name)
	return old != nil && !old.captured && !c.apartEach && (c.unsafe-c.around < 2 && len(c.tparams) == 0 || slices.Contains(c.scope.Vars, old))
}

// loopRedefines is redefines for `for key, value in`, where V only looks at the
// block that the loop is in.
func (c *checker) loopRedefines(name string) bool {
	old := c.hidden(name)
	if old == nil || old.captured {
		return false
	}
	block := c.scope.Parent
	if slices.Contains(block.Vars, old) {
		return true
	}
	owner := block.Parent // the block may be the body of a function or a loop
	return owner != nil && (owner.loop || old.Kind == ParamObj) && slices.Contains(owner.Vars, old)
}

// narrow puts casts in force from a place on.
func (c *checker) narrow(casts []cast, from int) {
	for _, k := range casts {
		k.from = int32(from)
		c.scope.casts = append(c.scope.casts, k)
	}
	c.casts += len(casts)
}

func (c *checker) castOf(path string) (Type, bool) {
	k, ok := c.findCast(path)
	return k.t, ok
}

func (c *checker) findCast(path string) (cast, bool) {
	if path == c.ignored {
		return cast{}, false
	}
	root := path
	if i := strings.IndexAny(path, ".["); i >= 0 {
		root = path[:i]
	}
	for s := c.scope; s != nil; s = s.Parent {
		for _, k := range slices.Backward(s.casts) {
			if k.path == path {
				return k, !k.anew || k.t != nil
			}
			if k.anew && within(path, k.path) {
				return cast{}, false
			}
		}
		for _, o := range s.Vars {
			if o.Name == root {
				return cast{}, false
			}
		}
	}
	return cast{}, false
}

// rewritten ends the smart casts of the fields of x, and that of x unless t, the type of its
// new value, is one that it can hold, or the value is that of a call that changes x itself.
func (c *checker) rewritten(x, value syntax.Expr, t Type, end int) {
	p := path(x)
	if c.casts == 0 || p == "" {
		return
	}
	k, ok := c.findCast(p)
	if k.empty && t != nil && t != None && !isOption(c.option(t)) {
		if o, _ := c.option(c.whole(x)).(*Option); o != nil {
			c.narrow([]cast{{path: p, t: o.Elem, opened: true}}, end)
		}
		return
	}
	ends := ok && t != nil && !(k.t != nil && (c.assignable(k.t, t) || changes(value, p) && c.assignable(t, k.t)))
	if !ends && len(c.fieldCasts(p)) == 0 {
		return
	}
	if ends || !ok {
		k = cast{path: p}
	}
	k.anew = true
	c.narrow([]cast{k}, end)
}

// changes reports whether x is a call that takes `mut` what path spells.
func changes(x syntax.Expr, name string) bool {
	call, ok := bare(x).(*syntax.Call)
	return ok && slices.ContainsFunc(call.Args, func(a *syntax.Arg) bool { return a.Mut && path(a.X) == name })
}

// fieldCasts returns the smart casts in force for what is inside of path.
func (c *checker) fieldCasts(path string) (list []cast) {
	if c.casts == 0 {
		return nil
	}
	for s := c.scope; s != nil; s = s.Parent {
		for _, k := range s.casts {
			if within(k.path, path) {
				if k, ok := c.findCast(k.path); ok {
					list = append(list, k)
				}
			}
		}
	}
	return list
}

// within reports whether path is a field or an element of what outer spells.
func within(path, outer string) bool {
	rest, ok := strings.CutPrefix(path, outer)
	return ok && rest != "" && (rest[0] == '.' || rest[0] == '[')
}

// late marks casts that a statement leaves behind.
func late(casts []cast) []cast {
	for i := range casts {
		casts[i].late = true
	}
	return casts
}

// path spells a chain of names such as a.b[0].c, "" for anything else.
func path(x syntax.Expr) string {
	switch x := x.(type) {
	case *syntax.Ident:
		return Plain(x.Name)
	case *syntax.Selector:
		if p := path(x.X); p != "" && x.Sel.Name != "" {
			return p + "." + Plain(x.Sel.Name)
		}
	case *syntax.Index:
		if len(x.Args) != 1 {
			return ""
		}
		at := path(x.Args[0])
		switch n := x.Args[0].(type) {
		case *syntax.Lit:
			if n.Kind == syntax.Number {
				at = n.Text
			}
		case *syntax.EnumVal:
			at = "." + n.Name.Name
		case *syntax.StringLit:
			if x.Key != 0 {
				at = "'" + strconv.Itoa(int(x.Key))
			}
		}
		if p := path(x.X); p != "" && at != "" {
			return p + "[" + at + "]"
		}
	case *syntax.Paren:
		return path(x.X)
	case *syntax.MutExpr:
		return path(x.X)
	case *syntax.Unary:
		if x.Op == syntax.Star {
			return path(x.X)
		}
	}
	return ""
}

// asked spells x, which something asks for its type, "" if that tells nothing about it later: V does not learn it
// from `*p is T`.
func asked(x syntax.Expr) string {
	if u, ok := bare(x).(*syntax.Unary); ok && u.Op == syntax.Star || behindStar(x) {
		return ""
	}
	return path(x)
}

// behindStar reports whether x is a field or an element of what a `*` gives, as in (*p).a: V does not keep the type of one.
func behindStar(x syntax.Expr) bool {
	for in := false; ; in = true {
		switch y := bare(x).(type) {
		case *syntax.Selector:
			x = y.X
		case *syntax.Index:
			x = y.X
		case *syntax.Unary:
			return in && y.Op == syntax.Star
		default:
			return false
		}
	}
}

func (c *checker) fnDecl(d *syntax.FnDecl) {
	c.attributes(d.Attrs)
	if d.Lang == "" {
		c.attrRules(d.Attrs, "fn", d.Name)
	}
	c.conditions, c.tied, c.ties = nil, nil, nil
	recvObj := c.fnObject(d)
	e := c.fnEnv(d)
	names := e.tparams[len(c.tparams):]
	c.language(d)
	c.fnRules(d)
	if d.Lang != "" {
		c.hollowTypes(d)
	}
	if d.Comptime && computesTypes(d) || d.Lang != "" { // types have no meaning here, and V does not look for those of C
		if d.Comptime && d.Lang == "" {
			c.makesType(d)
		}
		c.mute++
		defer func() { c.mute-- }()
	}
	near := c.near
	defer func() { c.near = near }()
	objs := c.typeParams
	var received map[string]*limit
	if c.given == nil {
		received = c.receiverLimits(d)
	}
	for _, id := range append(receiverIdents(d), innerParams(d)...) {
		if id != nil && !slices.ContainsFunc(d.TypeParams, func(own *syntax.Ident) bool { return own.Name == id.Name }) {
			c.typeParam(id)
		}
	}
	defer func() { c.typeParams = objs }()
	c.withParams(d.Span, names, d.TypeParams, func() {
		if c.limits = received; c.raw != nil && received == nil {
			c.limits = map[string]*limit{}
		}
		if c.given == nil {
			c.constraints(d.TypeParams, d.Constraints)
		}
		if c.raw != nil {
			c.raw.params, c.raw.first = names, c.limits
		}
		if received != nil {
			for _, o := range c.typeParams[len(objs):] {
				if l := received[o.Name]; l != nil && o.Type == nil {
					o.Type = l.by
				}
			}
		}
		s := c.open(d)
		defer c.close(s)
		defer func(old *syntax.FnDecl) { c.decl = old }(c.decl)
		c.decl = d
		if d.Static != nil {
			if o := c.pkg.Lookup(d.Static.Name); o != nil {
				c.use(d.Static, o)
			} else {
				c.typ(d.Static) // it tells if there is none
			}
		}
		if d.Receiver != nil {
			var t Type = &Chan{}
			if x, ok := d.Receiver.Type.(*syntax.ChanType); !ok || x.Elem != nil || x.Thread { // not `ch chan`, for all of them
				t = c.receiverType(d)
			}
			if d.Receiver.Name != nil {
				o := c.bind(d.Receiver.Name, ParamObj, t, d.Receiver.Mut)
				o.Node = d.Receiver
				c.sharing = c.sharing || d.Receiver.Kind == syntax.KwShared
				defer func(old *syntax.Param) { c.self = old }(c.self)
				c.self = d.Receiver
				c.lateMut(d.Receiver)
			}
		}
		if recvObj != nil && c.info != nil {
			c.info.uses = append(c.info.uses, Use{Span: d.Name.Span, Obj: recvObj, Def: true})
		}
		ret := c.params(d.Params, d.Ret)
		c.signature(d, ret)
		c.mutParams(d)
		if d.Receiver != nil && GivesPage(ret) {
			has := func(p *syntax.Param) bool { return c.isContext(p, ret.(*Named)) }
			if o, _ := c.local("ctx"); o == nil && !has(d.Receiver) && !slices.ContainsFunc(d.Params, has) {
				var t Type
				ctx := c.pkg.Lookup("Context")
				if ctx != nil && ctx.Kind == StructObj {
					t = named(ctx, nil)
				}
				if ctx != nil { // V does not look for another name
					c.magic("ctx", t, nil)
				}
			}
			if !has(d.Receiver) {
				c.answers(d, has)
			}
		}
		c.contracts(d, ret)
		defer func(old bool) { c.promising = old }(c.promising)
		c.promising = d.Spec
		if d.Body == nil {
			return
		}
		old := c.fn
		c.fn = &fnInfo{name: d.Name.Name, ret: ret, main: c.propagates(d.Name.Name), body: d.Body.Stmts,
			own: d.TypeParams, unsafe: hasAttr(d.Attrs, c.unit.File.Src, "unsafe"), noreturn: hasAttr(d.Attrs, c.unit.File.Src, "noreturn"), optional: hasAttr(d.Attrs, c.unit.File.Src, "if"),
			wraps: wraps(d.Attrs, c.unit.File.Src)}
		if c.given != nil {
			c.fn.own = nil
		}
		c.fn.self = c.itself(d)
		generic := len(c.tparams) > 0
		if (generic || c.given != nil) && d.Receiver != nil && d.Receiver.Name != nil {
			c.fn.recv = c.receiverType(d)
		}
		c.in(place{top: true}, func() { c.stmts(d.Body.Stmts) })
		if c.raw != nil {
			c.walkBody(d.Body)
		}
		c.missingReturn(d.Name, d.Body, ret, c.isNoreturn(d) || generic && c.returnsLater(d.Body, ret))
		c.endless(d)
		c.unread(d, s)
		c.fn = old
	})
}

// receiverType reads the type of the receiver of d. V does not look at what that is given.
func (c *checker) receiverType(d *syntax.FnDecl) Type {
	x := d.Receiver.Type
	for {
		p, ok := x.(*syntax.PrefixType)
		if !ok {
			break
		}
		x = p.X
	}
	c.loosely = x
	defer func() { c.loosely = nil }()
	return c.typ(d.Receiver.Type)
}

// propagates reports whether a function can use `!` without returning an error.
func (c *checker) propagates(name string) bool {
	switch name {
	case "main":
		return true
	case "before_each", "after_each", "before_all", "after_all":
	default:
		if !strings.HasPrefix(name, "test_") && !strings.HasPrefix(name, "testsuite_") {
			return false
		}
	}
	file := filepath.Base(c.unit.Path)
	return project.IsTest(file) && !strings.HasSuffix(file, ".native.v") // V only knows the tests for C
}

// language reports a function of JS in a file for C, or the other way round.
func (c *checker) language(d *syntax.FnDecl) {
	lang, _, _ := strings.Cut(d.Lang, ".")
	other := "JS"
	switch lang {
	case "C":
	case "JS":
		other = "C"
	default:
		return
	}
	if file := strings.TrimRight(c.unit.Path, "v"); c.info == nil || !strings.HasSuffix(file, "."+strings.ToLower(other)+".") {
		return
	}
	mute := c.mute
	c.mute -= c.info.in.mute // this is reported even where nothing else is, in files for JS
	c.errorf(d.Name, "language", "a function of "+lang+" cannot be in this file, whose name says that it is for "+other)
	c.mute = mute
}

func (c *checker) isNoreturn(d *syntax.FnDecl) bool {
	return hasAttr(d.Attrs, c.unit.File.Src, "noreturn") || hasAttr(d.Attrs, c.unit.File.Src, "_naked")
}

func (c *checker) missingReturn(at syntax.Node, b *syntax.Block, ret Type, exempt bool) {
	if exempt || ret == nil || ret == Void || b.RBrace < 0 {
		return
	}
	if e, ok := unwrap(ret); ok && isVoid(e) {
		return
	}
	if len(c.loose) > 0 {
		last := b.Pos()
		if n := len(b.Stmts); n > 0 {
			last = b.Stmts[n-1].Pos()
		}
		if c.doubtful(at.Pos(), b.Pos()) || c.doubtful(last, b.End()) {
			return
		}
	}
	if !c.terminates(b.Stmts) && !slices.ContainsFunc(b.Stmts, c.returnsOnError) {
		c.errorf(at, "missing-return", "missing return at the end of `"+c.fn.name+"`")
	}
}

// returnsLater reports whether V leaves the missing return of a generic function for when it is
// called: if it returns somewhere and gives a `[]T` or a `Box[T]`, or if it ends in a `$if` or in
// a call that only passes its error on. Of a plain `T` it asks as of any other type.
func (c *checker) returnsLater(b *syntax.Block, ret Type) bool {
	if len(b.Stmts) == 0 || known(ret) {
		return false
	}
	if s, ok := b.Stmts[len(b.Stmts)-1].(*syntax.ExprStmt); ok {
		switch x := s.X.(type) {
		case *syntax.Postfix:
			if x.Op != syntax.Inc && x.Op != syntax.Dec && c.info != nil && isVoid(c.info.typeOf(x)) {
				return true
			}
		case *syntax.If:
			if x.Comptime {
				return true
			}
		}
	}
	if _, plain := ret.(*TypeParam); plain {
		return false
	}
	found := false
	syntax.Walk(b, func(n syntax.Node) bool {
		switch n := n.(type) {
		case *syntax.Return:
			found = true
		case *syntax.ForIn:
			return !found && !n.Comptime // what is in a `$for` does not count
		}
		return !found
	})
	return found
}

// returnsOnError reports whether a statement has an `or` block that returns. V
// takes a function with one for complete, whatever follows.
func (c *checker) returnsOnError(s syntax.Stmt) bool {
	returns := func(x syntax.Expr) bool {
		for {
			switch y := x.(type) {
			case *syntax.Paren:
				x = y.X
				continue
			case *syntax.OrExpr:
				return c.terminates(y.Body.Stmts)
			}
			return false
		}
	}
	switch s := s.(type) {
	case *syntax.ExprStmt:
		return returns(s.X)
	case *syntax.DefineStmt:
		return slices.ContainsFunc(s.Rhs, returns)
	case *syntax.AssignStmt:
		return slices.ContainsFunc(s.Rhs, returns)
	}
	return false
}

func (c *checker) fnObject(d *syntax.FnDecl) *Object {
	name := Plain(d.Name.Name)
	var o *Object
	switch {
	case d.Receiver != nil:
		o = c.pkg.method(receiverName(d.Receiver.Type, c.unit.File.Src), name)
	case d.Static != nil:
		o = c.pkg.static(d.Static.Name, name)
	case d.Lang != "":
		o = c.pkg.lookupC(name)
	default:
		o = c.pkg.Function(name)
	}
	unit, at := c.unit, d.Name.Span
	if c.info != nil && c.info.in.was != nil { // the package knows it as it was
		in := c.info.in
		if d != in.Unit.File.Decls[0] {
			return nil
		}
		unit, at = in.base, in.was.Name.Span
	}
	if o != nil && o.Unit == unit && o.Span == at {
		return o
	}
	return c.twin(unit, at)
}

// params declares the parameters of a function and returns its result type.
func (c *checker) params(params []*syntax.Param, ret syntax.Expr) Type {
	var t Type
	for i, p := range params {
		if i == 0 || p.Type != params[i-1].Type { // not after the first of `a, b int`
			t = c.typ(p.Type)
		}
		if p.Name != nil {
			o := c.bind(p.Name, ParamObj, t, p.Mut)
			o.Node = p
			c.sharing = c.sharing || p.Kind == syntax.KwShared
			c.lateMut(p)
		}
	}
	if ret == nil {
		return Void
	}
	c.nameOnly = false
	c.heading.noAny = true
	return c.typ(ret)
}

func (c *checker) block(b *syntax.Block) { c.blockIn(b, c.place.inner()) }

// onlyBlock checks a block that is a statement by itself.
func (c *checker) onlyBlock(b *syntax.Block) {
	p := c.place.inner()
	p.early = c.place.before
	c.blockIn(b, p)
}

func (c *checker) blockIn(b *syntax.Block, p place) {
	if b == nil || c.apart(b) {
		return
	}
	s := c.open(b)
	c.in(p, func() { c.stmts(b.Stmts) })
	c.close(s)
}

func (c *checker) stmts(list []syntax.Stmt) {
	flow := flow{place: c.place}
	defer func(old bool) { c.doubt, c.place = old, flow.place }(c.doubt)
	for i, s := range list {
		if c.only > 0 && int(c.only) < s.Pos() {
			return
		}
		c.step(&flow, s, i == len(list)-1)
		c.doubt = len(c.loose) > 0 && c.doubtful(s.Pos(), s.End())
		if c.each == nil {
			c.stmt(s)
		} else {
			c.inEach(s)
		}
	}
}

// blockValue types a block whose last expression is its value. ends is true when
// control never reaches the end of the block.
func (c *checker) blockValue(b *syntax.Block, want Type) (t Type, ends bool) {
	s := c.open(b)
	defer c.close(s)
	defer func(old bool, place place) { c.doubt, c.place = old, place }(c.doubt, c.place)
	flow := flow{value: true}
	end, _ := last(b).(*syntax.ExprStmt)
	unsafely := end != nil && c.within == end.X
	values := len(b.Stmts) - 1 // where the values begin
	if c.lines {
		for ; values > 0; values-- {
			if _, ok := b.Stmts[values-1].(*syntax.ExprStmt); !ok {
				break
			}
		}
		c.lines = false
	}
	t = Void
	for i, st := range b.Stmts {
		c.step(&flow, st, i >= values)
		c.doubt = len(c.loose) > 0 && c.doubtful(st.Pos(), st.End())
		if i < len(b.Stmts)-1 {
			c.stmt(st)
			continue
		}
		switch st := st.(type) {
		case *syntax.ExprStmt:
			if m, ok := st.X.(*syntax.MutExpr); ok { // V reads it as it does `mut x := 1`
				c.mayMut = m
			}
			t = c.valued(st.X, want)
			if call, ok := st.X.(*syntax.Call); ok && c.ends == call || c.stopsAt(st.X, true) {
				return nil, true
			}
			c.valuesBefore(b.Stmts[:i], st.X, t, unsafely)
		case *syntax.Return:
			if st.Bare() {
				tup := &Tuple{}
				w, _ := want.(*Tuple)
				for j, r := range st.Results {
					var wj Type
					if w != nil && j < len(w.Elems) {
						wj = w.Elems[j]
					}
					tup.Elems = append(tup.Elems, c.value(r, wj))
				}
				return tup, false
			}
			c.stmt(st)
			return nil, true
		case *syntax.Block: // it gives the value of the one that it ends with
			return c.blockValue(st, want)
		default:
			c.stmt(st)
			return Void, c.terminates(b.Stmts[i:])
		}
	}
	return t, false
}

// valuesBefore reports the lines that are before x, a call at the end of a block that gives the several values of t: V takes the last
// ones for values too, if they are as many as it looks for. unsafely tells that the block is an `unsafe` one.
func (c *checker) valuesBefore(before []syntax.Stmt, x syntax.Expr, t Type, unsafely bool) {
	several, ok := t.(*Tuple)
	if !ok || !c.ruled() {
		return
	}
	call := bare(x)
	switch y := call.(type) {
	case *syntax.Postfix: // f()!
		call = bare(y.X)
	case *syntax.OrExpr:
		call = bare(y.X)
	}
	n := len(several.Elems) - 1
	if n < 1 || len(before) < n || !isA[*syntax.Call](call) {
		return
	}
	for _, s := range before[len(before)-n:] {
		e, ok := s.(*syntax.ExprStmt)
		if !ok {
			return
		}
		switch y := bare(e.X).(type) {
		case *syntax.Call, *syntax.Builtin, *syntax.Spawn:
		case *syntax.If, *syntax.Match, *syntax.Unsafe:
			return
		case *syntax.OrExpr, *syntax.Lock:
			if unsafely { // in an `unsafe`
				return
			}
		case *syntax.Postfix:
			if unsafely && y.Op != syntax.Inc && y.Op != syntax.Dec {
				return
			}
		case *syntax.Binary:
			if unsafely && y.Op != syntax.Shl && y.Op != syntax.Arrow {
				return
			}
		default:
			if unsafely {
				return
			}
		}
	}
	first := before[len(before)-n].(*syntax.ExprStmt).X
	names := []string{"a", "b", "c", "d", "e"}
	list := "a, b"
	if n < len(names) {
		list = strings.Join(names[:n+1], ", ")
	}
	c.rule(first, Error, "count", "V takes this for one of the "+strconv.Itoa(n+1)+" values that the block gives: take those of the call first, as in `"+list+" := "+c.text(x)+"`, and end with `"+list+"`")
}

func (c *checker) exprValued(x syntax.Expr, want Type) Type {
	switch x := x.(type) {
	case *syntax.If:
		return c.record(x, c.ifExpr(x, want, true))
	case *syntax.Match:
		return c.record(x, c.matchExpr(x, want, true))
	case *syntax.PrefixType:
		switch x.Op {
		case syntax.Question: // V does not look at what follows, unless it is a cast or a literal
			c.mute++
			c.expr(x, nil)
			c.mute--
			c.notOption(x, x)
			return nil
		case syntax.KwShared:
			if id, ok := x.X.(*syntax.Ident); ok {
				return c.record(x, c.expr(id, want))
			}
		}
	case *syntax.Select:
		c.expr(x, want)
		return c.record(x, Bool)
	case *syntax.Postfix:
		if t := c.expr(x, want); t != Void || c.info == nil || x.Op != syntax.Inc && x.Op != syntax.Dec {
			return t
		}
		return c.record(x, c.info.typeOf(x.X)) // r := p++
	}
	t := c.expr(x, want)
	if t == nil && c.casts > 0 { // one of several types: it is what it was
		if k, ok := c.findCast(path(x)); ok && k.t == nil {
			whole := c.whole(x)
			if want != nil && !c.assignable(want, whole) && !slices.ContainsFunc(k.any, func(t Type) bool { return known(t) && !c.assignable(want, t) }) {
				return nil // V looks at each of the types that it can have
			}
			return whole
		}
	}
	return t
}

// terminates reports whether control cannot run past the end of the list.
func (c *checker) terminates(list []syntax.Stmt) bool { return c.stops(list, true) }

// stops reports whether control cannot run past the end of the list. If jumps is false, V
// has to see that it leaves the function, which is when it keeps what a test told: it does
// not with break, with continue or with a loop that has no end.
func (c *checker) stops(list []syntax.Stmt, jumps bool) bool {
	last := true
	for _, s := range slices.Backward(list) {
		switch s.(type) {
		case *syntax.EmptyStmt, *syntax.HashStmt, *syntax.FnDecl, *syntax.Defer:
			continue
		}
		if c.leaves(s, last, jumps) {
			return true
		}
		last = false
	}
	return false
}

// leaves reports whether control cannot run past a statement. When in doubt it
// says so of the last one of a block only.
func (c *checker) leaves(s syntax.Stmt, last, jumps bool) bool {
	switch s := s.(type) {
	case *syntax.Return:
		return true
	case *syntax.Branch:
		return jumps
	case *syntax.Assert:
		l, ok := s.X.(*syntax.Lit)
		return ok && l.Kind == syntax.KwFalse
	case *syntax.Block:
		return c.stops(s.Stmts, jumps)
	case *syntax.For:
		if !jumps {
			return false
		}
		if s.Cond != nil {
			l, ok := s.Cond.(*syntax.Lit)
			return ok && l.Kind == syntax.KwTrue
		}
		return !breaks(s.Body.Stmts)
	case *syntax.ExprStmt:
		if x, ok := s.X.(*syntax.If); ok && x.Comptime && !last && !c.compiles(x) {
			return false
		}
		return c.stopsAt(s.X, jumps)
	case *syntax.Asm, *syntax.BadStmt, *syntax.LabelStmt:
		return last // not understood
	}
	return false
}

// compiles reports whether one of the branches of a `$if` is compiled for sure, although it may
// not be known which.
func (c *checker) compiles(x *syntax.If) bool {
	return slices.ContainsFunc(x.Branches, func(b *syntax.IfBranch) bool {
		return b.Cond == nil || condTruth(b.Cond, c.w.Target) == project.Yes
	})
}

func (c *checker) stopsAt(x syntax.Expr, jumps bool) bool {
	switch x := x.(type) {
	case *syntax.MutExpr:
		return c.stopsAt(x.X, jumps)
	case *syntax.If:
		if x.Comptime {
			// Judge only the branches that are compiled if nobody asks for more. Without
			// an $else, an earlier $if may cover the other cases.
			for i, b := range x.Branches {
				if truth := BranchTruth(x, i, c.w.Target); truth == project.No || jumps && truth == project.Maybe && b.Cond != nil {
					continue
				}
				if !c.stops(b.Body.Stmts, jumps) {
					return false
				}
				if BranchTruth(x, i, c.w.Target) == project.Yes {
					return true
				}
			}
			return jumps || x.Branches[len(x.Branches)-1].Cond == nil
		}
		for _, b := range x.Branches {
			if !c.stops(b.Body.Stmts, jumps) {
				return false
			}
		}
		return x.Branches[len(x.Branches)-1].Cond == nil
	case *syntax.Match:
		for _, b := range x.Branches {
			if !c.stops(b.Body.Stmts, jumps) {
				return false
			}
		}
		return len(x.Branches) > 0 && c.covers(x)
	case *syntax.Select:
		for _, b := range x.Branches {
			if !c.stops(b.Body.Stmts, jumps) {
				return false
			}
		}
		return len(x.Branches) > 0
	case *syntax.Unsafe:
		return c.stops(x.Body.Stmts, jumps)
	case *syntax.Lock:
		return c.stops(x.Body.Stmts, jumps)
	case *syntax.OrExpr:
		return c.stopsAt(x.X, jumps)
	case *syntax.Call:
		return c.neverReturns(x.Fn)
	case *syntax.ComptimeCall:
		return x.Name.Name == "compile_error"
	case *syntax.BadExpr:
		return true
	}
	return false
}

// covers reports whether one of the branches of a match is always taken, or whether it is
// not certain.
func (c *checker) covers(x *syntax.Match) bool {
	if x.Comptime || c.info == nil {
		return true
	}
	for _, b := range x.Branches {
		if b.Else {
			return true
		}
	}
	n, ok := deref(c.under(c.info.typeOf(x.Subject))).(*Named)
	if !ok {
		b, ok := c.under(c.info.typeOf(x.Subject)).(*Basic)
		return !ok || b == Bool || b == Void || b == Nil // needsElse has reported the bools
	}
	o := c.w.decl(c.pkg, n)
	if o == nil || o.Kind != EnumObj || o.HasAttr("flag") { // as exhaustive and needsElse have the rest
		return true
	}
	seen := map[string]bool{}
	for _, b := range x.Branches {
		for _, cond := range b.Conds {
			switch cond := cond.(type) {
			case *syntax.EnumVal:
				seen[Plain(cond.Name.Name)] = true
			case *syntax.Selector:
				seen[Plain(cond.Sel.Name)] = true
			}
		}
	}
	return !slices.ContainsFunc(c.w.info(o).fields, func(f *Object) bool { return !seen[f.Name] })
}

func (c *checker) neverReturns(fn syntax.Expr) bool {
	switch f := fn.(type) {
	case *syntax.Ident:
		if o, _ := c.local(Plain(f.Name)); o != nil {
			return false
		}
		o := c.lookupQuiet(Plain(f.Name))
		return o != nil && o.Kind == FnObj && (o.HasAttr("noreturn") || o.Pkg == c.w.Builtin && (o.Name == "panic" || o.Name == "exit"))
	case *syntax.Selector:
		if id, ok := f.X.(*syntax.Ident); ok {
			if id.Name == "C" {
				if f.Sel.Name == "exit" || f.Sel.Name == "abort" || f.Sel.Name == "_exit" || f.Sel.Name == "longjmp" {
					return true
				}
				o := c.pkg.lookupC(f.Sel.Name)
				return o != nil && o.HasAttr("noreturn")
			}
			for _, im := range c.unit.Imports {
				if im.Name == id.Name {
					if p := c.at(c.w.Resolve(c.unit, im.Path)); p != nil {
						o := p.Function(f.Sel.Name)
						return o != nil && o.HasAttr("noreturn")
					}
				}
			}
			if o, _ := c.local(Plain(id.Name)); o != nil {
				if m, ok := c.member(o.Type, Plain(f.Sel.Name)); ok == present && m.Obj != nil {
					return m.Obj.HasAttr("noreturn")
				}
			}
		} else if sel, ok := f.X.(*syntax.Selector); ok && c.info != nil {
			if t := c.info.typeOf(sel); t != nil {
				m, ok := c.member(t, Plain(f.Sel.Name))
				return ok == present && m.Obj != nil && m.Obj.HasAttr("noreturn")
			}
		}
	}
	return false
}

func (c *checker) lookupQuiet(name string) *Object {
	e := *c.env
	e.c = nil
	return e.lookup(name)
}

// breaks reports whether a loop body can leave the loop with break or goto.
func breaks(list []syntax.Stmt) bool {
	found := false
	var stmts func([]syntax.Stmt, bool)
	expr := func(x syntax.Expr, inner bool) {}
	expr = func(x syntax.Expr, inner bool) {
		switch x := x.(type) {
		case *syntax.If:
			for _, b := range x.Branches {
				stmts(b.Body.Stmts, inner)
			}
		case *syntax.Match:
			for _, b := range x.Branches {
				stmts(b.Body.Stmts, inner)
			}
		case *syntax.Select:
			for _, b := range x.Branches {
				stmts(b.Body.Stmts, inner)
			}
		case *syntax.Unsafe:
			stmts(x.Body.Stmts, inner)
		case *syntax.Lock:
			stmts(x.Body.Stmts, inner)
		case *syntax.OrExpr:
			expr(x.X, inner)
			stmts(x.Body.Stmts, inner)
		}
	}
	stmts = func(list []syntax.Stmt, inner bool) {
		for _, s := range list {
			switch s := s.(type) {
			case *syntax.Branch:
				if s.Kind != syntax.KwContinue && (!inner || s.Label != nil) {
					found = true
				}
			case *syntax.Block:
				stmts(s.Stmts, inner)
			case *syntax.For:
				stmts(s.Body.Stmts, true)
			case *syntax.ForIn:
				stmts(s.Body.Stmts, true)
			case *syntax.ExprStmt:
				expr(s.X, inner)
			case *syntax.DefineStmt:
				for _, r := range s.Rhs {
					expr(r, inner)
				}
			case *syntax.AssignStmt:
				for _, r := range s.Rhs {
					expr(r, inner)
				}
			}
		}
	}
	stmts(list, false)
	return found
}
