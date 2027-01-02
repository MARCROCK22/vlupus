package cache

import (
	"hash/maphash"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"time"
	"unicode/utf8"
	"unique"
	"unsafe"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// Outline is what is kept of every file of a project to answer about all of it: the
// texts and the trees would take too much memory.
type Outline struct {
	stamp
	Module  string
	Imports []string // a.b.c, and what it uses without a line that says it
	names   string   // of what it declares, one after the other
	// decls has one more at the end, whose name begins where that of the last one ends.
	decls []declared
	words []uint32 // the hashes of the words in its text, in order
	flags bool     // it may say with which flags to build it
}

// declared is a declaration.
type declared struct {
	name           uint32 // where it starts in the names
	line, col, end uint32 // of the name in the file
	lines          uint8  // from the first of the name to its last, 0 but for odd code
	kind           sema.Kind
}

// Decl is a declaration that a file has at its top level.
type Decl struct {
	Name            string // with the type of a method before it, as in Foo.bar
	Kind            sema.Kind
	Line, Col       uint32 // where the name is, as text.Lines counts
	EndLine, EndCol uint32
}

func (o *Outline) decl(i int) Decl {
	d := o.decls[i]
	return Decl{o.name(i), d.kind, d.line, d.col, d.line + uint32(d.lines), d.end}
}

func (o *Outline) name(i int) string { return o.names[o.decls[i].name:o.decls[i+1].name] }

// has reports whether a word with this hash is in the text. Hashes are spread evenly, so
// it is known more or less where to look.
func (o *Outline) has(h uint32) bool {
	n := len(o.words)
	i := int(uint64(h) * uint64(n) >> 32)
	for i > 0 && o.words[i-1] >= h {
		i--
	}
	for i < n && o.words[i] < h {
		i++
	}
	return i < n && o.words[i] == h
}

// outliner makes outlines. Its parts are used again for the next one.
type outliner struct {
	src   string
	words words
	names []byte
	decls []declared
	paths []string
	buf   []byte
	kept  kept

	at, start int // the last place that was looked for, and the start of its line
	line      uint32
}

var outliners = sync.Pool{New: func() any { return &outliner{} }}

// kept has the outlines of a whole project, a lot of them in each piece of memory. They
// are small, and there are many.
type kept struct {
	outlines pieces[Outline]
	names    pieces[byte]
	decls    pieces[declared]
	paths    pieces[string]
	words    pieces[uint32]
}

type pieces[T any] struct{ last []T }

// keep returns a copy of a list. It takes no more memory than the list, but that is only
// free when all the others of the same piece are.
func (p *pieces[T]) keep(list []T) []T {
	if len(list) == 0 {
		return nil
	}
	if len(list) > cap(p.last)-len(p.last) {
		room := 16 << 10 / int(unsafe.Sizeof(list[0]))
		if len(list) > room/4 {
			return slices.Clip(slices.Clone(list))
		}
		p.last = make([]T, 0, room)
	}
	from := len(p.last)
	p.last = append(p.last, list...)
	return slices.Clip(p.last[from:])
}

// keep returns a copy of an outline and its words that may stay for the whole session.
func (b *outliner) keep(o *Outline, words []uint32) *Outline {
	k := &b.kept
	names := k.names.keep(b.names)
	return &k.outlines.keep([]Outline{{
		stamp: o.stamp, Module: o.Module, Imports: k.paths.keep(o.Imports),
		names: unsafe.String(unsafe.SliceData(names), len(names)), decls: k.decls.keep(o.decls), words: k.words.keep(words), flags: o.flags,
	}})[0]
}

// outline returns the outline of a parsed file, without its words. It is made of parts of
// the outliner.
func (b *outliner) outline(src string, u *sema.Unit) *Outline {
	b.src, b.at, b.start, b.line, b.decls = src, 0, 0, 0, b.decls[:0]
	b.names = b.names[:0]
	b.collect(u.File.Decls)
	b.decls = append(b.decls, declared{name: uint32(len(b.names))})
	b.src = ""
	return &Outline{Module: same(u.Module), decls: b.decls, Imports: b.imports(u), flags: project.IsTest(filepath.Base(u.Path)) && project.AsksFlags(src)}
}

// imports returns the paths that a file imports.
func (b *outliner) imports(u *sema.Unit) []string {
	b.paths = b.paths[:0]
	for _, im := range u.Imports {
		b.paths = append(b.paths, same(im.Path))
	}
	if strings.Contains(u.File.Src, "$embed_file(") { // what it returns is of a module that nobody has to import
		b.paths = append(b.paths, "v.embed_file")
	}
	return b.paths
}

// same returns one string for all that are equal. The names of modules are repeated all
// over a project.
func same(s string) string { return unique.Make(s).Value() }

func (b *outliner) add(kind sema.Kind, id *syntax.Ident, before ...string) {
	if id == nil || id.Name == "" {
		return
	}
	d := declared{name: uint32(len(b.names)), kind: kind}
	for _, s := range before {
		b.names = append(b.names, s...)
	}
	b.names = append(b.names, id.Name...)
	d.line, d.col = b.position(id.Pos())
	last, end := b.position(id.End())
	d.lines, d.end = uint8(last-d.line), end
	b.decls = append(b.decls, d)
}

// position is text.Lines.Position, for places that mostly come in order.
func (b *outliner) position(off int) (line, col uint32) {
	if off < b.at {
		b.at, b.start, b.line = 0, 0, 0
	}
	if n := strings.Count(b.src[b.at:off], "\n"); n > 0 {
		b.line += uint32(n)
		b.start = strings.LastIndexByte(b.src[:off], '\n') + 1
	}
	b.at = off
	for _, r := range b.src[b.start:off] {
		if col++; r > 0xffff {
			col++
		}
	}
	return b.line, col
}

// collect lists what WorkspaceSymbols finds, by the names it shows.
func (b *outliner) collect(decls []syntax.Stmt) {
	in := func(lang string) (before []string) {
		if lang != "" {
			before = []string{lang, "."}
		}
		return before
	}
	for _, d := range decls {
		switch d := d.(type) {
		case *syntax.FnDecl:
			switch {
			case d.Receiver != nil && d.Receiver.Type != nil:
				t := b.src[d.Receiver.Type.Pos():d.Receiver.Type.End()]
				if strings.ContainsAny(t, " \t\r\n\v\f") || !ascii(t) {
					t = strings.Join(strings.Fields(t), " ")
				}
				b.add(sema.MethodObj, d.Name, strings.TrimLeft(t, "&"), ".")
			case d.Static != nil:
				b.add(sema.MethodObj, d.Name, d.Static.Name, ".")
			default:
				b.add(sema.FnObj, d.Name, in(d.Lang)...)
			}
		case *syntax.StructDecl:
			b.add(sema.StructObj, d.Name, in(d.Lang)...)
		case *syntax.InterfaceDecl:
			b.add(sema.InterfaceObj, d.Name, in(d.Lang)...)
		case *syntax.EnumDecl:
			b.add(sema.EnumObj, d.Name)
		case *syntax.TypeDecl:
			b.add(sema.AliasObj, d.Name, in(d.Lang)...)
		case *syntax.ConstDecl:
			for _, sp := range d.Specs {
				if sp.Static != nil {
					b.add(sema.ConstObj, sp.Name, sp.Static.Name, ".")
					continue
				}
				b.add(sema.ConstObj, sp.Name, in(sp.Lang)...)
			}
		case *syntax.GlobalDecl:
			for _, sp := range d.Specs {
				b.add(sema.GlobalObj, sp.Name, in(sp.Lang)...)
			}
		case *syntax.ComptimeIfDecl:
			for _, branch := range d.If.Branches {
				b.collect(branch.Body.Stmts)
			}
		case *syntax.ExprStmt:
			if m, ok := d.X.(*syntax.Match); ok && m.Comptime {
				for _, branch := range m.Branches {
					b.collect(branch.Body.Stmts)
				}
			}
		}
	}
}

func ascii(s string) bool {
	for i := range len(s) {
		if s[i] >= utf8.RuneSelf {
			return false
		}
	}
	return true
}

// readOutline reads a file and returns its outline, one without anything if it cannot.
func readOutline(path string) *Outline {
	b := outliners.Get().(*outliner)
	defer outliners.Put(b)
	text, st, ok := load(path, b.buf)
	b.buf = text
	if !ok {
		return &Outline{stamp: st, decls: []declared{{}}}
	}
	// The outline has nothing of the text, whose place the next file will take.
	src := unsafe.String(unsafe.SliceData(text), len(text))
	o := b.outline(src, sema.NewUnit(path, syntax.Skim(src)))
	o.stamp = st
	return b.keep(o, b.words.of(src))
}

// readImports is readOutline for a file of which only the imports matter.
func readImports(path string) *Outline {
	b := outliners.Get().(*outliner)
	defer outliners.Put(b)
	text, st, ok := load(path, b.buf)
	b.buf = text
	if !ok {
		return &Outline{stamp: st}
	}
	src := unsafe.String(unsafe.SliceData(text), len(text))
	u := sema.NewUnit(path, &syntax.File{Src: src, Imports: syntax.Imports(src)})
	return &Outline{stamp: st, Imports: slices.Clone(b.imports(u)), flags: project.IsTest(filepath.Base(u.Path)) && project.AsksFlags(src)}
}

// stamp tells whether a file is still as it was when it was read.
type stamp struct {
	size, time int64 // the size is -1 if there was no file
	// sum is that of the text of a file that had just been written. It could change
	// again without another size or time.
	sum uint64
}

// settled is how long after a change the time of a file is certain to tell a later
// change from it. Some disks count by twos.
const settled = 3 * time.Second

var seed = maphash.MakeSeed()

// load reads a file. It uses the space of buf if it is enough.
func load(path string, buf []byte) (text []byte, st stamp, ok bool) {
	st.size = -1
	f, err := os.Open(path)
	if err != nil {
		return buf[:0], st, false
	}
	defer f.Close()
	info, err := f.Stat()
	if err != nil || info.IsDir() {
		return buf[:0], st, false
	}
	text = slices.Grow(buf[:0], int(info.Size())+1)
	for {
		n, err := f.Read(text[len(text):cap(text)])
		text = text[:len(text)+n]
		if err == io.EOF {
			break
		} else if err != nil {
			return text[:0], st, false
		}
		text = slices.Grow(text, 1)
	}
	st.size, st.time = info.Size(), info.ModTime().UnixNano()
	if time.Since(info.ModTime()) < settled {
		st.sum = maphash.Bytes(seed, text)
	}
	return text, st, true
}

// current reports whether the file is still the one that was read.
func (st stamp) current(path string) bool {
	info, err := os.Stat(path)
	if err != nil {
		return st.size < 0
	}
	if info.Size() != st.size || info.ModTime().UnixNano() != st.time {
		return false
	}
	if st.sum == 0 {
		return true
	}
	b, err := os.ReadFile(path)
	return err == nil && maphash.Bytes(seed, b) == st.sum
}

// words is a set of hashes.
type words struct {
	slots []uint32 // open addressing, 0 is free
	list  []uint32
}

func isWord(c byte) bool {
	return c == '_' || c >= '0' && c <= '9' || c|0x20 >= 'a' && c|0x20 <= 'z'
}

var inWord = func() (t [256]bool) {
	for c := range t {
		t[c] = isWord(byte(c))
	}
	return t
}()

const (
	hashStart = 2166136261
	hashPrime = 16777619
)

// Spread is what Naming takes for the files that make a struct of another, as in A{...b}.
// It may give some more.
const Spread = "..."

// spreads looks for one in a text, at the beginning of a line, of a list or of an element.
func spreads(src string) bool {
	for at := 0; ; at += len(Spread) {
		i := strings.Index(src[at:], Spread)
		if i < 0 {
			return false
		}
		if at += i; spreadAfter(src[:at]) {
			return true
		}
	}
}

func spreadAfter(before string) bool {
	before = strings.TrimRight(before, " \t")
	return before == "" || strings.IndexByte("{,\n", before[len(before)-1]) >= 0
}

// hashOf returns the hash of a word, and false for what is not one that a name can be.
func hashOf(word string) (h uint32, ok bool) {
	if word == Spread {
		return mixed(hashStart), true
	}
	if word == "" || word[0] >= '0' && word[0] <= '9' {
		return 0, false
	}
	h = hashStart
	for i := range len(word) {
		if !inWord[word[i]] {
			return 0, false
		}
		h = (h ^ uint32(word[i])) * hashPrime
	}
	return mixed(h), true
}

// mixed spreads what tells a hash from another over all its bits. It is never 0.
func mixed(h uint32) uint32 {
	h = (h ^ h>>15) * 0x85ebca6b
	return max(h^h>>13, 1)
}

// of returns the hashes of the words in a text, but for those that start with a digit,
// until it is asked for those of another.
func (w *words) of(src string) []uint32 {
	w.list = w.list[:0]
	if w.slots == nil {
		w.slots = make([]uint32, 1<<10)
	}
	spread := false
	for i := 0; i < len(src); i++ {
		c := src[i]
		if !inWord[c] {
			if c == '.' && strings.HasPrefix(src[i:], Spread) { // as spreads does, but it would take longer
				spread = spread || spreadAfter(src[:i])
				i += len(Spread) - 1
			}
			continue
		}
		number := c >= '0' && c <= '9'
		h := uint32(hashStart)
		for inWord[c] {
			h = (h ^ uint32(c)) * hashPrime
			if i++; i == len(src) {
				break
			}
			c = src[i]
		}
		if !number {
			w.add(mixed(h))
		}
	}
	if spread {
		w.add(mixed(hashStart))
	}
	clear(w.slots) // for the next text
	slices.Sort(w.list)
	return w.list
}

func (w *words) add(h uint32) {
	mask := uint32(len(w.slots) - 1)
	i := h & mask
	for w.slots[i] != 0 {
		if w.slots[i] == h {
			return
		}
		i = (i + 1) & mask
	}
	w.slots[i] = h
	w.list = append(w.list, h)
	if 2*len(w.list) > len(w.slots) {
		w.slots = make([]uint32, 2*len(w.slots))
		old := w.list
		w.list = w.list[:0]
		for _, h := range old {
			w.add(h)
		}
	}
}
