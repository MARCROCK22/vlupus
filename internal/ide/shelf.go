package ide

import (
	"cmp"
	"hash/maphash"
	"math"
	"slices"
	"strings"
	"sync/atomic"
	"unicode/utf8"
	"unsafe"

	"github.com/MARCROCK22/vlupus/internal/sema"
)

// Completions are asked for at every letter, and almost everything they offer is the
// same every time: the names of a package, of builtin, the members of a type. Those
// lists are kept, in order, and an item is only made when an answer has it.

// list has names in alphabetical order, in the forms that the search wants.
type list struct {
	names []string
	lower []string
	sets  []uint64 // the characters in each
	objs  []*sema.Object
}

func newList(names []string, objs []*sema.Object) *list {
	l := &list{names: names, objs: objs, lower: make([]string, len(names)), sets: make([]uint64, len(names))}
	for i, n := range names {
		l.lower[i] = strings.ToLower(n)
		l.sets[i] = characters(l.lower[i])
	}
	return l
}

// listObjects lists objects by name. Those with the same name stay in the order given.
func listObjects(objs []*sema.Object) *list {
	slices.SortStableFunc(objs, func(a, b *sema.Object) int { return strings.Compare(a.Name, b.Name) })
	names := make([]string, len(objs))
	for i, o := range objs {
		names[i] = o.Name
	}
	return newList(names, objs)
}

// characters returns a bit for each letter, digit and underscore of a name.
func characters(lower string) (set uint64) {
	for i := range len(lower) {
		switch b := lower[i]; {
		case b >= 'a' && b <= 'z':
			set |= 1 << (b - 'a')
		case b >= '0' && b <= '9':
			set |= 1 << (26 + b - '0')
		case b == '_':
			set |= 1 << 36
		}
	}
	return set
}

// shelf is a list with the items that its names stand for.
type shelf struct {
	*list
	items []atomic.Pointer[Item]
	build func(i int) *Item
}

func newShelf(l *list, build func(i int) *Item) *shelf {
	return &shelf{l, make([]atomic.Pointer[Item], len(l.names)), build}
}

func (s *shelf) item(i int) *Item {
	if it := s.items[i].Load(); it != nil {
		return it
	}
	s.items[i].CompareAndSwap(nil, s.build(i))
	return s.items[i].Load()
}

// fixed returns a shelf of words of the language.
func fixed(kind ItemKind, detail string, words ...string) *shelf {
	words = slices.Sorted(slices.Values(words))
	return newShelf(newList(words, make([]*sema.Object, len(words))), func(i int) *Item {
		return &Item{Label: words[i], Kind: kind, Detail: detail}
	})
}

// maker makes items the way the code of a package writes their types.
type maker struct {
	world *sema.World
	from  *sema.Package
}

type (
	namesKey   struct{}
	cKey       struct{}
	reachedKey struct{ from *sema.Package }
	globalsKey struct{ u *sema.Unit }
	twiceKey   struct{ u *sema.Unit }
	packageKey struct {
		p    *sema.Package
		from string
		c    bool
	}
	membersKey struct {
		p      *sema.Package
		typ    string
		static bool
	}
)

// names returns the shelf of the top-level names of a package.
func (m *maker) names(p *sema.Package) *shelf {
	return m.world.Keep(packageKey{p, m.from.Key, false}, func() any {
		return m.objects(p.Keep(namesKey{}, func() any {
			var objs []*sema.Object
			p.Names(func(o *sema.Object) { objs = append(objs, o) })
			return listObjects(objs)
		}).(*list))
	}).(*shelf)
}

// cNames returns the shelf of what a package declares of C.
func (m *maker) cNames(p *sema.Package) *shelf {
	return m.world.Keep(packageKey{p, m.from.Key, true}, func() any {
		return m.objects(p.Keep(cKey{}, func() any {
			var objs []*sema.Object
			p.CNames(func(o *sema.Object) { objs = append(objs, o) })
			return listObjects(objs)
		}).(*list))
	}).(*shelf)
}

// reached returns the shelf of what other modules declare of C, among all those that the package
// has because of what it imports.
func (m *maker) reached() *shelf {
	return m.world.Keep(reachedKey{m.from}, func() any {
		var objs []*sema.Object
		type name struct {
			text string
			typ  bool
		}
		seen := map[name]bool{}
		take := func(o *sema.Object) {
			if n := (name{o.Name, o.Kind.IsType()}); !seen[n] {
				seen[n] = true
				objs = append(objs, o)
			}
		}
		m.from.CNames(take)
		m.world.Builtin.CNames(take)
		have := len(objs)
		for _, p := range m.world.Reach(m.from) {
			p.CNames(take)
		}
		return m.objects(listObjects(objs[have:]))
	}).(*shelf)
}

// twice returns the shelf of what a file declares that another one of its package declares too.
func (m *maker) twice(u *sema.Unit) *shelf {
	return m.world.Keep(twiceKey{u.Whole()}, func() any {
		return m.objects(listObjects(m.world.Twice(m.from, u.Whole())))
	}).(*shelf)
}

// globals returns the shelf of the variables of the modules that a file imports, which can
// be named alone there.
func (m *maker) globals(u *sema.Unit) *shelf {
	return m.world.Keep(globalsKey{u.Whole()}, func() any {
		var objs []*sema.Object
		for _, im := range u.Imports {
			if p := m.world.Package(m.world.Resolve(u, im.Path)); p != nil {
				p.Names(func(o *sema.Object) {
					if o.Kind == sema.GlobalObj {
						objs = append(objs, o)
					}
				})
			}
		}
		return m.objects(listObjects(objs))
	}).(*shelf)
}

func (m *maker) objects(l *list) *shelf {
	return newShelf(l, func(i int) *Item { return m.object(l.objs[i], nil) })
}

// membership has the members of a type: those with a declaration, and those that the
// compiler provides, which are offered after them. After a type its methods come apart:
// they are not called there.
type membership struct{ declared, provided, methods *shelf }

// members returns what follows a dot after a value of type t in the code of p, or after
// the type itself.
func (m *maker) members(p *sema.Package, u *sema.Unit, t sema.Type, static bool) *membership {
	for !static { // the members of &T are those of T
		ptr, ok := t.(*sema.Pointer)
		if !ok || m.world.Apart(p, ptr.Elem) {
			break
		}
		t = ptr.Elem
	}
	gather := func() any {
		all := m.world.Members
		if static {
			all = m.world.Statics
		}
		var declared, provided, methods []sema.Member
		for _, x := range all(p, u, t) {
			o := x.Obj
			switch {
			case x.Name == "":
			case o == nil:
				provided = append(provided, x)
			case !u.Sees(m.world, p, t, o):
			case static && o.Kind == sema.MethodObj:
				methods = append(methods, x)
			default:
				declared = append(declared, x)
			}
		}
		return &membership{m.memberShelf(declared), m.memberShelf(provided), m.memberShelf(methods)}
	}
	key, ok := sema.KeyOf(t)
	if !ok {
		return gather().(*membership)
	}
	return m.world.Keep(membersKey{p, key, static}, gather).(*membership)
}

// rare returns the fields that only one of the types of a sum type has.
func (m *maker) rare(p *sema.Package, u *sema.Unit, t sema.Type) *shelf {
	type rareKey struct {
		p   *sema.Package
		typ string
	}
	gather := func() any { return m.memberShelf(m.world.Rare(p, u, t)) }
	key, ok := sema.KeyOf(t)
	if !ok {
		return gather().(*shelf)
	}
	return m.world.Keep(rareKey{p, key}, gather).(*shelf)
}

func (m *maker) memberShelf(ms []sema.Member) *shelf {
	slices.SortStableFunc(ms, func(a, b sema.Member) int { return strings.Compare(a.Name, b.Name) })
	names, objs := make([]string, len(ms)), make([]*sema.Object, len(ms))
	for i, x := range ms {
		names[i], objs[i] = x.Name, x.Obj
	}
	return newShelf(newList(names, objs), func(i int) *Item { return m.member(&ms[i]) })
}

// query is what is typed of a name, in the forms that the search wants.
type query struct {
	prefix, lower, word string
	set                 uint64
}

func newQuery(typed string) query {
	lower := strings.ToLower(typed)
	return query{typed, lower, "_" + lower, characters(lower)}
}

// scores is how many there are, see fits.
const scores = 5

// fits scores how well a name matches what is typed, lower being better. lower is the
// name in lower case.
func (q *query) fits(name, lower string) (score int, ok bool) {
	if strings.HasPrefix(name, q.prefix) {
		return 0, name != ""
	}
	if strings.HasPrefix(lower, q.lower) {
		return 1, true
	}
	if i := strings.Index(lower, q.lower); i > 0 {
		if strings.Contains(lower[i-1:], q.word) {
			return 2, true
		} else if len(q.lower) > 1 {
			return 3, true
		}
	}
	if name == "" || q.lower[0] != lower[0] {
		return 0, false
	}
	i := 0
	for j := 0; j < len(lower) && i < len(q.lower); j++ {
		if lower[j] == q.lower[i] {
			i++
		}
	}
	return 4, i == len(q.lower)
}

// match is fits for a name of which nothing is kept.
func (q *query) match(name string) (score int, ok bool) {
	if strings.HasPrefix(name, q.prefix) {
		return 0, name != ""
	}
	var space [64]byte // most names fit in it, and need nothing else
	if len(name) > len(space) {
		return q.fits(name, strings.ToLower(name))
	}
	for i := range len(name) {
		c := name[i]
		if c >= utf8.RuneSelf {
			return q.fits(name, strings.ToLower(name))
		} else if c >= 'A' && c <= 'Z' {
			c += 'a' - 'A'
		}
		space[i] = c
	}
	return q.fits(name, unsafe.String(&space[0], len(name)))
}

// source is a shelf that an answer takes items from.
type source struct {
	*shelf
	rank  int                     // those with a lower one are listed first
	keep  func(*sema.Object) bool // which of them; nil for all
	edits []Edit                  // what comes with each of its items
	swap  func(*Item) *Item       // gives the one to show in place of each; nil for itself
}

// loose is an item that belongs to a place, such as a local. It fits what is typed.
type loose struct {
	Choice
	rank, score int
}

// hit is a name that fits what is typed.
type hit struct {
	name string
	from *source // nil for a loose item
	i    int
}

// plenty is more than an answer can need of one shelf: maxItems different items, of
// which a package and the one it is layered on have at most four with the same name.
const plenty = 4*maxItems + 4

// search finds what fits, in alphabetical order for each score.
func (s *source) search(q *query, found *[scores][]hit) {
	enough := len(found[0]) + plenty
	for i, set := range s.sets {
		if q.set&^set != 0 {
			continue
		}
		score, ok := q.fits(s.names[i], s.lower[i])
		if !ok || s.keep != nil && !s.keep(s.objs[i]) {
			continue
		}
		found[score] = append(found[score], hit{s.names[i], s, i})
		if len(found[0]) == enough {
			return // nothing with another score will be shown
		}
	}
}

// tray is an answer being filled.
type tray struct {
	*Completion
	loose []loose
	// slots finds the items by the name they have: 0 for none, or one more than the
	// index of an item.
	slots [256]uint8
}

var seed = maphash.MakeSeed()

// fits reports whether what has a rank gives what is expected at the place.
func fits(rank int) bool { return toWrite <= rank && rank <= oneOfMany }

// take adds items to the answer, each of them once. It is false when there is no room for them.
func (t *tray) take(hits []hit) bool {
next:
	for _, h := range hits {
		var it Choice
		fit := false
		if h.from == nil {
			it, fit = t.loose[h.i].Choice, fits(t.loose[h.i].rank)
		} else {
			it, fit = Choice{h.from.item(h.i), h.from.edits}, fits(h.from.rank)
			if h.from.swap != nil {
				it.Item = h.from.swap(it.Item)
			}
		}
		at := uint8(maphash.String(seed, h.name))
		for ; t.slots[at] != 0; at++ {
			if old := t.Items[t.slots[at]-1]; old.Label == it.Label && old.Kind == it.Kind && old.Detail == it.Detail {
				continue next
			}
		}
		if len(t.Items) == maxItems {
			t.Partial = true
			return false
		}
		if fit {
			t.fit[len(t.Items)/64] |= 1 << (len(t.Items) % 64)
		}
		t.Items = append(t.Items, it)
		t.slots[at] = uint8(len(t.Items))
	}
	return true
}

// collect chooses the items of an answer among all that can come at a place: by score,
// then by rank, then by name.
func collect(q *query, sources []source, looses []loose) *Completion {
	t := &tray{Completion: &Completion{Items: make([]Choice, 0, maxItems)}, loose: looses}
	slices.SortStableFunc(sources, func(a, b source) int { return cmp.Compare(a.rank, b.rank) })
	slices.SortStableFunc(looses, func(a, b loose) int {
		return cmp.Or(cmp.Compare(a.rank, b.rank), strings.Compare(a.Label, b.Label))
	})
	var room [scores][32]hit
	var found [scores][]hit
	for s := range found {
		found[s] = room[s][:0]
	}
	next := 0 // among the loose ones
	for len(sources) > 0 || next < len(looses) {
		rank := math.MaxInt
		if len(sources) > 0 {
			rank = sources[0].rank
		}
		if next < len(looses) {
			rank = min(rank, looses[next].rank)
		}
		var begin [scores]int
		for s := range found {
			begin[s] = len(found[s])
		}
		lists := 0
		for ; len(sources) > 0 && sources[0].rank == rank; sources = sources[1:] {
			sources[0].search(q, &found)
			lists++
		}
		if next < len(looses) && looses[next].rank == rank {
			lists++
		}
		for ; next < len(looses) && looses[next].rank == rank; next++ {
			s := looses[next].score
			found[s] = append(found[s], hit{looses[next].Label, nil, next})
		}
		if lists > 1 {
			for s := range found {
				slices.SortStableFunc(found[s][begin[s]:], func(a, b hit) int { return strings.Compare(a.name, b.name) })
			}
		}
		if !t.take(found[0][begin[0]:]) {
			return t.Completion
		}
	}
	for _, hits := range found[1:] {
		if !t.take(hits) {
			break
		}
	}
	return t.Completion
}
