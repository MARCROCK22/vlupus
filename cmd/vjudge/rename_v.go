package main

import (
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"hash/fnv"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/MARCROCK22/vlupus/internal/cache"
	"github.com/MARCROCK22/vlupus/internal/project"
)

// swap is a place where a new name goes.
type swap struct {
	at, to int32
	x      *symbol
	doubt  bool // the server only tells to look there
}

// built is something that V checks at once.
type built struct {
	flags string
	of    []string // relative to the root
}

func (p built) String() string {
	return strings.TrimSpace(p.flags + " " + strings.Join(p.of[:min(3, len(p.of))], " "))
}

// newNames has V check the programs of the files with every new name in them.
type newNames struct {
	*renames
	changes map[string][]swap // by file, relative to the root
	pages   []string          // those of the files that are not V code, as the templates
	named   map[string]*symbol
	mu      sync.Mutex
	broken  []broken  // what V does not take
	tests   []string  // those that V accepts with the new names
	until   time.Time // when to stop looking for what breaks a program
}

// broken is a symbol whose changes are not all right.
type broken struct {
	x    *symbol
	left omitted
}

// omitted is what is left out of the changes of a symbol.
type omitted int8

const (
	untouched omitted = iota
	doubts            // those where the server only tells to look
	all
)

// tree is a copy of the code of V, where a worker writes the new names.
type tree struct {
	*newNames
	dir  string
	have map[string]uint64 // which changes each file has
	news int               // how many of the broken ones it knows
	left map[*symbol]omitted
	// same has what others change with, by its old name, while a test with that name in a
	// text is looked into, and texts where to write the new one, by file.
	same  map[string]*symbol
	texts map[string][]swap
}

// searching is how long it looks for what breaks programs, and then for what breaks tests.
const searching = 20 * time.Minute

// prepare finds the changes that each file gets.
func (j *renames) prepare() *newNames {
	t := &newNames{renames: j, changes: map[string][]swap{}, named: map[string]*symbol{}, until: time.Now().Add(searching)}
	for _, x := range merge(j.leaders()) {
		if x.name != "" && len(x.name) > 1 {
			t.named[x.name] = x
		}
		for i, list := range []points{x.edits, x.doubts} {
			for _, p := range list {
				rel := j.c.rel(j.path(p))
				t.changes[rel] = append(t.changes[rel], swap{int32(p.at()), int32(p.at() + len(j.written(p))), x, i == 1})
			}
		}
	}
	for rel, list := range t.changes {
		slices.SortFunc(list, func(a, b swap) int { return int(a.at - b.at) })
		last := swap{to: -1}
		t.changes[rel] = slices.DeleteFunc(list, func(ch swap) bool {
			twice := ch.at < last.to
			if twice && ch.x != last.x {
				j.r.bad("name that two renames change", j.place(j.point(filepath.Join(j.c.root, rel), int(ch.at))), "that of `%s` in %s and that of `%s` in %s", last.x.obj.Name, j.place(last.x.at), ch.x.obj.Name, j.place(ch.x.at))
			}
			last = ch
			return twice
		})
	}
	for rel := range t.changes {
		if !cache.IsSource(rel) {
			t.pages = append(t.pages, rel)
		}
	}
	return t
}

func (j *renames) compile() error {
	t := j.prepare()
	folders := map[string][]string{}
	for _, f := range j.c.files {
		if rel := j.c.rel(f); !dotted(rel) {
			folders[filepath.Dir(rel)] = append(folders[filepath.Dir(rel)], rel)
		}
	}
	work := make(chan string)
	fail := make(chan error, runtime.NumCPU())
	var wg sync.WaitGroup
	var trees []*tree
	for i := range runtime.NumCPU() {
		w := &tree{newNames: t, dir: fmt.Sprint(j.c.root, "-", i), have: map[string]uint64{}, left: map[*symbol]omitted{}}
		if err := w.plant(); err != nil {
			return err
		}
		trees = append(trees, w)
		wg.Go(func() {
			for dir := range work {
				if err := w.folder(dir, folders[dir]); err != nil {
					fail <- err
					return
				}
			}
		})
	}
	// The biggest first, for none to be left alone at the end.
	order := slices.SortedFunc(maps.Keys(folders), func(a, b string) int { return len(folders[b]) - len(folders[a]) })
	for _, dir := range order {
		select {
		case work <- dir:
		case err := <-fail:
			return err
		}
	}
	close(work)
	wg.Wait()
	select {
	case err := <-fail:
		return err
	default:
	}
	j.lap("the checks of V")
	defer j.lap("the tests")
	return t.run(trees)
}

// leaders returns, of the declarations that change together, the first one of each group.
func (j *renames) leaders() (list []*symbol) {
	seen := map[uint64]bool{}
	for _, x := range slices.SortedFunc(maps.Values(j.all), func(a, b *symbol) int { return int(a.at - b.at) }) {
		h := fnv.New64a()
		for _, p := range x.edits {
			h.Write(binary.LittleEndian.AppendUint64(nil, uint64(p)))
		}
		if x.why == nil && len(x.edits) > 0 && !seen[h.Sum64()] {
			seen[h.Sum64()] = true
			list = append(list, x)
		}
	}
	return list
}

// merge joins the declarations with a place in common where the server tells to look, as
// the variables of two functions that use one template. They have the same name there, and
// go on having it.
func merge(list []*symbol) []*symbol {
	into := map[*symbol]*symbol{}
	first := func(x *symbol) *symbol {
		for into[x] != nil {
			x = into[x]
		}
		return x
	}
	at := map[point]*symbol{}
	for _, x := range list {
		for _, p := range x.doubts {
			if at[p] == nil {
				at[p] = x
			}
		}
	}
	for _, x := range list {
		for _, p := range slices.Concat(x.doubts, x.edits) {
			if y := at[p]; y != nil && first(y) != first(x) {
				into[first(x)] = first(y)
			}
		}
	}
	for _, x := range list {
		if y := first(x); y != x {
			y.edits = append(slices.Clip(y.edits), x.edits...)
			y.doubts = append(slices.Clip(y.doubts), x.doubts...)
		}
	}
	list = slices.DeleteFunc(list, func(x *symbol) bool { return into[x] != nil })
	for _, x := range list {
		slices.Sort(x.edits)
		slices.Sort(x.doubts)
		x.edits, x.doubts = slices.Compact(x.edits), slices.Compact(x.doubts)
		x.doubts = slices.DeleteFunc(x.doubts, x.edits.has)
	}
	return list
}

// copy makes the tree, whose files are those of the original until they change.
func (t *tree) copy() error {
	if out, err := exec.Command("cp", "-al", t.c.root, t.dir).CombinedOutput(); err != nil {
		return fmt.Errorf("cp: %v: %s", err, out)
	}
	return nil
}

// plant makes a tree with the new names, and makes sure that V reads it: it has to notice
// something wrong there.
func (t *tree) plant() error {
	if err := t.copy(); err != nil {
		return err
	}
	const file = "vlib/strings/builder.c.v"
	p := built{"-shared", []string{"vlib/strings"}}
	if ok, out, _ := t.check(t.dir, p); !ok {
		return fmt.Errorf("V does not take its own code: %s", out)
	}
	if err := t.write(file, "module strings\n\nfn broken() int {\n\treturn nothing\n}\n"); err != nil {
		return err
	}
	if ok, _, _ := t.check(t.dir, p); ok {
		return errors.New("V does not read the copy of its code")
	}
	t.have[file] = 1 // to be written again
	return t.set(append(t.changed(), file), t.sound)
}

// changed lists the files with new names.
func (t *newNames) changed() []string { return slices.Collect(maps.Keys(t.changes)) }

// sound chooses all the changes but those that V does not take.
func (t *tree) sound(ch swap) bool {
	left := t.left[ch.x]
	return left == untouched || left == doubts && !ch.doubt
}

// learn gives their old names back to the symbols that others have found out about.
func (t *tree) learn() error {
	t.mu.Lock()
	news := t.broken[t.news:]
	t.mu.Unlock()
	t.news += len(news)
	files := map[string]bool{}
	for _, b := range news {
		t.left[b.x] = b.left
		for _, p := range slices.Concat(b.x.edits, b.x.doubts) {
			files[t.c.rel(t.path(p))] = true
		}
	}
	return t.set(slices.Collect(maps.Keys(files)), t.sound)
}

func (t *tree) write(rel, text string) error {
	path := filepath.Join(t.dir, rel)
	if err := os.Remove(path); err != nil { // it is also the file of the original
		return err
	}
	return os.WriteFile(path, []byte(text), 0o644)
}

// set gives some files the changes that a function chooses.
func (t *tree) set(files []string, on func(swap) bool) error {
	for _, rel := range files {
		var b strings.Builder
		h := fnv.New64a()
		src, at, some := "", int32(0), false
		list := t.changes[rel]
		if texts := t.texts[rel]; len(texts) > 0 {
			list = slices.SortedFunc(slices.Values(slices.Concat(list, texts)), func(a, b swap) int { return int(a.at - b.at) })
		}
		for _, ch := range list {
			if !on(ch) || ch.at < at {
				continue
			}
			if !some {
				src, some = t.s.File(filepath.Join(t.c.root, rel)).Text(), true
			}
			name := t.new(ch.x)
			if was := src[ch.at:ch.to]; was != ch.x.obj.Name && was == table(ch.x) {
				name = strings.ToLower(name)
			}
			h.Write(binary.LittleEndian.AppendUint32([]byte(name), uint32(ch.at)))
			b.WriteString(src[at:ch.at])
			b.WriteString(name)
			at = ch.to
		}
		key := uint64(0)
		if some {
			key = h.Sum64()
		}
		if t.have[rel] == key {
			continue
		}
		if !some {
			f := t.s.File(filepath.Join(t.c.root, rel))
			if f == nil {
				continue
			}
			src = f.Text()
		}
		b.WriteString(src[at:])
		if err := t.write(rel, b.String()); err != nil {
			return err
		}
		t.have[rel] = key
	}
	return nil
}

// V leaves the programs with these flags to other compilers, which it builds with all the
// optimizations. That takes longer than all the rest, so the judge builds them.
var (
	ofOwnership = regexp.MustCompile(`-(d )?ownership\b|-autofree\b`)
	ofBackend   = regexp.MustCompile(`-b (wasm|fastc|native|arm64|amd64|x64|eval)\b`)
)

// vFor returns the name of the compiler for a program. V builds itself with the usual one.
func vFor(p built) string {
	switch {
	case p.of[0] == "cmd/v":
	case ofOwnership.MatchString(p.flags):
		return "v_owner"
	case ofBackend.MatchString(p.flags):
		return "v_full"
	}
	return "v"
}

// buildVs builds the other compilers, for the copies of the code to have them too, and the
// tool of V that runs the tests, which has to be of the usual one.
func (j *renames) buildVs() error {
	for name, flags := range map[string]string{
		"v_owner": "-d ownership -gc none -prealloc -nocache cmd/v",
		"v_full":  "-all-backends -gc none -prealloc -nocache cmd/v",
		"v_test":  "cmd/tools/vtest.v",
	} {
		cmd := exec.Command(filepath.Join(j.c.root, "v"), append([]string{"-o", name}, strings.Fields(flags)...)...)
		cmd.Dir = j.c.root
		if out, err := cmd.CombinedOutput(); err != nil {
			return fmt.Errorf("V does not build %s: %w: %s", name, err, whyFailed(string(out)))
		}
	}
	return nil
}

// check asks V about a program, and which files it has.
func (t *tree) check(root string, p built) (ok bool, out string, files []string) {
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	list := t.dir + ".files"
	os.Remove(list)
	args := append(strings.Fields(p.flags), "-enable-globals", "-check", "-dump-files", list)
	cmd := exec.CommandContext(ctx, filepath.Join(root, vFor(p)), append(args, p.of...)...)
	cmd.Dir = root
	cmd.Env = append(os.Environ(), "VMODULES="+t.dir+".modules", "VTMP="+t.dir+".tmp")
	b, err := cmd.CombinedOutput()
	text, _ := os.ReadFile(list)
	for path := range strings.Lines(string(text)) {
		if rel, err := filepath.Rel(root, strings.TrimSpace(path)); err == nil && !strings.HasPrefix(rel, "..") {
			files = append(files, filepath.ToSlash(rel))
		}
	}
	out = colors.ReplaceAllString(string(b), "")
	if ctx.Err() != nil {
		out += "\nerror: it takes longer than two minutes\n"
	}
	return err == nil, out, files
}

var (
	colors  = regexp.MustCompile("\x1b\\[[0-9;]*m")
	newOnes = regexp.MustCompile(`(test_z|\b[zZ])q[0-9a-z]+`)
)

// platform tells how V has to be called to build a file.
func (j *renames) platform(name string) string {
	own := j.s.Config.Target
	t := own.For(name)
	var flags []string
	if t.Backend != "" {
		flags = append(flags, "-b "+t.Backend)
	}
	if t.OS != own.OS {
		flags = append(flags, "-os "+t.OS)
	}
	if t.Arch != own.Arch {
		flags = append(flags, "-arch "+t.Arch)
	}
	switch {
	case t.Define == "vgc" || strings.HasPrefix(t.Define, "gcboehm"): // V does not take them by themselves
		flags = append(flags, "-gc "+strings.TrimSuffix(strings.TrimPrefix(t.Define, "gc"), "_opt"))
	case t.Define == "is_coroutine":
		flags = append(flags, "-use-coroutines")
	case t.Define == "race" || t.Define == "freestanding":
		flags = append(flags, "-"+t.Define)
	case t.Define != "":
		flags = append(flags, "-d "+t.Define)
	}
	return strings.Join(flags, " ")
}

// flags tells how V has to be called for a file, which may be a test that says it.
func (j *renames) flags(rel string) string {
	asked := vflags(j.s.File(filepath.Join(j.c.root, rel)).Text())
	return strings.TrimSpace(j.platform(filepath.Base(rel)) + " " + strings.Join(asked, " "))
}

// programs lists what V can check in a folder.
func (j *renames) programs(dir string, files []string) (out []built) {
	tests := map[string][]string{}
	modules := map[string]bool{}
	for _, rel := range files {
		f := j.s.File(filepath.Join(j.c.root, rel))
		name, flags := filepath.Base(rel), j.flags(rel)
		switch u := f.Unit(); {
		case project.IsTest(name):
			tests[flags] = append(tests[flags], rel)
		case u.Program || filepath.Ext(name) == ".vsh":
			out = append(out, built{flags, []string{rel}})
		default:
			modules[flags] = true
		}
	}
	for _, flags := range slices.Sorted(maps.Keys(modules)) {
		if dir == "vlib/builtin" { // which every program has already
			out = append(out, built{flags, []string{"examples/hello_world.v"}})
		}
		if strings.Contains(flags, "-use-coroutines") { // V only takes it for a whole program
			out = append(out, built{flags, []string{"examples/coroutines/simple_coroutines.v"}})
			continue
		}
		out = append(out, built{strings.TrimSpace(flags + " -shared"), []string{dir}})
	}
	for _, flags := range slices.Sorted(maps.Keys(tests)) {
		for list := range slices.Chunk(tests[flags], 16) {
			out = append(out, built{flags, list})
		}
	}
	return out
}

// hosts lists programs that V builds with the files of a folder that nothing imports.
func hosts(dir string) (out []built) {
	of, flags := "examples/hello_world.v", []string(nil)
	system, bare := strings.CutSuffix(filepath.Base(dir), "_bare")
	switch {
	case bare:
		flags = []string{"-freestanding -d vlibc -os " + system, "-d vlibc -os " + system}
	case dir == "vlib/v/preludes":
		flags = []string{"-profile out", "-live", "-sharedlive", "-trace-calls"}
	case dir == "vlib/v/gen/fastc":
		of, flags = "vlib/v/gen/fastc/arm64_test.v", []string{"-d arm64", "-d v3_no_parallel"}
	case dir == "vlib/v/types":
		of, flags = "cmd/v", []string{"-d ownership"}
	}
	for _, f := range flags {
		out = append(out, built{f, []string{of}})
	}
	return out
}

// folder has V check all that is in a folder.
func (t *tree) folder(dir string, files []string) error {
	taken := map[string]bool{}
	why := map[string]string{}
	todo := append(hosts(dir), t.programs(dir, files)...)
	alone := false
	for i := 0; ; i++ {
		if i == len(todo) {
			if alone {
				break
			}
			alone = true
			for _, rel := range files { // those that no program of the folder has
				if !taken[rel] && why[rel] == "" && !project.IsTest(filepath.Base(rel)) {
					todo = append(todo, built{strings.TrimSpace(t.platform(filepath.Base(rel)) + " -shared"), []string{rel}})
				}
			}
			if i == len(todo) {
				break
			}
		}
		p := todo[i]
		if alone && taken[p.of[0]] {
			continue
		}
		ok, list, reason, err := t.accepts(p)
		if err != nil {
			return err
		}
		for _, rel := range list {
			taken[rel] = taken[rel] || ok
		}
		if !ok && len(p.of) > 1 {
			for _, rel := range p.of {
				todo = slices.Insert(todo, i+1, built{p.flags, []string{rel}})
			}
		} else if !ok && why[p.of[0]] == "" {
			why[p.of[0]] = reason
		}
	}
	for _, rel := range files {
		n := 0
		for _, ch := range t.changes[rel] {
			if t.sound(ch) {
				n++
			}
		}
		if taken[rel] {
			t.r.ok("new names in files that V accepts", n)
			t.r.ok("files that V accepts with the new names", 1)
			if project.IsTest(filepath.Base(rel)) {
				t.mu.Lock()
				t.tests = append(t.tests, rel)
				t.mu.Unlock()
			}
		} else {
			reason := why[rel]
			switch {
			case reason != "":
			case strings.HasSuffix(rel, "_test.js.v"):
				reason = "V leaves out the tests for JavaScript"
			default:
				reason = "no program has the file"
			}
			t.r.skip("new names in files that V does not take as they are: "+reason, n, rel)
		}
	}
	return nil
}

// accepts reports whether V takes a program with the new names, and what files it has. If
// it does not, the reason is what V says about the program as it was.
func (t *tree) accepts(p built) (ok bool, files []string, reason string, err error) {
	if err := t.learn(); err != nil {
		return false, nil, "", err
	}
	ok, out, files := t.check(t.dir, p)
	if ok {
		t.r.ok("programs that V accepts with the new names", 1)
		return true, files, "", nil
	}
	was, before, files := t.check(t.c.root, p)
	if !was {
		return false, nil, firstError(before), nil
	}
	ok, err = t.blame(p, files, out)
	return ok, files, "", err
}

func firstError(out string) string {
	for line := range strings.Lines(out) {
		if _, msg, ok := strings.Cut(line, "error: "); ok {
			return general(strings.TrimSpace(msg))
		}
	}
	if out = strings.TrimSpace(out); out == "" {
		return "it fails without an error"
	}
	line, _, _ := strings.Cut(out, "\n")
	return general(line)
}

// blame looks for the new names that make V refuse a program, until it takes the others.
func (t *tree) blame(p built, files []string, out string) (ok bool, err error) {
	files = append(files, t.pages...)
	why := out // what V said the last time that it did not take them
	try := func(on func(swap) bool) bool {
		if err == nil {
			err = t.set(files, on)
		}
		if ok, out, _ = t.check(t.dir, p); !ok {
			why = out
		}
		return ok
	}
	alone := func(x *symbol, left omitted) bool {
		return try(func(ch swap) bool { return ch.x == x && (left == untouched || !ch.doubt) })
	}
	for err == nil {
		if time.Now().After(t.until) {
			t.r.bad("program that nobody looked into", p.of[0]+":1:1", "%s: %s", p, firstError(out))
			return false, t.set(files, t.sound)
		}
		var found []*symbol
		seen := map[*symbol]bool{}
		for _, name := range newOnes.FindAllString(out, -1) {
			if x := t.named[name]; x != nil && !seen[x] && len(seen) < 40 {
				seen[x] = true
			}
		}
		said := map[*symbol]string{}
		for x := range seen {
			if !alone(x, t.left[x]) {
				found, said[x] = append(found, x), out
			}
		}
		if len(found) == 0 {
			x := t.search(files, t.sound, try)
			if x == nil {
				t.r.bad("program that fails with no name to blame", p.of[0]+":1:1", "%s: %s", p, firstError(out))
				return false, err
			}
			alone(x, t.left[x]) // or it only breaks with others
			found, said[x] = append(found, x), why
		}
		for _, x := range found {
			b := broken{x, all}
			if t.left[x] == untouched && len(x.doubts) > 0 && alone(x, doubts) {
				b.left = doubts
			}
			switch {
			case !t.breaks(b.x, b.left):
			case b.left == all && t.told(x, said[x]):
				t.r.ok("renames with an error where the server tells to look", 1)
			case b.left == doubts:
				t.r.ok("renames that V accepts without a change where the server tells to look", 1)
			default:
				t.r.bad("V does not take a new name for a "+kindNames[x.obj.Kind], t.place(x.at), "`%s`, now %s, in %s: %s", x.obj.Name, x.name, p, firstLine(said[x]))
			}
		}
		if err == nil {
			err = t.learn()
		}
		if try(t.sound) {
			t.r.ok("programs that V accepts without some of the new names", 1)
			return true, err
		}
	}
	return false, err
}

// told reports whether an error is in a line where the server tells to look, for something
// else may have to change there too.
func (t *tree) told(x *symbol, out string) bool {
	line := func(place string) string { return place[:max(0, strings.LastIndexByte(place, ':'))] }
	place, _, _ := strings.Cut(firstLine(out), ": error: ")
	at := line(strings.TrimPrefix(place, t.dir+"/"))
	return slices.ContainsFunc(x.doubts, func(p point) bool { return line(t.place(p)) == at })
}

// firstLine returns the error with its place, or the beginning of what there is.
func firstLine(out string) string {
	for line := range strings.Lines(out) {
		if strings.Contains(line, "error: ") {
			return strings.TrimSpace(line)
		}
	}
	return out[:min(200, len(out))]
}

// search finds by halves, among some changes, a name that makes a program fail.
func (t *tree) search(files []string, among func(swap) bool, try func(func(swap) bool) bool) *symbol {
	var all []*symbol
	seen := map[*symbol]bool{}
	for _, rel := range files {
		for _, ch := range t.changes[rel] {
			if x := t.first(ch.x); among(ch) && !seen[x] {
				seen[x] = true
				all = append(all, x)
			}
		}
	}
	first := func(n int) func(swap) bool {
		set := map[*symbol]bool{}
		for _, x := range all[:n] {
			set[x] = true
		}
		return func(ch swap) bool { return set[t.first(ch.x)] && among(ch) }
	}
	if try(first(len(all))) {
		return nil
	}
	low, high := 0, len(all) // V takes the first low and not the first high
	for high-low > 1 {
		if time.Now().After(t.until) {
			return nil
		}
		if mid := (low + high) / 2; try(first(mid)) {
			low = mid
		} else {
			high = mid
		}
	}
	return all[low]
}
