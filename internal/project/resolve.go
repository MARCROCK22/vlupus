package project

import (
	"cmp"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"time"
)

// FS is the view of the disk the resolver works on. The server overlays unsaved
// files on it.
type FS interface {
	ReadFile(path string) (string, bool)
	// List returns the names of the files of a directory, nil when it is missing.
	List(dir string) []string
	// Dirs returns the names of the directories in a directory, without links.
	Dirs(dir string) []string
	// Head returns what ReadHead says of a file, nothing when it is missing.
	Head(path string) Head
}

// Config is what an installation of V contributes to module lookup.
type Config struct {
	VRoot    string   // the directory that holds vlib, "" when V was not found
	VModules []string // where `v install` puts modules
	Target   Target
}

// Detect locates V. A root given explicitly wins, then the source code of V that
// one of the folders is in, $VROOT, $VEXE and the command in $VLS_V_COMMAND, which
// the V extension for VS Code sets, or `v`.
func Detect(vroot string, folders ...string) Config {
	c := Config{Target: Host()}
	try := func(dir string) bool {
		if c.VRoot == "" && dir != "" {
			if st, err := os.Stat(filepath.Join(dir, "vlib", "builtin")); err == nil && st.IsDir() {
				c.VRoot = OnDisk(dir)
			}
		}
		return c.VRoot != ""
	}
	if !try(vroot) && !try(checkout(folders)) && !try(os.Getenv("VROOT")) && !try(filepath.Dir(os.Getenv("VEXE"))) {
		if exe, err := exec.LookPath(cmp.Or(os.Getenv("VLS_V_COMMAND"), "v")); err == nil {
			if real, err := filepath.EvalSymlinks(exe); err == nil {
				exe = real
			}
			dir := filepath.Dir(exe)
			up := filepath.Dir(dir)
			_ = try(dir) || try(up) || try(filepath.Join(up, "lib")) || try(shimTarget(exe))
		}
	}
	if env := os.Getenv("VMODULES"); env != "" {
		for _, d := range filepath.SplitList(env) {
			c.VModules = append(c.VModules, OnDisk(d))
		}
	} else if home, err := os.UserHomeDir(); err == nil {
		c.VModules = []string{OnDisk(filepath.Join(home, ".vmodules"))}
	}
	return c
}

// checkout returns the copy of the source code of V that holds one of the folders.
// Its modules use each other, not those of the V that is installed.
func checkout(folders []string) string {
	for _, dir := range folders {
		for {
			if st, err := os.Stat(filepath.Join(dir, "cmd", "v", "v.v")); err == nil && !st.IsDir() {
				return dir
			}
			parent := filepath.Dir(dir)
			if parent == dir {
				break
			}
			dir = parent
		}
	}
	return ""
}

// shimTarget returns the directory of the program a `v.bat` launcher runs.
// `v symlink` creates one on Windows.
func shimTarget(path string) string {
	if ext := strings.ToLower(filepath.Ext(path)); ext != ".bat" && ext != ".cmd" {
		return ""
	}
	src, err := os.ReadFile(path)
	if err != nil {
		return ""
	}
	if m := regexp.MustCompile(`(?i)([a-z]:[^"%*?<>|\r\n]*v\.exe)`).FindSubmatch(src); m != nil {
		return filepath.Dir(string(m[1]))
	}
	return ""
}

// Clean gives a path the single spelling used as a key everywhere: absolute, with
// the system separator and an upper-case drive letter.
func Clean(path string) string {
	if abs, err := filepath.Abs(path); err == nil {
		path = abs
	}
	if len(path) > 1 && path[1] == ':' && path[0] >= 'a' && path[0] <= 'z' {
		path = string(path[0]-32) + path[1:]
	}
	return path
}

// OnDisk is Clean with the capitalization that the disk has. Windows and macOS find
// a file under any, and one known by two names would count twice.
func OnDisk(path string) string {
	path = Clean(path)
	switch runtime.GOOS {
	case "windows":
		if real, err := filepath.EvalSymlinks(path); err == nil && strings.EqualFold(real, path) {
			return Clean(real)
		}
	case "darwin":
	default:
		return path
	}
	parent, name := filepath.Dir(path), filepath.Base(path)
	if parent == path {
		return path
	}
	entries, _ := os.ReadDir(parent)
	if !slices.ContainsFunc(entries, func(e os.DirEntry) bool { return e.Name() == name }) {
		for _, e := range entries {
			if strings.EqualFold(e.Name(), name) {
				name = e.Name()
				break
			}
		}
	}
	return filepath.Join(OnDisk(parent), name)
}

// Real returns the place that the links in a path lead to, the junctions of Windows
// included.
func Real(path string) string {
	for range 40 {
		to := followed(path)
		if to == path {
			break
		}
		path = to
	}
	return path
}

// followed replaces the first link in a path by its target.
func followed(path string) string {
	for at := len(filepath.VolumeName(path)) + 1; at < len(path); at++ {
		end := strings.IndexByte(path[at:], filepath.Separator)
		if end < 0 {
			end = len(path) - at
		}
		link := path[:at+end]
		if to, err := os.Readlink(link); err == nil {
			if !filepath.IsAbs(to) {
				to = filepath.Join(filepath.Dir(link), to)
			}
			return Clean(filepath.Join(to, path[at+end:]))
		}
		at += end
	}
	return path
}

// Within reports whether path is dir or lies below it.
func Within(path, dir string) bool {
	return dir != "" && len(path) >= len(dir) && path[:len(dir)] == dir &&
		(len(path) == len(dir) || os.IsPathSeparator(path[len(dir)]) || os.IsPathSeparator(dir[len(dir)-1]))
}

// Manifest is the part of v.mod that affects lookup.
type Manifest struct {
	Name, BaseURL string
	Subdirs       []string // folders whose files belong to the module of the root
}

var (
	manifestField = regexp.MustCompile(`(?m)\b(name|base_url)\s*:\s*['"]([^'"]*)['"]`)
	subdirsField  = regexp.MustCompile(`(?m)^\s*subdirs\s*:\s*\[([^\]]*)\]`)
	quoted        = regexp.MustCompile(`'([^'\n]+)'|"([^"\n]+)"`)
)

func readManifest(fs FS, dir string) (m Manifest, ok bool) {
	src, ok := fs.ReadFile(filepath.Join(dir, "v.mod"))
	if !ok {
		return m, false
	}
	for _, f := range manifestField.FindAllStringSubmatch(src, -1) {
		if f[1] == "name" && m.Name == "" {
			m.Name = f[2]
		} else if f[1] == "base_url" && m.BaseURL == "" {
			m.BaseURL = f[2]
		}
	}
	if list := subdirsField.FindStringSubmatch(src); list != nil {
		for _, q := range quoted.FindAllStringSubmatch(list[1], -1) {
			m.Subdirs = append(m.Subdirs, q[1]+q[2])
		}
	}
	return m, true
}

// sourceRoot returns the directory of the sources of the module whose v.mod is in
// dir.
func (m Manifest) sourceRoot(fs FS, dir string) string {
	if m.BaseURL != "" {
		if src := filepath.Join(dir, m.BaseURL); len(fs.List(src)) > 0 || len(fs.Dirs(src)) > 0 {
			return src
		}
	}
	return dir
}

// Spread returns the directory that stands for the module that the files of dir
// belong to, and all the directories with files of that module. Both are dir alone
// unless the `subdirs` of a v.mod make one module of several folders.
func Spread(fs FS, dir string) (home string, dirs []string) {
	root := Root(fs, dir)
	if root == "" {
		return dir, []string{dir}
	}
	m, _ := readManifest(fs, root)
	if len(m.Subdirs) == 0 {
		return dir, []string{dir}
	}
	home = m.sourceRoot(fs, root)
	dirs = []string{home}
	seen := map[string]bool{home: true}
	var add func(d string)
	add = func(d string) {
		if seen[d] || slices.Contains(fs.List(d), "v.mod") {
			return
		}
		seen[d] = true
		dirs = append(dirs, d)
		for _, n := range fs.Dirs(d) {
			add(filepath.Join(d, n))
		}
	}
	for _, sub := range m.Subdirs {
		add(filepath.Join(home, filepath.FromSlash(sub)))
	}
	if !seen[dir] {
		return dir, []string{dir}
	}
	return home, dirs
}

// Root returns the nearest directory at or above dir that holds a v.mod, or "".
func Root(fs FS, dir string) string {
	for {
		if slices.Contains(fs.List(dir), "v.mod") {
			return dir
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return ""
		}
		dir = parent
	}
}

// Top reports whether dir is right inside the folder where the modules of its v.mod are.
func Top(fs FS, dir string) bool {
	root := Root(fs, dir)
	if root == "" || root == dir {
		return false
	}
	m, _ := readManifest(fs, root)
	return m.sourceRoot(fs, root) == filepath.Dir(dir)
}

// Resolver finds the directories of imported modules.
type Resolver struct {
	Config
	FS FS
}

// Resolve returns the directory of the module that a file in importerDir gets
// from `import mod`, or "" when there is none.
func (r *Resolver) Resolve(importerDir, mod string) string {
	inVlib := r.VRoot != "" && Within(importerDir, filepath.Join(r.VRoot, "vlib"))
	root := ""
	if !inVlib {
		root = Root(r.FS, importerDir)
	}
	for _, p := range []string{root, importerDir} {
		if p == "" {
			continue
		}
		if dir := r.probe(p, mod); dir != "" {
			return dir
		}
	}
	// A module may import a standard one that has its own short name, and a folder
	// of examples named `gg` must not hide the module gg.
	if root != "" && importerDir != root || inVlib && r.onlyTests(filepath.Dir(importerDir)) {
		if dir := r.probe(filepath.Dir(importerDir), mod); dir != "" && dir != importerDir && !r.onlyPrograms(dir) {
			return dir
		}
	}
	var global []string
	if r.VRoot != "" {
		global = append(global, filepath.Join(r.VRoot, "vlib"))
	}
	for _, p := range append(global, r.VModules...) {
		if dir := r.probe(p, mod); dir != "" {
			return dir
		}
	}
	// A project checked out next to this one.
	for dir := importerDir; ; {
		if found := r.probe(dir, mod); found != "" && (found == importerDir || !r.onlyPrograms(found)) {
			return found
		}
		names := r.FS.List(dir)
		parent := filepath.Dir(dir)
		if parent == dir || slices.Contains(names, ".v.mod.stop") {
			break
		}
		dir = parent
	}
	// Layouts that older versions of V searched. Finding the module there is more
	// useful than an error on a project that builds with them.
	if root != "" {
		for _, sub := range []string{"modules", "src", filepath.Join("src", "modules")} {
			if dir := r.probe(filepath.Join(root, sub), mod); dir != "" && dir != importerDir {
				return dir
			}
		}
	}
	// A program may lie in the folder of a module that it uses.
	var names []string
	for _, n := range r.Target.Sources(r.FS.List(importerDir)) {
		names = append(names, r.FS.Head(filepath.Join(importerDir, n)).Module)
	}
	if mod != "" && ModuleOf(importerDir, names) == mod {
		return importerDir
	}
	return ""
}

// ModuleOf picks the module that a directory holds, given those that its files say they
// are of. Stray files of another one do not count.
func ModuleOf(dir string, names []string) string {
	base := filepath.Base(dir)
	count := map[string]int{}
	best := ""
	for _, name := range names {
		if name == base {
			return base
		}
		count[name]++
		if best == "" || count[name] > count[best] {
			best = name
		}
	}
	return best
}

var aliasAttr = regexp.MustCompile(`@\[\s*alias\s*:\s*['"]([^'"]+)['"]`)

// probe looks for mod below one search directory.
func (r *Resolver) probe(base, mod string) string {
	dir := filepath.Join(base, strings.ReplaceAll(mod, ".", string(filepath.Separator)))
	names := r.FS.List(dir)
	if slices.Contains(names, "alias.v") {
		if src, ok := r.FS.ReadFile(filepath.Join(dir, "alias.v")); ok {
			if m := aliasAttr.FindStringSubmatch(src); m != nil {
				to := strings.ReplaceAll(m[1], "@VMODROOT", Root(r.FS, dir))
				if !filepath.IsAbs(to) {
					to = filepath.Join(dir, to)
				}
				return Clean(to)
			}
		}
	}
	if slices.Contains(names, "v.mod") {
		m, _ := readManifest(r.FS, dir)
		if src := m.sourceRoot(r.FS, dir); r.hasSources(src) {
			return src
		}
	}
	if r.Target.Builds(names) {
		return dir
	}
	// Submodules of a module whose sources live under its base_url.
	for i := strings.LastIndexByte(mod, '.'); i > 0; i = strings.LastIndexByte(mod[:i], '.') {
		top := filepath.Join(base, strings.ReplaceAll(mod[:i], ".", string(filepath.Separator)))
		if m, ok := readManifest(r.FS, top); ok && m.BaseURL != "" {
			sub := filepath.Join(top, m.BaseURL, strings.ReplaceAll(mod[i+1:], ".", string(filepath.Separator)))
			if r.hasSources(sub) {
				return sub
			}
		}
	}
	return ""
}

// Head is what the beginning of a source says of its module.
type Head struct {
	Module string // the name in the module clause, "" if there is none
	Gone   bool   // V refuses to import it: see Patience
}

// Patience is how many days V only warns about what has a deprecated_after, from that day on.
const Patience = 180

// ReadHead reads the module clause of a source, which is on the first line that begins like one,
// and its attributes.
func ReadHead(src string) Head {
	name, at := clause(src)
	return Head{name, gone(src[:at])}
}

func gone(before string) bool {
	if !strings.Contains(before, "deprecated_after") {
		return false
	}
	deprecated, over := false, false
	for line := range strings.Lines(before) {
		list, _ := strings.CutPrefix(line, "@[")
		if list == line {
			continue
		}
		for attr := range strings.SplitSeq(strings.TrimRight(list, "] \t\r\n"), ";") {
			name, value, _ := strings.Cut(attr, ":")
			switch strings.TrimSpace(name) {
			case "deprecated":
				deprecated = true
			case "deprecated_after":
				day := strings.Trim(value, ` '"`)
				over = day != "" && day <= time.Now().AddDate(0, 0, -Patience).Format(time.DateOnly)
			}
		}
	}
	return deprecated && over
}

// clause returns the name in the module clause of a source and where the clause is.
func clause(src string) (string, int) {
	const word = "module"
	for at := 0; ; at += len(word) {
		i := strings.Index(src[at:], word)
		if i < 0 {
			return "", 0
		}
		at += i
		if before := strings.TrimRight(src[:at], " \t\r\f"); before != "" && before[len(before)-1] != '\n' || inComment(before) {
			continue
		}
		rest := src[at+len(word):]
		name := strings.TrimLeft(rest, " \t\r\f\n")
		if len(name) == len(rest) || name == "" || name[0] >= '0' && name[0] <= '9' {
			continue
		}
		end := 0
		for end < len(name) && isWord(name[end]) {
			end++
		}
		if end > 0 {
			return name[:end], at
		}
	}
}

// inComment reports whether a source that begins like that is inside of a block comment.
func inComment(before string) bool {
	open := strings.LastIndex(before, "/*")
	return open >= 0 && !strings.Contains(before[open:], "*/") &&
		!strings.Contains(before[strings.LastIndexByte(before[:open], '\n')+1:open], "//")
}

func isWord(c byte) bool {
	return c == '_' || c >= '0' && c <= '9' || c|0x20 >= 'a' && c|0x20 <= 'z'
}

// SameModule reports whether a change to the text of a file leaves the imports that
// find its directory as they were.
func SameModule(path, old, src string) bool {
	return ReadHead(old) == ReadHead(src) && filepath.Base(path) != "alias.v"
}

// onlyPrograms reports whether a directory holds no library.
func (r *Resolver) onlyPrograms(dir string) bool {
	if filepath.Base(dir) == "main" {
		return false
	}
	home, dirs := Spread(r.FS, dir)
	if home != dir {
		dirs = []string{dir}
	}
	return !slices.ContainsFunc(dirs, r.library)
}

// onlyTests reports whether a directory of V has tests and no module: they are the project
// of the modules that lie below, which they import.
func (r *Resolver) onlyTests(dir string) bool {
	names := r.FS.List(dir)
	return slices.ContainsFunc(names, IsTest) && !r.Target.Builds(names)
}

// library reports whether a file of a directory belongs to a module that is not main.
func (r *Resolver) library(dir string) bool { return r.moduleIn(dir).Module != "" }

// moduleIn returns the module that is not main in a directory, if there is one.
func (r *Resolver) moduleIn(dir string) Head {
	for _, n := range r.Target.Sources(r.FS.List(dir)) {
		if h := r.FS.Head(filepath.Join(dir, n)); h.Module != "" && h.Module != "main" {
			return h
		}
	}
	return Head{}
}

// hasSources reports whether a directory holds a module, in its own files or in
// those of its subdirs.
func (r *Resolver) hasSources(dir string) bool {
	if r.Target.Builds(r.FS.List(dir)) {
		return true
	}
	home, dirs := Spread(r.FS, dir)
	return home == dir && slices.ContainsFunc(dirs, func(d string) bool { return r.Target.Builds(r.FS.List(d)) })
}

// Exists reports whether an import that Resolve does not find names a directory
// with V files all the same: files for other platforms, or only tests. Those for JavaScript are none for a
// program in C, and V says that there is no such module.
func (r *Resolver) Exists(importerDir, mod string) bool {
	sub := strings.ReplaceAll(mod, ".", string(filepath.Separator))
	bases := []string{Root(r.FS, importerDir), importerDir, filepath.Dir(importerDir), filepath.Join(r.VRoot, "vlib")}
	for _, base := range append(bases, r.VModules...) {
		if base != "" && slices.ContainsFunc(r.FS.List(filepath.Join(base, sub)), func(n string) bool { return strings.HasSuffix(n, ".v") && r.Target.speaks(n) }) {
			return true
		}
	}
	return false
}
