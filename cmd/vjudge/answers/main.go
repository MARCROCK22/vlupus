//go:build unix

// Command answers asks V for the hover and the definition of every name of its own code.
// It checks each file as part of the program or module it belongs to, for a platform that
// builds it, with the compiler that patch.sh makes.
//
//	answers [-shard 1/4] [-had folder] [-out folder] vroot
//
// ../answers.go reads what it writes.
package main

import (
	"bufio"
	"cmp"
	"compress/gzip"
	"context"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"
	"syscall"
	"time"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/syntax"
)

// program is something to check: a folder or a file, and what to ask about in it.
type program struct {
	path  string
	flags []string
	files []string
	size  int
	env   []string // how to ask, for what V does not take in other ways
}

// source is what is known of a file before checking it.
type source struct {
	path, text string
	module     string
	main       bool
	flags      []string // that its name or its comments ask for
}

var (
	mainFn     = regexp.MustCompile(`(?m)^\s*(pub )?fn main\s*\(`)
	vtestFlags = regexp.MustCompile(`(?m)^// vtest vflags:(.*)`)
	vtestBuild = regexp.MustCompile(`(?m)^// vtest build:([^/\n]*)`)
)

func read(path string) *source {
	b, err := os.ReadFile(path)
	if err != nil {
		panic(err)
	}
	s := &source{path: path, text: string(b), module: "main"}
	s.main = mainFn.MatchString(s.text)
	if m := syntax.Parse(s.text).Module; m != nil {
		s.module = m.Name.Name
	}
	name := filepath.Base(path)
	host := project.Target{OS: "linux", Arch: "amd64"}
	t := host.For(name)
	if m := vtestBuild.FindStringSubmatch(s.text); m != nil && t == host {
		for _, os := range []string{"macos", "windows"} {
			if strings.Contains(m[1], os) && !strings.Contains(m[1], "!") && !strings.Contains(m[1], "linux") {
				t.OS = os
			}
		}
		if t.OS == "macos" && strings.Contains(m[1], "arm64") {
			t.Arch = "arm64"
		}
	}
	if t.OS != host.OS {
		s.flags = append(s.flags, "-os", t.OS)
	}
	if t.Arch != host.Arch {
		s.flags = append(s.flags, "-arch", t.Arch)
	}
	switch {
	case t.Define == "vgc":
		s.flags = append(s.flags, "-gc", "vgc")
	case t.Define == "race":
		s.flags = append(s.flags, "-race")
	case t.Define == "gcboehm": // what V builds with if nothing is said
	case t.Define != "":
		s.flags = append(s.flags, "-d", t.Define)
	}
	switch {
	case strings.Contains(name, ".js."):
		s.flags = append(s.flags, "-b", "js")
	case strings.Contains(name, ".wasm."), strings.Contains(s.text, "\nasm wasm"), strings.Contains(path, "/builtin/wasm/"):
		s.flags = append(s.flags, "-b", "wasm")
	}
	for _, m := range vtestFlags.FindAllStringSubmatch(s.text, -1) {
		s.flags = append(s.flags, strings.Fields(m[1])...)
	}
	if strings.Contains(s.text, "__global") {
		s.flags = append(s.flags, "-enable-globals")
	}
	return s
}

// plan tells which programs there are in a folder with these files.
func plan(dir string, files []string) []*program {
	var out []*program
	alone := func(s *source) {
		out = append(out, &program{path: s.path, flags: s.flags, files: []string{s.path}, size: len(s.text)})
	}
	var parts []*source
	mains := 0
	for _, p := range files {
		s := read(p)
		if project.IsTest(filepath.Base(p)) || strings.HasSuffix(p, ".vsh") {
			alone(s)
			continue
		}
		parts = append(parts, s)
		if s.main {
			mains++
		}
	}
	// Files that each have a main, or are scripts, are programs of their own.
	byFlags := map[string]*program{}
	for _, s := range parts {
		if s.module == "main" && (mains > 1 || mains == 0) {
			alone(s)
			continue
		}
		k := strings.Join(s.flags, " ")
		if byFlags[k] == nil {
			byFlags[k] = &program{path: dir, flags: s.flags}
			out = append(out, byFlags[k])
		}
		byFlags[k].files = append(byFlags[k].files, s.path)
		byFlags[k].size += len(s.text)
	}
	return out
}

func main() {
	shard := flag.String("shard", "1/1", "which part of the programs to check, and of how many")
	had := flag.String("had", "", "folder with answers to keep: V is only asked about the other files")
	out := flag.String("out", ".", "folder for the answers")
	flag.Parse()
	root := project.OnDisk(flag.Arg(0))
	var part, parts int
	if _, err := fmt.Sscanf(*shard, "%d/%d", &part, &parts); err != nil || part < 1 || part > parts {
		fmt.Fprintln(os.Stderr, "bad -shard")
		os.Exit(2)
	}
	dirs := map[string][]string{}
	filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if ext := filepath.Ext(p); err == nil && !d.IsDir() && (ext == ".v" || ext == ".vsh") {
			dirs[filepath.Dir(p)] = append(dirs[filepath.Dir(p)], p)
		}
		return err
	})
	f, err := os.Create(filepath.Join(*out, fmt.Sprintf("answers-%d.tsv.gz", part)))
	if err != nil {
		panic(err)
	}
	a := &asker{root: root, start: time.Now()}
	kept := a.keep(*had, part, parts, f)
	a.out = gzip.NewWriter(f)
	var all []*program
	for _, dir := range slices.Sorted(maps.Keys(dirs)) {
		for _, p := range plan(dir, dirs[dir]) {
			p.files = slices.DeleteFunc(p.files, func(f string) bool { return kept[a.rel(f)] })
			if len(p.files) > 0 {
				all = append(all, p)
			}
		}
	}
	slices.SortStableFunc(all, func(a, b *program) int { return cmp.Compare(b.size, a.size) })
	load := make([]int, parts) // the largest first, each to who has less to do
	var mine []*program
	for _, p := range all {
		i := slices.Index(load, slices.Min(load))
		load[i] += 100_000 + p.size
		if i == part-1 {
			mine = append(mine, p)
		}
	}

	work := make(chan *program)
	var wg sync.WaitGroup
	for range runtime.GOMAXPROCS(0) {
		wg.Go(func() {
			for p := range work {
				a.ask(p)
			}
		})
	}
	for _, p := range mine {
		work <- p
	}
	close(work)
	wg.Wait()
	a.out.Close()
	f.Close()
	slices.Sort(a.status)
	os.WriteFile(filepath.Join(*out, fmt.Sprintf("status-%d.tsv", part)), []byte(strings.Join(a.status, "")), 0o644)
	fmt.Printf("%d of %d programs in %v; files: %d answered, %d not; names: %d, %d with definition, %d with hover\n",
		len(mine), len(all), time.Since(a.start).Round(time.Second), a.done, a.failed, a.names, a.defs, a.hovers)
	slices.SortFunc(a.slow, func(x, y string) int { return cmp.Compare(y, x) })
	fmt.Println(strings.Join(a.slow[:min(len(a.slow), 25)], "\n"))
}

type asker struct {
	root  string
	out   *gzip.Writer
	start time.Time

	mu                                sync.Mutex
	status                            []string // of each file: path, program, flags, names, definitions, hovers, why not
	slow                              []string
	done, failed, names, defs, hovers int
}

func (a *asker) rel(p string) string {
	if r, ok := strings.CutPrefix(p, a.root+"/"); ok {
		return r
	}
	return p
}

// keep copies the answers of this part that a folder has. It returns the files that any
// part answered about.
func (a *asker) keep(folder string, part, parts int, out io.Writer) map[string]bool {
	kept := map[string]bool{}
	for i := 1; folder != ""; i++ {
		name := filepath.Join(folder, fmt.Sprintf("answers-%d", i))
		status, err := os.ReadFile(filepath.Join(name, fmt.Sprintf("status-%d.tsv", i)))
		if err != nil {
			break
		}
		mine := (i-1)%parts == part-1
		for line := range strings.Lines(string(status)) {
			f := strings.Split(strings.TrimSuffix(line, "\n"), "\t")
			if f[6] != "" {
				continue
			}
			kept[f[0]] = true
			if mine {
				var names, defs, hovers int
				fmt.Sscan(strings.Join(f[3:6], " "), &names, &defs, &hovers)
				a.count(line, names, defs, hovers)
			}
		}
		if mine {
			b, err := os.ReadFile(filepath.Join(name, fmt.Sprintf("answers-%d.tsv.gz", i)))
			if err != nil {
				panic(err)
			}
			out.Write(b)
		}
	}
	return kept
}

// count adds a file that V answered about.
func (a *asker) count(status string, names, defs, hovers int) {
	a.status = append(a.status, status)
	a.done++
	a.names += names
	a.defs += defs
	a.hovers += hovers
}

// enough is when to leave the rest for another run, before Actions ends this one.
const enough = 24 * time.Minute

// ask checks a program, and what it does not build in other ways.
func (a *asker) ask(p *program) {
	left := p.files
	why := ""
	late := false
	for _, way := range ways(p) {
		if len(left) == 0 {
			return
		} else if late {
			break
		} else if time.Since(a.start) > enough {
			why = cmp.Or(why, "no time")
			break
		}
		for range left {
			way.files, way.size = left, p.size
			answered, broken, err := a.run(way)
			why = cmp.Or(why, err)
			late = strings.Contains(err, "killed") || strings.Contains(err, "memory usage")
			left = slices.DeleteFunc(slices.Clone(left), func(f string) bool { return answered[f] || f == broken })
			if broken == "" {
				break
			}
			if left = append(left, broken); len(left) == 1 { // the others do not need to wait for it
				break
			}
		}
	}
	a.mu.Lock()
	defer a.mu.Unlock()
	for _, f := range left {
		a.failed++
		a.status = append(a.status, fmt.Sprintf("%s\t%s\t%s\t0\t0\t0\t%s\n", a.rel(f), a.rel(p.path), strings.Join(p.flags, " "), cmp.Or(why, "V does not build it")))
	}
}

func ways(p *program) []*program {
	out := []*program{p}
	last := func(env ...string) {
		out = append(out, &program{path: p.path, flags: p.flags, env: env})
	}
	if slices.Contains(p.flags, "js") {
		if vlib, ok := strings.CutSuffix(p.path, "/builtin/js"); ok { // every program for JS has it
			out[0] = &program{path: vlib + "/js", flags: p.flags, env: []string{"V_ASK_OWN=1"}}
		}
		last("V_ASK_C=1")
		last("V_ASK_ANYWAY=1")
		last("V_ASK_C=1", "V_ASK_ANYWAY=1")
		return out
	} else if slices.Contains(p.flags, "-b") {
		last("V_ASK_ANYWAY=1")
		return out
	}
	add := func(path string, flags ...string) {
		out = append(out, &program{path: path, flags: append(slices.Clone(p.flags), flags...)})
	}
	if !slices.Contains(p.flags, "-os") {
		add(p.path, "-os", "macos")
		add(p.path, "-os", "windows")
		add(p.path, "-os", "haiku") // the only one that takes every x_default.c.v
	}
	if !slices.Contains(p.flags, "-gc") {
		add(p.path, "-gc", "none")
	}
	if len(p.files) == 1 && p.path != p.files[0] {
		add(p.files[0])
	}
	if !slices.Contains(p.flags, "-enable-globals") {
		add(p.path, "-enable-globals")
	}
	last("V_ASK_ANYWAY=1")
	return out
}

// run asks V about the files of p. It returns those that it answered about, the one that it
// did not finish, and what went wrong.
func (a *asker) run(p *program) (got map[string]bool, broken, why string) {
	start := time.Now()
	dir, err := os.MkdirTemp("", "ask")
	if err != nil {
		panic(err)
	}
	defer os.RemoveAll(dir)
	list, answers := filepath.Join(dir, "files"), filepath.Join(dir, "answers")
	os.WriteFile(list, []byte(strings.Join(p.files, "\n")), 0o644)
	args := append(slices.Clone(p.flags), "-check", "-nocache", "-no-parallel", "-nocolor", "-line-info", "x.v:1:ih^0", p.path)
	most := int64(0)
	for from := 0; why == "" && !ended(answers); from += atOnce {
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
		cmd := exec.CommandContext(ctx, filepath.Join(a.root, "v_ask"), args...)
		cmd.Dir = a.root
		cmd.Env = append(os.Environ(), "VFLAGS=", "V_ASK="+list, "V_ANSWERS="+answers, fmt.Sprint("V_FROM=", from), "VTMP="+dir)
		cmd.Env = append(cmd.Env, p.env...)
		cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true} // to end what V runs too
		cmd.Cancel = func() error { return syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL) }
		cmd.WaitDelay = time.Second
		output, err := cmd.CombinedOutput()
		cancel()
		if err != nil {
			why = "exit " + err.Error() + ": " + firstError(string(output))
		} else if _, err := os.Stat(answers); err != nil {
			why = "no answers: " + firstError(string(output))
		}
		if used, ok := cmd.ProcessState.SysUsage().(*syscall.Rusage); ok {
			most = max(most, used.Maxrss>>10)
		}
	}
	a.mu.Lock()
	defer a.mu.Unlock()
	a.slow = append(a.slow, fmt.Sprintf("%7.1fs %5d MB %s %v (%d files, %d kB)", time.Since(start).Seconds(), most, a.rel(p.path), append(slices.Clone(p.flags), p.env...), len(p.files), p.size>>10))
	got = map[string]bool{}
	f, err := os.Open(answers)
	if err != nil {
		return got, "", why
	}
	defer f.Close()
	var block []string
	path, names, defs, hovers := "", 0, 0, 0
	r := bufio.NewReaderSize(f, 1<<20)
	for {
		line, err := r.ReadString('\n')
		if err != nil {
			break
		}
		if s, ok := strings.CutPrefix(line, "F\t"); ok {
			path = strings.TrimSuffix(s, "\n")
			broken = path
			block, names, defs, hovers = nil, 0, 0, 0
			continue
		}
		if line == "E\n" { // the whole file is there
			got[path], broken = true, ""
			fmt.Fprintf(a.out, "F\t%s\t%s\t%s\n", a.rel(path), a.rel(p.path), strings.Join(p.flags, " "))
			for _, l := range block {
				a.out.Write([]byte(l))
			}
			a.count(fmt.Sprintf("%s\t%s\t%s\t%d\t%d\t%d\t\n", a.rel(path), a.rel(p.path), strings.Join(p.flags, " "), names, defs, hovers), names, defs, hovers)
			continue
		}
		f := strings.SplitN(line, "\t", 4)
		if len(f) < 4 { // the Z at the end, or V broke off
			continue
		}
		names++
		if f[2] != "" {
			defs++
			if s, ok := strings.CutPrefix(f[2], path+":"); ok {
				f[2] = ":" + s
			}
			f[2] = a.rel(f[2])
		}
		if f[3] != "\n" {
			hovers++
		}
		block = append(block, strings.Join(f, "\t"))
	}
	return got, broken, why
}

// atOnce is how many names a process of V answers about, as ask.v says.
const atOnce = 20_000

// ended reports whether V has answered about all the names.
func ended(answers string) bool {
	f, err := os.Open(answers)
	if err != nil {
		return false
	}
	defer f.Close()
	end := make([]byte, 3)
	n, _ := f.ReadAt(end, max(0, size(f)-3))
	return strings.HasSuffix("\n"+string(end[:n]), "\nZ\n")
}

func size(f *os.File) int64 {
	st, err := f.Stat()
	if err != nil {
		return 0
	}
	return st.Size()
}

// firstError is the first line of the output of V that tells what is wrong.
func firstError(output string) string {
	first := ""
	for line := range strings.Lines(output) {
		line = strings.ReplaceAll(strings.TrimSpace(line), "\t", " ")
		if strings.Contains(line, "error") || strings.Contains(line, "panic") {
			return line
		}
		first = cmp.Or(first, line)
	}
	return first
}
