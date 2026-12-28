package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"time"
)

var plainURI bool

func itoa(n int) string { return strconv.Itoa(n) }

// Problems that V reports, each on one of the lines that it adds.
var Bad = []struct{ Name, Code string }{
	{"nombre sin definir", "\tprintln(no_such_thing)\n"},
	{"función desconocida", "\tno_such_function(1)\n"},
	{"campo inexistente", "\tprintln('a'.no_such_field)\n"},
	{"tipo de argumento", "\tprintln('a'.repeat('b'))\n"},
	{"operandos", "\tprintln(1 + 'a')\n"},
	{"variable inmutable", "\tzz_a := 1\n\tzz_a = 2\n\tprintln(zz_a)\n"},
	{"opcional sin tratar", "\tprintln('abc'.index('b') + 1)\n"},
	{"sintaxis", "\tprintln(1, ))\n"},
}

type Stat struct {
	Ms     []float64
	Bytes  []int // of the answers
	Right  int
	Wrong  int
	Failed []string `json:",omitempty"`
}

func (s *Stat) add(raw json.RawMessage, d time.Duration, ok bool, what string) {
	s.Bytes = append(s.Bytes, len(raw))
	if ok {
		s.Right++
		s.Ms = append(s.Ms, float64(d.Microseconds())/1000)
	} else {
		s.Wrong++
		s.Failed = append(s.Failed, what)
	}
}

type Result struct {
	Server, Project, Run            string
	Init, First, Ready              float64
	Stats                           map[string]*Stat
	Diag, Clear                     map[string]float64 // ms, -1 never, -2 only after saving
	False                           []string
	Warnings                        int
	Full                            bool
	Left                            map[string]string
	Peak, WS, PeakWS, CPU, CPUReady float64
	Children                        uint32
	Died                            string
	Caps                            []string
}

func ms(d time.Duration) float64 { return float64(d.Microseconds()) / 1000 }

func main() {
	var (
		mode    = flag.String("mode", "ask", "")
		server  = flag.String("server", "", "")
		command = flag.String("cmd", "", "")
		home    = flag.String("home", "", "")
		file    = flag.String("targets", "", "")
		run     = flag.String("run", "1", "")
		root    = flag.String("root", "", "")
		src     = flag.String("file", "", "")
		vlib    = flag.String("vlib", "", "")
		prefix  = flag.String("valid", "", "")
		env     = flag.String("env", "", "")
		limit   = flag.Duration("limit", 100*time.Second, "")
	)
	flag.BoolVar(&plainURI, "plain", false, "")
	flag.Parse()
	if *mode == "targets" {
		t := makeTargets(*root, *src, *vlib, *prefix)
		b, _ := json.MarshalIndent(t, "", " ")
		os.WriteFile(*file, b, 0o644)
		fmt.Println(len(t.Targets), "targets,", len(t.Refs), "refs,", len(t.Valid), "valid files, insert at", t.Insert, "symbol", t.Symbol)
		return
	}
	var t Targets
	if *mode != "types" && *mode != "offers" { // those bring their own questions
		b, _ := os.ReadFile(*file)
		if err := json.Unmarshal(b, &t); err != nil {
			panic(err)
		}
	}
	environ := environment(*home)
	for _, d := range []string{"local", "roaming", "tmp", "vmodules", "cache", "config"} {
		os.MkdirAll(filepath.Join(*home, d), 0o755)
	}
	if *env != "" {
		environ = append(environ, strings.Split(*env, ";")...)
	}
	if os.Getenv("TRACE") != "" {
		trace, _ = os.Create("trace-" + *server + ".log")
	}
	log, _ := os.Create(filepath.Join(*home, "stderr-"+*run+".log"))
	if *mode == "types" {
		types(*server, strings.Fields(*command), *root, environ, log)
		return
	}
	if *mode == "offers" {
		dump(*server, strings.Fields(*command), *root, environ, log)
		return
	}
	if *mode == "probe" {
		probe(strings.Fields(*command), &t, environ, log, *run, *limit)
		return
	}
	res := session(*mode, strings.Fields(*command), &t, environ, log, *limit)
	res.Server, res.Run = *server, *run
	res.Project = strings.TrimSuffix(filepath.Base(*file), ".json")
	out, _ := json.Marshal(res)
	os.WriteFile(filepath.Join("results", fmt.Sprintf("%s-%s-%s-%s.json", *mode, res.Project, *server, *run)), out, 0o644)
	fmt.Printf("%-10s %s/%s init %.0f first %.0f ready %.0f peak %.0fMB ws %.0f cpu %.1fs procs %d falsos %d %s\n", *server, res.Project, *run, res.Init, res.First, res.Ready, res.Peak, res.PeakWS, res.CPU, res.Children, len(res.False), res.Died)
	for i, f := range res.False {
		if i < 6 {
			fmt.Printf("   FALSO %.200s\n", f)
		}
	}
	for _, k := range []string{"definition", "hover", "completion", "references", "documentSymbol", "workspaceSymbol", "semanticTokens", "edit+hover", "edit+completion"} {
		if s := res.Stats[k]; s != nil {
			fmt.Printf("   %-16s ok %d/%d  p50 %.2f max %.2f  %.90s\n", k, s.Right, s.Right+s.Wrong, pct(s.Ms, .5), pct(s.Ms, 1), strings.Join(s.Failed, " | "))
		}
	}
	for _, c := range Bad {
		if *mode != "diag" {
			break
		}
		fmt.Printf("   diag %-20s %.1f  quita %.1f %s\n", c.Name, res.Diag[c.Name], res.Clear[c.Name], res.Left[c.Name])
	}
}

func pct(v []float64, q float64) float64 {
	if len(v) == 0 {
		return -1
	}
	s := append([]float64(nil), v...)
	for i := range s {
		for j := i; j > 0 && s[j] < s[j-1]; j-- {
			s[j], s[j-1] = s[j-1], s[j]
		}
	}
	return s[int(q*float64(len(s)-1)+.5)]
}

type loc struct {
	URI                               string
	Range                             Range
	TargetURI                         string
	TargetRange, TargetSelectionRange Range
}

func locs(raw json.RawMessage) (out []string) {
	var many []loc
	if json.Unmarshal(raw, &many) != nil {
		var one loc
		if json.Unmarshal(raw, &one) != nil || one.URI == "" && one.TargetURI == "" {
			return nil
		}
		many = []loc{one}
	}
	for _, l := range many {
		if l.TargetURI != "" {
			l.URI, l.Range = l.TargetURI, l.TargetSelectionRange
		}
		out = append(out, pathOf(l.URI)+":"+itoa(l.Range.Start.Line))
	}
	return
}

// same: a definition in the file that ends like the one expected, at its line or in the comments above.
func isDef(raw json.RawMessage, t *Target) bool {
	for _, l := range locs(raw) {
		if strings.HasSuffix(l, "/"+t.Def+":"+itoa(t.Line)) {
			return true
		}
	}
	return false
}

func session(part string, command []string, t *Targets, env []string, log *os.File, budget time.Duration) *Result {
	res := &Result{Stats: map[string]*Stat{}, Diag: map[string]float64{}, Clear: map[string]float64{}, First: -1}
	path := filepath.Join(t.Root, filepath.FromSlash(t.File))
	b, _ := os.ReadFile(path)
	text := strings.ReplaceAll(string(b), "\r\n", "\n")
	lines := strings.Split(text, "\n")
	c, err := start(command, t.Root, env, log)
	if err != nil {
		res.Died = err.Error()
		return res
	}
	defer c.job.kill()
	deadline := now().Add(budget)
	over := func() bool { return now().After(deadline) || !c.alive() }
	d, caps, err := c.initialize(t.Root)
	if err != nil {
		res.Died = "initialize: " + err.Error()
		return res
	}
	res.Init = ms(d)
	var k struct{ Capabilities map[string]any }
	json.Unmarshal(caps, &k)
	for n := range k.Capabilities {
		res.Caps = append(res.Caps, n)
	}
	res.Full = c.full
	c.open(path, text)
	// The first right answer.
	for i := 0; !over() && since(c.start) < 150*time.Second; i++ {
		x := &t.Targets[i%min(4, len(t.Targets))]
		raw, _, err := c.ask(time.Time{}, 30*time.Second, "textDocument/definition", at(path, x.Pos))
		if err == nil && isDef(raw, x) {
			res.First = ms(since(c.start))
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	before := since(c.start)
	res.Ready = ms(before + c.settle(120*time.Second))
	stat := func(n string) *Stat {
		if res.Stats[n] == nil {
			res.Stats[n] = &Stat{}
		}
		return res.Stats[n]
	}
	const limit = 10 * time.Second
	cpu0, _ := c.job.cpu()
	res.CPUReady = cpu0.Seconds()
	switch part {
	case "diag":
		res.problems(c, t, path, lines, b, over)
		return res.end(c, deadline)
	case "valid":
		res.valid(c, t)
		return res.end(c, deadline)
	}
	for i := range t.Targets {
		x := &t.Targets[i]
		if over() {
			break
		}
		raw, d, err := c.ask(time.Time{}, limit, "textDocument/definition", at(path, x.Pos))
		stat("definition").add(raw, d, err == nil && isDef(raw, x), x.Name)
	}
	for i := range t.Targets {
		x := &t.Targets[i]
		if over() {
			break
		}
		raw, d, err := c.ask(time.Time{}, limit, "textDocument/hover", at(path, x.Pos))
		stat("hover").add(raw, d, err == nil && hasSignature(raw, x.Name), x.Name)
	}
	complete := func(x *Target, p Pos, from time.Time) (json.RawMessage, time.Duration, bool) {
		q := at(path, p)
		q["context"] = obj{"triggerKind": 1}
		raw, d, err := c.ask(from, limit, "textDocument/completion", q)
		return raw, d, err == nil && offers(raw, x.Name)
	}
	for i := range t.Targets {
		x := &t.Targets[i]
		if over() {
			break
		}
		raw, d, ok := complete(x, Pos{x.Pos.Line, x.Pos.Char + 3}, time.Time{}) // three letters are written
		stat("completion").add(raw, d, ok, x.Name)
	}
	for i := range t.Refs {
		x := &t.Refs[i]
		if over() {
			break
		}
		q := at(path, x.Pos)
		q["context"] = obj{"includeDeclaration": true}
		raw, d, err := c.ask(time.Time{}, 20*time.Second, "textDocument/references", q)
		got := map[string]bool{}
		for _, l := range locs(raw) {
			got[l] = true
		}
		miss, which := 0, ""
		for _, u := range x.Uses {
			if !got[key(t.Root)+"/"+u] {
				miss++
				which += " " + u
			}
		}
		stat("references").add(raw, d, err == nil && miss == 0, fmt.Sprintf("%s faltan %d de %d:%s", x.Name, miss, len(x.Uses), which))
	}
	for i := 0; i < 8 && !over(); i++ {
		raw, d, err := c.ask(time.Time{}, limit, "textDocument/documentSymbol", obj{"textDocument": obj{"uri": uriOf(path)}})
		stat("documentSymbol").add(raw, d, err == nil && strings.Contains(string(raw), t.Symbol), "")
	}
	for i := 0; i < min(8, len(t.Refs)) && !over(); i++ {
		raw, d, err := c.ask(time.Time{}, limit, "workspace/symbol", obj{"query": t.Refs[i].Name})
		stat("workspaceSymbol").add(raw, d, err == nil && strings.Contains(string(raw), t.Refs[i].Name), t.Refs[i].Name)
	}
	for i := 0; i < 5 && !over(); i++ {
		raw, d, err := c.ask(time.Time{}, limit, "textDocument/semanticTokens/full", obj{"textDocument": obj{"uri": uriOf(path)}})
		stat("semanticTokens").add(raw, d, err == nil && len(raw) > 200, "")
	}
	// Typing in the body of a function, and asking at once.
	for i := 0; i < min(12, len(t.Targets)) && !over(); i++ {
		x := &t.Targets[i]
		p := Pos{t.Insert, 0}
		at0 := c.change(path, p, p, "\tzz_"+itoa(i)+" := "+itoa(i)+"\n")
		q := x.Pos
		if q.Line >= t.Insert {
			q.Line++
		}
		raw, d, err := c.ask(at0, limit, "textDocument/hover", at(path, q))
		stat("edit+hover").add(raw, d, err == nil && hasSignature(raw, x.Name), x.Name)
		c.change(path, p, Pos{t.Insert + 1, 0}, "")
		time.Sleep(60 * time.Millisecond)
	}
	for i := 0; i < min(12, len(t.Targets)) && !over(); i++ {
		x := &t.Targets[i]
		three := Pos{x.Pos.Line, x.Pos.Char + 3}
		end := Pos{x.Pos.Line, x.Pos.Char + len(x.Name)}
		at0 := c.change(path, x.Pos, end, x.Name[:3])
		raw, d, ok := complete(x, three, at0)
		stat("edit+completion").add(raw, d, ok, x.Name)
		c.change(path, x.Pos, three, x.Name)
		time.Sleep(60 * time.Millisecond)
	}
	return res.end(c, deadline)
}

func hasSignature(raw json.RawMessage, name string) bool {
	return regexp.MustCompile(`\bfn\b[^\n]{0,200}\b` + name + `\b`).MatchString(strings.ReplaceAll(string(raw), `\n`, "\n"))
}

func offers(raw json.RawMessage, name string) bool {
	return regexp.MustCompile(`"(label|filterText)":\s*"` + name + `["(\[ ]`).Match(raw)
}

// probe writes a problem, saves it and shows what the server says for a while.
func probe(command []string, t *Targets, env []string, log *os.File, which string, wait time.Duration) {
	n, _ := strconv.Atoi(which)
	path := filepath.Join(t.Root, filepath.FromSlash(t.File))
	b, _ := os.ReadFile(path)
	text := strings.ReplaceAll(string(b), "\r\n", "\n")
	lines := strings.Split(text, "\n")
	c, err := start(command, t.Root, env, log)
	if err != nil {
		panic(err)
	}
	defer c.job.kill()
	defer os.WriteFile(path, b, 0o644)
	c.initialize(t.Root)
	c.open(path, text)
	fmt.Println("listo", since(c.start)+c.settle(40*time.Second))
	p := Pos{t.Insert, 0}
	show := func(limit time.Duration, from time.Time) {
		var last time.Time
		for end := from.Add(limit); now().Before(end); time.Sleep(5 * time.Millisecond) {
			c.mu.Lock()
			when, l := c.when[pathOf(uriOf(path))], c.diags[pathOf(uriOf(path))]
			c.mu.Unlock()
			if when.After(from) && when != last {
				last = when
				fmt.Printf("  %v:", when.Sub(from))
				for _, d := range l {
					fmt.Printf(" [%d línea %d] %.110s;", d.Severity, d.Range.Start.Line+1, d.Message)
				}
				fmt.Println()
			}
		}
	}
	fmt.Println(Bad[n].Name, "escrito, línea", t.Insert+1)
	show(wait, c.change(path, p, p, Bad[n].Code))
	fmt.Println("guardado")
	os.WriteFile(path, []byte(strings.Join(lines[:t.Insert], "\n")+"\n"+Bad[n].Code+strings.Join(lines[t.Insert:], "\n")), 0o644)
	at0 := now()
	c.notify("textDocument/didSave", obj{"textDocument": obj{"uri": uriOf(path)}})
	show(wait, at0)
	raw, d, err := c.ask(time.Time{}, 20*time.Second, "textDocument/diagnostic", obj{"textDocument": obj{"uri": uriOf(path)}})
	fmt.Printf("pull %v %v %.400s\n", d, err, raw)
}
