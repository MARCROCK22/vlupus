package main

import (
	"bufio"
	"cmp"
	"fmt"
	"maps"
	"os"
	"regexp"
	"slices"
	"strings"
	"sync"
)

// report counts the answers that are right and keeps those that are not.
type report struct {
	mu      sync.Mutex
	right   map[string]int // by what was checked
	wrong   map[string][]string
	excused map[string]int // by reason
	skipped map[string]int // what nobody judges, by reason
	where   map[string][]string
	empty   map[string]int // where there is nothing to judge, by what is there
	known   []excuse
	unseen  []string // what only V refuses
	live    bool     // to print what is wrong as soon as it is found
}

type excuse struct {
	what   *regexp.Regexp // of "group<tab>place<tab>detail"
	reason string
}

// newReport reads known/<track>.txt: a regular expression, a tab and the reason in each line.
func newReport(track string) *report {
	r := &report{right: map[string]int{}, wrong: map[string][]string{}, excused: map[string]int{}, skipped: map[string]int{}, where: map[string][]string{}, empty: map[string]int{}}
	text, _ := known.ReadFile("known/" + track + ".txt")
	for line := range strings.Lines(string(text)) {
		if what, reason, ok := strings.Cut(strings.TrimSpace(line), "\t"); ok && !strings.HasPrefix(line, "#") {
			r.known = append(r.known, excuse{regexp.MustCompile(what), strings.TrimSpace(reason)})
		}
	}
	return r
}

// ok counts n right answers about something, such as "definition".
func (r *report) ok(what string, n int) {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.right[what] += n
}

// skip counts n places that cannot be judged, and keeps some of them as examples.
func (r *report) skip(why string, n int, places ...string) {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.skipped[why] += n
	r.where[why] = append(r.where[why], places[:min(len(places), max(0, 5-len(r.where[why])))]...)
}

// nothing counts n places where there is nothing to judge: neither V nor vlupus says anything,
// and what is there is known to have no answer.
func (r *report) nothing(what string, n int) {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.empty[what] += n
}

// miss counts something wrong that only V sees, and keeps where.
func (r *report) miss(says, what, place, detail string) {
	r.skip("only V refuses it: "+says, 1)
	r.mu.Lock()
	defer r.mu.Unlock()
	r.unseen = append(r.unseen, says+"\t"+what+"\t"+place+"\t"+strings.NewReplacer("\n", `\n`, "\t", " ").Replace(detail))
}

// bad keeps a wrong answer. Those of a group should have the same cause; place is
// file:line:column.
func (r *report) bad(group, place, format string, args ...any) {
	line := group + "\t" + place + "\t" + strings.NewReplacer("\n", `\n`, "\t", " ").Replace(fmt.Sprintf(format, args...))
	r.mu.Lock()
	defer r.mu.Unlock()
	for _, k := range r.known {
		if k.what.MatchString(line) {
			r.excused[k.reason]++
			return
		}
	}
	r.wrong[group] = append(r.wrong[group], line)
	if r.live {
		fmt.Printf("  wrong: %.500s\n", line)
	}
}

// print writes every wrong answer in a file and a summary, and tells if there are none.
func (r *report) print(path string) bool {
	total := 0
	for _, k := range slices.Sorted(maps.Keys(r.right)) {
		fmt.Printf("  %9d right: %s\n", r.right[k], k)
	}
	for _, k := range slices.Sorted(maps.Keys(r.excused)) {
		fmt.Printf("  %9d known: %s\n", r.excused[k], k)
	}
	for _, k := range slices.Sorted(maps.Keys(r.empty)) {
		fmt.Printf("  %9d nothing to judge: %s\n", r.empty[k], k)
	}
	for _, k := range slices.Sorted(maps.Keys(r.skipped)) {
		fmt.Printf("  %9d not judged: %s\n", r.skipped[k], k)
		for _, place := range r.where[k] {
			fmt.Printf("  %9s     in %s\n", "", place)
		}
	}
	if len(r.unseen) > 0 {
		if err := os.WriteFile(strings.TrimSuffix(path, ".tsv")+"-only-v.txt", []byte(strings.Join(r.unseen, "\n")), 0o644); err != nil {
			fmt.Fprintln(os.Stderr, err)
		}
	}
	f, err := os.Create(path)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		return false
	}
	defer f.Close()
	w := bufio.NewWriter(f)
	defer w.Flush()
	groups := slices.SortedFunc(maps.Keys(r.wrong), func(a, b string) int {
		return cmp.Or(len(r.wrong[b])-len(r.wrong[a]), strings.Compare(a, b))
	})
	for _, g := range groups {
		list := r.wrong[g]
		slices.Sort(list)
		total += len(list)
		for _, line := range list {
			fmt.Fprintln(w, line)
		}
	}
	fmt.Printf("  %9d wrong\n", total)
	for _, g := range groups[:min(len(groups), 60)] {
		list := r.wrong[g]
		fmt.Printf("\n%d x %s\n", len(list), g)
		for i := range min(len(list), 6) { // from different places
			fmt.Printf("    %.300s\n", strings.TrimPrefix(list[i*len(list)/min(len(list), 6)], g+"\t"))
		}
	}
	return total == 0
}
