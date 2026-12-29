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
	mu       sync.Mutex
	right    map[string]int // by what was checked
	wrong    map[string][]string
	excused  map[string]int      // by reason
	pardoned map[string][]string // what they are, by reason
	skipped  map[string]int      // what nobody judges, by reason
	where    map[string][]string // examples of it
	empty    map[string]int      // where there is nothing to judge, by what is there
	aside    map[string]int      // what is no answer of V, by what it is
	missed   map[string][]string // what only V refuses
	known    []excuse
	live     bool // to print what is wrong as soon as it is found
	short    bool // there was no time for all
}

type excuse struct {
	what   *regexp.Regexp // of "group<tab>place<tab>detail"
	reason string
}

// newReport reads known/<track>.txt: a regular expression, a tab and the reason in each line.
func newReport(track string) *report {
	r := &report{right: map[string]int{}, wrong: map[string][]string{}, excused: map[string]int{}, pardoned: map[string][]string{}, skipped: map[string]int{}, where: map[string][]string{}, empty: map[string]int{}, aside: map[string]int{}, missed: map[string][]string{}}
	text, _ := known.ReadFile("known/" + track + ".txt")
	for line := range strings.Lines(string(text)) {
		if line = strings.TrimSpace(line); line == "" || line[0] == '#' {
			continue
		}
		what, reason, ok := strings.Cut(line, "\t")
		if !ok || strings.Contains(reason, "\t") { // a tab of the expression is written \t
			panic(fmt.Sprintf("known/%s.txt: there has to be one tab, before the reason: %s", track, line))
		}
		r.known = append(r.known, excuse{regexp.MustCompile(what), strings.TrimSpace(reason)})
	}
	return r
}

// ok counts n right answers about something, such as "definition".
func (r *report) ok(what string, n int) {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.right[what] += n
}

// tell counts what V has not said: how many there are of something, or how often vlupus agrees
// with itself.
func (r *report) tell(what string, n int) {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.aside[what] += n
}

// late counts n things that there was no time for. The part does not pass then.
func (r *report) late(what string, n int) {
	r.skip(what, n)
	r.mu.Lock()
	defer r.mu.Unlock()
	r.short = true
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

// bad keeps a wrong answer. Those of a group should have the same cause; place is
// file:line:column.
func (r *report) bad(group, place, format string, args ...any) {
	line := oneLine(&group, place, fmt.Sprintf(format, args...))
	r.mu.Lock()
	defer r.mu.Unlock()
	for _, k := range r.known {
		if k.what.MatchString(line) {
			r.excused[k.reason]++
			r.pardoned[k.reason] = append(r.pardoned[k.reason], line)
			return
		}
	}
	r.wrong[group] = append(r.wrong[group], line)
	if r.live {
		fmt.Printf("  wrong: %.500s\n", line)
	}
}

// oneLine joins what is kept about an answer, whose group has no line breaks after it.
func oneLine(group *string, place, detail string) string {
	r := strings.NewReplacer("\n", `\n`, "\t", " ")
	*group = r.Replace(*group)
	return *group + "\t" + place + "\t" + r.Replace(detail)
}

// miss keeps something that vlupus could say and does not, which is not wrong.
func (r *report) miss(group, place, format string, args ...any) {
	line := oneLine(&group, place, fmt.Sprintf(format, args...))
	r.mu.Lock()
	defer r.mu.Unlock()
	r.missed[group] = append(r.missed[group], line)
}

// print writes every wrong answer in a file and a summary, and tells if there are none, and all
// that there was to judge has been.
func (r *report) print(path string) bool {
	for _, k := range slices.Sorted(maps.Keys(r.right)) {
		fmt.Printf("  %9d right: %s\n", r.right[k], k)
	}
	for _, k := range slices.Sorted(maps.Keys(r.aside)) {
		fmt.Printf("  %9d not told by V: %s\n", r.aside[k], k)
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
	if len(r.missed) > 0 {
		list("missed, which is not wrong", r.missed, strings.TrimSuffix(path, ".tsv")+"-missed.tsv")
		fmt.Println()
	}
	if len(r.pardoned) > 0 {
		list("known", r.pardoned, strings.TrimSuffix(path, ".tsv")+"-known.tsv")
		fmt.Println()
	}
	for _, k := range r.known {
		if r.excused[k.reason] == 0 {
			fmt.Printf("  not needed in this part: %s\n", k.reason)
		}
	}
	none := list("wrong", r.wrong, path) == 0
	if r.short {
		fmt.Println("there was no time for all")
	} else if len(r.right) == 0 {
		fmt.Println("nothing was judged")
	}
	return none && !r.short && len(r.right) > 0
}

// list writes all the lines of some groups in a file and prints how many there are, with
// examples of the largest groups.
func list(what string, all map[string][]string, path string) (total int) {
	f, err := os.Create(path)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		return -1
	}
	defer f.Close()
	w := bufio.NewWriter(f)
	defer w.Flush()
	groups := slices.SortedFunc(maps.Keys(all), func(a, b string) int {
		return cmp.Or(len(all[b])-len(all[a]), strings.Compare(a, b))
	})
	for _, g := range groups {
		slices.Sort(all[g])
		total += len(all[g])
		for _, line := range all[g] {
			fmt.Fprintln(w, line)
		}
	}
	fmt.Printf("  %9d %s\n", total, what)
	for _, g := range groups[:min(len(groups), 60)] {
		fmt.Printf("\n%d x %s\n", len(all[g]), g)
		for i := range min(len(all[g]), 6) { // from different places
			fmt.Printf("    %.300s\n", strings.TrimPrefix(all[g][i*len(all[g])/min(len(all[g]), 6)], g+"\t"))
		}
	}
	return total
}
