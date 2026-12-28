package main

import (
	"bufio"
	"compress/gzip"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
)

// answer is what V says about a name.
type answer struct {
	off   int
	name  string
	def   string // the file that declares it, "" if V does not tell
	at    int    // and where
	hover string // the V code that it shows
}

// answers reads what cmd/vjudge/answers wrote in the folder $ANSWERS about some files, by
// their path from the root of V.
func answers(want func(path string) bool) (map[string][]answer, error) {
	out := map[string][]answer{}
	var mu sync.Mutex
	err := eachAnswers(want, func(path string, list []answer) {
		mu.Lock()
		defer mu.Unlock()
		out[path] = list
	})
	return out, err
}

// eachAnswers calls f, several times at once, with the answers about each of some files.
func eachAnswers(want func(path string) bool, f func(path string, list []answer)) error {
	parts, _ := filepath.Glob(filepath.Join(os.Getenv("ANSWERS"), "answers-*", "*.gz"))
	if len(parts) == 0 {
		return fmt.Errorf("no answers of V in $ANSWERS, %q", os.Getenv("ANSWERS"))
	}
	var wg sync.WaitGroup
	errs := make([]error, len(parts))
	for i, p := range parts {
		wg.Go(func() { errs[i] = readAnswers(p, want, f) })
	}
	wg.Wait()
	return errors.Join(errs...)
}

// flagsOf returns the flags that V was asked with about each file.
func flagsOf() (map[string]string, error) {
	parts, _ := filepath.Glob(filepath.Join(os.Getenv("ANSWERS"), "answers-*", "status-*.tsv"))
	out := map[string]string{}
	for _, p := range parts {
		text, err := os.ReadFile(p)
		if err != nil {
			return nil, err
		}
		for line := range strings.Lines(string(text)) {
			if f := strings.Split(line, "\t"); len(f) > 2 {
				out[f[0]] = f[2]
			}
		}
	}
	return out, nil
}

func readAnswers(file string, want func(string) bool, f func(path string, list []answer)) error {
	in, err := os.Open(file)
	if err != nil {
		return err
	}
	defer in.Close()
	z, err := gzip.NewReader(in)
	if err != nil {
		return err
	}
	path := ""
	var list []answer
	s := bufio.NewScanner(z)
	s.Buffer(nil, 1<<24)
	unescape := strings.NewReplacer(`\\`, `\`, `\n`, "\n", `\t`, "\t", `\r`, "\r")
	for s.Scan() {
		if line, ok := strings.CutPrefix(s.Text(), "F\t"); ok {
			if path != "" {
				f(path, list)
			}
			path, _, _ = strings.Cut(line, "\t")
			if !want(path) {
				path = ""
			}
			list = nil
			continue
		}
		if path == "" {
			continue
		}
		p := strings.SplitN(s.Text(), "\t", 4)
		if len(p) != 4 {
			return fmt.Errorf("%s: bad line %q", file, s.Text())
		}
		a := answer{name: p[1], hover: unescape.Replace(p[3])}
		a.off, _ = strconv.Atoi(p[0])
		if i := strings.LastIndexByte(p[2], ':'); i >= 0 {
			a.def = p[2][:i]
			if a.def == "" {
				a.def = path
			}
			a.at, _ = strconv.Atoi(p[2][i+1:])
		}
		list = append(list, a)
	}
	if path != "" {
		f(path, list)
	}
	return s.Err()
}
