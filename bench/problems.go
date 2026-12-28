package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"
)

// The longest that a problem is waited for, after typing it and after saving it.
const typed, saved = 8 * time.Second, 15 * time.Second

func (res *Result) problems(c *client, t *Targets, path string, lines []string, b []byte, over func() bool) {
	defer os.WriteFile(path, b, 0o644)
	res.Left = map[string]string{}
	doc := obj{"textDocument": obj{"uri": uriOf(path)}}
	p := Pos{t.Insert, 0}
	for _, bad := range Bad {
		if over() {
			break
		}
		added := strings.Count(bad.Code, "\n")
		what := ""
		here := func(l []Diag) bool {
			for _, d := range l {
				if d.Severity <= 1 && d.Range.Start.Line >= t.Insert && d.Range.Start.Line < t.Insert+added {
					what = d.Message
					return true
				}
			}
			return false
		}
		gone := func(l []Diag) bool { return !here(l) }
		c.mu.Lock()
		stale := here(c.diags[pathOf(uriOf(path))])
		c.mu.Unlock()
		if stale {
			res.Diag[bad.Name], res.Left[bad.Name] = -3, "antes: "+what
			continue
		}
		at0 := c.change(path, p, p, bad.Code)
		d, ok := c.diag(path, at0, typed, here)
		onSave := false
		if !ok && c.alive() {
			// Some only look at what is on the disk.
			os.WriteFile(path, []byte(strings.Join(lines[:t.Insert], "\n")+"\n"+bad.Code+strings.Join(lines[t.Insert:], "\n")), 0o644)
			at0 = now()
			c.notify("textDocument/didSave", doc)
			d, ok = c.diag(path, at0, saved, here)
			onSave = true
		}
		res.Left[bad.Name] = fmt.Sprintf("%.90s", what)
		res.Diag[bad.Name] = ms(d)
		if onSave {
			res.Diag[bad.Name] = -10000 - ms(d) // only after saving
		}
		if !ok {
			res.Diag[bad.Name] = -1
		}
		// And back.
		at0 = c.change(path, p, Pos{t.Insert + added, 0}, "")
		if onSave {
			os.WriteFile(path, b, 0o644)
			c.notify("textDocument/didSave", doc)
		}
		if ok {
			limit := typed
			if onSave {
				limit = saved
			}
			d, ok = c.diag(path, at0, limit, gone)
			res.Clear[bad.Name] = ms(d)
			if !ok {
				res.Clear[bad.Name] = -1
				os.WriteFile(path, b, 0o644)
				at0 = now()
				c.notify("textDocument/didSave", doc)
				if d, ok = c.diag(path, at0, saved, gone); ok {
					res.Clear[bad.Name] = -10000 - ms(d)
				}
			}
		} else if onSave {
			c.settle(saved)
		}
		time.Sleep(100 * time.Millisecond)
	}
}

// valid opens code that V accepts: every error there is false.
func (res *Result) valid(c *client, t *Targets) {
	for _, f := range t.Valid {
		p := filepath.Join(t.Root, filepath.FromSlash(f))
		src, _ := os.ReadFile(p)
		c.open(p, strings.ReplaceAll(string(src), "\r\n", "\n"))
	}
	begin := now()
	c.settle(100 * time.Second)
	for since(begin) < 5*time.Second { // whoever waits before checking
		time.Sleep(100 * time.Millisecond)
	}
	c.settle(60 * time.Second)
	c.mu.Lock()
	defer c.mu.Unlock()
	for f, l := range c.diags {
		for _, d := range l {
			switch {
			case d.Severity <= 1:
				res.False = append(res.False, fmt.Sprintf("%s:%d %s", filepath.Base(f), d.Range.Start.Line+1, d.Message))
			case d.Severity == 2:
				res.Warnings++
			}
		}
	}
}

func (res *Result) end(c *client, deadline time.Time) *Result {
	res.Peak = c.job.peak()
	res.WS, res.PeakWS = c.job.ws()
	cpu, procs := c.job.cpu()
	res.CPU, res.Children = cpu.Seconds(), procs-1
	if !c.alive() {
		res.Died = "terminó antes de tiempo"
	} else if now().After(deadline) {
		res.Died = "sin tiempo"
	}
	return res
}
