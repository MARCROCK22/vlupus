package main

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"time"
)

// types hovers every vNN of the project of types, where it is declared, and stores the answers.
func types(name string, command []string, root string, env []string, log *os.File) {
	path := filepath.Join(root, "main.v")
	b, _ := os.ReadFile(path)
	text := string(b)
	c, err := start(command, root, env, log)
	if err != nil {
		panic(err)
	}
	defer c.job.kill()
	c.initialize(root)
	c.open(path, text)
	c.settle(40 * time.Second)
	out := map[string]string{}
	for _, m := range regexp.MustCompile(`v\d\d`).FindAllStringIndex(text, -1) {
		n := text[m[0]:m[1]]
		if _, ok := out[n]; ok || strings.Contains(text[strings.LastIndexByte(text[:m[0]], '\n')+1:m[0]], "println") {
			continue
		}
		raw, _, err := c.ask(time.Time{}, 15*time.Second, "textDocument/hover", at(path, position(text, m[0]+1)))
		out[n] = string(raw)
		if err != nil {
			out[n] = "error: " + err.Error()
		}
	}
	j, _ := json.MarshalIndent(out, "", " ")
	os.WriteFile(filepath.Join("results", "types-"+name+".json"), j, 0o644)
	fmt.Println(name, len(out))
}
