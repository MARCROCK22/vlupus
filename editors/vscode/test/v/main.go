// Command v takes the place of V in the tests. As that one, it needs a while to format
// the first time.
package main

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"time"
)

func main() {
	exe, err := os.Executable()
	if err != nil {
		panic(err)
	}
	built := filepath.Join(filepath.Dir(exe), "vfmt")
	if _, err := os.Stat(built); err != nil {
		time.Sleep(10 * time.Second)
		if err := os.WriteFile(built, nil, 0o644); err != nil {
			panic(err)
		}
	}
	src, err := io.ReadAll(os.Stdin)
	if err != nil {
		panic(err)
	}
	fmt.Print(strings.ReplaceAll(string(src), ":  ", ": "))
}
