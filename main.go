// Command vlupus is a language server for V. It speaks the Language Server Protocol
// over its standard input and output.
package main

import (
	"flag"
	"fmt"
	"io"
	"log"
	"os"
	"runtime/debug"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/lsp"
	"github.com/MARCROCK22/vlupus/internal/server"
)

// release is set by those who build a package without the history of the code:
// -ldflags "-X main.release=1.2.3".
var release string

// version is the one of the release, or names the commit when built from the code.
func version() string {
	if release != "" {
		return release
	}
	if info, ok := debug.ReadBuildInfo(); ok && strings.HasPrefix(info.Main.Version, "v") {
		return info.Main.Version[1:]
	}
	return "devel"
}

func main() {
	vroot := flag.String("vroot", "", "the `folder` where V is installed; found by itself when omitted")
	logFile := flag.String("log", "", "write a log to this `file`")
	hints := flag.Bool("inlay-hints", false, "show the types of variables in the code, like the inlayHints option")
	showVersion := flag.Bool("version", false, "print the version and exit")
	flag.Bool("stdio", true, "use standard input and output, the only way there is")
	flag.Parse()
	if *showVersion {
		fmt.Println("vlupus version " + version())
		return
	}
	var out io.Writer = os.Stderr
	if *logFile != "" {
		f, err := os.OpenFile(*logFile, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644)
		if err != nil {
			fmt.Fprintln(os.Stderr, "vlupus:", err)
			os.Exit(2)
		}
		defer f.Close()
		out = f
	}
	s := server.New(lsp.NewConn(os.Stdin, os.Stdout), log.New(out, "", log.LstdFlags|log.Lmicroseconds), version(), server.Options{VRoot: *vroot, InlayHints: *hints})
	if err := s.Run(); err != nil {
		fmt.Fprintln(os.Stderr, "vlupus:", err)
		os.Exit(1)
	}
}
