// Command vlupus is a language server for V. It speaks the Language Server Protocol
// over its standard input and output.
package main

import (
	"flag"
	"fmt"
	"io"
	"log"
	"os"
	"runtime"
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

// firstCollection is the size in MB that the heap reaches before garbage is collected
// for the first time.
const firstCollection = 48

// putOffCollection leaves the processors to the first answers. What a session reads when
// it starts is there to stay, and Go would look for garbage in it at 4 MB, at 8, at 16...
func putOffCollection() {
	if os.Getenv("GOGC") != "" {
		return
	}
	usual := debug.SetGCPercent(100 * firstCollection / 4)
	runtime.SetFinalizer(new([64]byte), func(*[64]byte) { debug.SetGCPercent(usual) })
}

func main() {
	putOffCollection()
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
