package lsp

import (
	"os"
	"syscall"
)

// widen makes room in a pipe for the longest answers. Otherwise the server has to stop
// and wait for the editor several times in each. It does nothing to other files.
func widen(f *os.File) {
	if c, err := f.SyscallConn(); err == nil {
		c.Control(func(fd uintptr) { syscall.Syscall(syscall.SYS_FCNTL, fd, syscall.F_SETPIPE_SZ, 1<<20) })
	}
}
