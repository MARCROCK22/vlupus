package server

import (
	"os/exec"
	"syscall"
)

// hideWindow keeps a console from flashing: the editor starts the server without
// one, and Windows would open it for the child.
func hideWindow(cmd *exec.Cmd) {
	const createNoWindow = 0x08000000
	cmd.SysProcAttr = &syscall.SysProcAttr{HideWindow: true, CreationFlags: createNoWindow}
}
