package main

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"
	"unsafe"
)

// job is the process group of the server and the compilers that it runs. Those that
// come and go between two looks at them are only seen in the CPU time.
type job struct {
	pid int

	mu   sync.Mutex
	seen map[int]bool
	most float64 // memory of the children, at its peak
}

func prepare(cmd *exec.Cmd) { cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true} }

func newJob(pid int) *job { return &job{pid: pid, seen: map[int]bool{}} }

// environment is what a server sees: a home of its own, and V.
func environment(home string) []string {
	return []string{"PATH=" + os.Getenv("VROOT") + ":/usr/local/bin:/usr/bin:/bin", "HOME=" + home, "LANG=C.UTF-8",
		"TMPDIR=" + filepath.Join(home, "tmp"), "VTMP=" + filepath.Join(home, "tmp"), "XDG_CACHE_HOME=" + filepath.Join(home, "cache"),
		"XDG_CONFIG_HOME=" + filepath.Join(home, "config"), "VMODULES=" + filepath.Join(home, "vmodules")}
}

// cpuOf is the time that a live process has used, to the nanosecond.
func cpuOf(pid int) time.Duration {
	var ts syscall.Timespec
	syscall.Syscall(syscall.SYS_CLOCK_GETTIME, uintptr(^pid<<3|2), uintptr(unsafe.Pointer(&ts)), 0)
	return time.Duration(ts.Nano())
}

// reaped is the time of the children that have ended, in hundredths of a second.
func reaped(pid int) time.Duration {
	b, _ := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
	f := strings.Fields(string(b[bytes.LastIndexByte(b, ')')+1:]))
	if len(f) < 15 {
		return 0
	}
	user, _ := strconv.Atoi(f[13])
	system, _ := strconv.Atoi(f[14])
	return time.Duration(user+system) * 10 * time.Millisecond
}

func children(pid int) (out []int) {
	lists, _ := filepath.Glob(fmt.Sprintf("/proc/%d/task/*/children", pid))
	for _, l := range lists {
		b, _ := os.ReadFile(l)
		for _, w := range strings.Fields(string(b)) {
			c, _ := strconv.Atoi(w)
			out = append(append(out, c), children(c)...)
		}
	}
	return out
}

func (j *job) cpu() (time.Duration, uint32) {
	j.mu.Lock()
	defer j.mu.Unlock()
	total, mem := cpuOf(j.pid)+reaped(j.pid), 0.0
	for _, c := range children(j.pid) {
		j.seen[c] = true
		total += cpuOf(c) + reaped(c)
		mem += status(c, "VmRSS")
	}
	j.most = max(j.most, mem)
	return total, uint32(1 + len(j.seen))
}

func status(pid int, key string) float64 {
	b, _ := os.ReadFile(fmt.Sprintf("/proc/%d/status", pid))
	_, v, ok := strings.Cut(string(b), key+":")
	if !ok {
		return 0
	}
	kb, _ := strconv.Atoi(strings.Fields(v)[0])
	return float64(kb) / 1024
}

// peak is the most memory resident at once in the server, and in its children.
func (j *job) peak() float64 { return status(j.pid, "VmHWM") + j.most }

// ws is the memory in use by the server alone, now and at most.
func (j *job) ws() (now, most float64) { return status(j.pid, "VmRSS"), status(j.pid, "VmHWM") }

func (j *job) kill() { syscall.Kill(-j.pid, syscall.SIGKILL) }
