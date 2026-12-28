package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"syscall"
	"time"
	"unsafe"
)

// A job of Windows holds the server and the compilers that it runs, and accounts for all of them.
var (
	k32       = syscall.NewLazyDLL("kernel32.dll")
	createJob = k32.NewProc("CreateJobObjectW")
	assign    = k32.NewProc("AssignProcessToJobObject")
	query     = k32.NewProc("QueryInformationJobObject")
	killJob   = k32.NewProc("TerminateJobObject")
	memInfo   = k32.NewProc("K32GetProcessMemoryInfo")
)

type job struct{ h, p uintptr }

func prepare(*exec.Cmd) {}

// environment is what a server sees: a home of its own, and V.
func environment(home string) []string {
	return []string{"SystemRoot=" + os.Getenv("SystemRoot"), "SystemDrive=C:", "ComSpec=" + os.Getenv("ComSpec"), "NUMBER_OF_PROCESSORS=" + os.Getenv("NUMBER_OF_PROCESSORS"), "PROCESSOR_ARCHITECTURE=AMD64",
		"PATHEXT=.COM;.EXE;.BAT;.CMD", "PATH=C:\\v;C:\\msys64\\ucrt64\\bin;C:\\Windows\\System32;C:\\Windows",
		"USERPROFILE=" + home, "HOME=" + home, "HOMEDRIVE=C:", "HOMEPATH=" + home[2:], "LOCALAPPDATA=" + filepath.Join(home, "local"), "APPDATA=" + filepath.Join(home, "roaming"),
		"TEMP=" + filepath.Join(home, "tmp"), "TMP=" + filepath.Join(home, "tmp"), "VMODULES=" + filepath.Join(home, "vmodules")}
}

func newJob(pid int) *job {
	h, _, _ := createJob.Call(0, 0)
	p, err := syscall.OpenProcess(0x1F0FFF, false, uint32(pid))
	if err != nil {
		panic(err)
	}
	if ok, _, err := assign.Call(h, uintptr(p)); ok == 0 {
		panic(err)
	}
	return &job{h, uintptr(p)}
}

type accounting struct {
	User, Kernel, PeriodUser, PeriodKernel int64
	Faults, Total, Active, Terminated      uint32
}

func (j *job) cpu() (time.Duration, uint32) {
	var a accounting
	query.Call(j.h, 1, uintptr(unsafe.Pointer(&a)), unsafe.Sizeof(a), 0)
	return time.Duration(a.User+a.Kernel) * 100, a.Total
}

type limits struct {
	PerProcess, PerJob int64
	Flags              uint32
	MinWS, MaxWS       uintptr
	ActiveLimit        uint32
	Affinity           uintptr
	Priority, Sched    uint32
	IO                 [6]uint64
	ProcMem, JobMem    uintptr
	PeakProc, PeakJob  uintptr
}

// peak is the most memory committed at once by the server and its children.
func (j *job) peak() float64 {
	var l limits
	query.Call(j.h, 9, uintptr(unsafe.Pointer(&l)), unsafe.Sizeof(l), 0)
	return float64(l.PeakJob) / (1 << 20)
}

// ws is the memory in use by the server alone, now and at most.
func (j *job) ws() (now, most float64) {
	var c struct {
		CB, Faults                                     uint32
		PeakWS, WS, A, B, C, D, Pagefile, PeakPagefile uintptr
	}
	c.CB = uint32(unsafe.Sizeof(c))
	memInfo.Call(j.p, uintptr(unsafe.Pointer(&c)), uintptr(c.CB))
	return float64(c.WS) / (1 << 20), float64(c.PeakWS) / (1 << 20)
}

func (j *job) kill() { killJob.Call(j.h, 1) }
