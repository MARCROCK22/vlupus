package main

import (
	"time"
	"unsafe"
)

// time.Now only tells apart half milliseconds on Windows.
var (
	counter   = k32.NewProc("QueryPerformanceCounter")
	frequency = k32.NewProc("QueryPerformanceFrequency")
	freq, c0  int64
	t0        = time.Now().Round(0)
)

func init() {
	frequency.Call(uintptr(unsafe.Pointer(&freq)))
	counter.Call(uintptr(unsafe.Pointer(&c0)))
}

func now() time.Time {
	var c int64
	counter.Call(uintptr(unsafe.Pointer(&c)))
	return t0.Add(time.Duration(float64(c-c0) / float64(freq) * 1e9))
}

func since(t time.Time) time.Duration { return now().Sub(t) }
