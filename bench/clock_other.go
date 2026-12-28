//go:build !windows

package main

import "time"

func now() time.Time { return time.Now() }

func since(t time.Time) time.Duration { return time.Since(t) }
