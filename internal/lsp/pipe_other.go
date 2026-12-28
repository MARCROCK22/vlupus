//go:build !linux

package lsp

import "os"

func widen(*os.File) {}
