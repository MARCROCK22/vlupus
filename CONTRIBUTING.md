# Contributing

    go test ./...
    VROOT=/path/to/v go test ./internal/ide
    go run ./cmd/vcheck /path/to/v/examples

The second command also tests every feature against the code of V itself, whole and damaged,
and lets the V compiler judge the quick fixes. The third prints what the server would report
about code that V accepts, where there should be nothing.

| Folder | Role |
| --- | --- |
| `internal/syntax` | Lexer and parser, which always produce a tree |
| `internal/project` | Where modules are and which files each target builds |
| `internal/sema` | Names, types and errors |
| `internal/cache` | Immutable snapshots of the project, analyzed on demand |
| `internal/ide` | What each editor feature answers |
| `internal/server`, `internal/lsp` | The protocol |
| `editors/vscode` | The extension for VS Code |

## The extension

It needs [Bun](https://bun.sh). In `editors/vscode`:

    bun install
    bun run check
    bun run test
    bun run package

The last one builds a `.vsix` for this computer, with the server inside. Give it the names of
other platforms, such as `linux-x64`, to build theirs.

## Releases

Pushing a tag such as `v0.2.0` tests everything, publishes the binaries on GitHub and the
extension on the Marketplace. If the last part fails, run that job again: it only sends
what is missing.

Those who package vlupus without its Git history can set the version that it shows:

    go build -ldflags "-X main.release=1.2.3" .
