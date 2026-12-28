<img src="assets/icon.svg" width="64" height="64" alt="">

# vlupus

A language server for [V](https://vlang.io), written in Go and without dependencies. It
analyzes the code by itself: the V compiler is only run to format, never while you type.

## What it does

- Errors and warnings as you type, for the files that are open and those that depend on them
- Completion, with imports added when needed, and signature help
- Hover, go to definition, to type definition and to implementations
- References, highlights and rename across the whole project
- Quick fixes, listed below
- Symbols of the file and of the project, folding and semantic colors
- Types shown in the code (off by default)
- Formatting, through `v fmt`

When it cannot be certain of a type it says nothing, instead of guessing. An error it
reports should always be one that V reports too, except in generic functions that nobody
calls: V does not check those.

Rename analyzes the program again with the changes made before it answers. It refuses if
any name would mean something else, and tells you which places it left alone because it
could not be certain about them, such as those in generic code, SQL or templates.

### Quick fixes

- Add a missing import or remove an unused one, and organize all the imports of a file
- Handle an error or a missing value: with `!` or `?`, with an `or` block, or by letting
  the function around return it as well
- Declare with `mut` a variable, a parameter or a field, and pass it as `mut` in the calls
- Add the branches that a `match` lacks, or the fields that a struct requires
- Capture a variable in a closure, and swap `=` and `:=`

Each one is tried before it is offered: the problem has to be gone, and no other may have
come in its place. The only exception are the errors that a missing import or declaration
was hiding.

## Install

Download it from the [releases](https://github.com/MARCROCK22/vlupus/releases), or build it
with Go 1.27 or newer:

    go install github.com/MARCROCK22/vlupus@latest

V has to be installed. The server looks for it in the `vroot` option, then in the variables
`VROOT`, `VEXE` and `VLS_V_COMMAND`, and then in the `PATH`. Inside a copy of the source code
of V it uses that copy.

## Editors

**VS Code**, with the official V extension:

```json
{
  "v.vls.command": "/path/to/vlupus",
  "v.vls.args": ["-inlay-hints"]
}
```

**Neovim** 0.11 or newer:

```lua
vim.lsp.config('vlupus', {
  cmd = { '/path/to/vlupus' },
  filetypes = { 'v', 'vsh' },
  root_markers = { 'v.mod', '.git' },
})
vim.lsp.enable('vlupus')
```

**Helix**, in `languages.toml`:

```toml
[language-server.vlupus]
command = "/path/to/vlupus"

[[language]]
name = "v"
language-servers = ["vlupus"]
```

## Options

They go in the `initializationOptions` of the editor.

| Option | Default | Meaning |
| --- | --- | --- |
| `vroot` | found by itself | Folder where V is installed |
| `inlayHints` | `false` | Show the types of variables in the code |
| `semanticTokens` | `true` | Color names by what they mean |

`vlupus -help` lists the flags. `-log file` writes a log, useful to report a problem.

## Limits

- A file that has never been saved gets no help.
- V builds its formatter the first time and after each update, so that format can take a minute.
- Renaming a field also changes its name in JSON and in the database, unless an attribute sets it.
- Inside a generic function, what depends on `T` has no type.

## Development

    go test ./...
    VROOT=/path/to/v go test ./internal/ide
    go run ./cmd/vcheck /path/to/v/examples

The second command also tests every feature against the code of V itself, whole and damaged.
The third prints what the server would report about code that V accepts, where there should be
nothing.

| Package | Role |
| --- | --- |
| `internal/syntax` | Lexer and parser, which always produce a tree |
| `internal/project` | Where modules are and which files each target builds |
| `internal/sema` | Names, types and errors |
| `internal/cache` | Immutable snapshots of the project, analyzed on demand |
| `internal/ide` | What each editor feature answers |
| `internal/server`, `internal/lsp` | The protocol |

[The diagnosis of vls and gopls](docs/research/2026-12-27-diagnostico-vls-y-gopls.md) (in
Spanish) explains the reasons behind this design.

## License

[MIT](LICENSE)
