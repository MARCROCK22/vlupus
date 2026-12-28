<h1>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <img src="assets/logo-light.svg" height="88" alt="vlupus">
  </picture>
</h1>

A fast language server for [V](https://vlang.io). It understands the code by itself, without
running the compiler while you type.

<img src="editors/vscode/screenshot.png" width="860" alt="Errors in V code, and two quick fixes for a match that lacks a branch">

- **Errors as you type**, in the open files and in those that depend on them
- **Quick fixes** for imports, unhandled errors, `mut`, `match`, struct fields and more
- **Completion** that adds the imports it needs, and signature help
- **Navigation**: definitions, implementations, references and symbols
- **Rename** across the project, refused if any name would change its meaning
- **Formatting** with `v fmt`, semantic colors and, if you want them, inlay hints

When it is not certain of something it says nothing. If it reports an error, V should too.

## Install

You need [V](https://github.com/vlang/v#installing-v-from-source) installed.

### VS Code

Install [vlupus](https://marketplace.visualstudio.com/items?itemName=MARCROCK22.vlupus) from
the Marketplace. The server comes with it.

### Other editors

Download the server from the [releases](https://github.com/MARCROCK22/vlupus/releases), or
build it with Go 1.27 or newer:

    go install github.com/MARCROCK22/vlupus@latest

With Nix, this repository is a flake:

    nix profile add github:MARCROCK22/vlupus

**Neovim** 0.11 or newer:

```lua
vim.lsp.config('vlupus', {
  cmd = { 'vlupus' },
  filetypes = { 'v', 'vsh' },
  root_markers = { 'v.mod', '.git' },
})
vim.lsp.enable('vlupus')
```

**Helix**, in `languages.toml`:

```toml
[language-server.vlupus]
command = "vlupus"

[[language]]
name = "v"
language-servers = ["vlupus"]
```

## Options

Editors send them as `initializationOptions`. In VS Code they are in the settings.

| Option | Default | Meaning |
| --- | --- | --- |
| `vroot` | found by itself | Folder where V is installed |
| `inlayHints` | `false` | Show the types of variables in the code |
| `semanticTokens` | `true` | Color names by what they mean |

V is looked for in `VROOT`, `VEXE`, `VLS_V_COMMAND` and the `PATH`, in that order.

## Limits

- A file that has never been saved gets no help.
- V builds its formatter the first time and after each update, so that format can take a minute.
- Renaming a field also changes its name in JSON and in the database, unless an attribute sets it.
- Inside a generic function, what depends on `T` has no type.

## Contributing

[CONTRIBUTING.md](CONTRIBUTING.md) explains how the code is organized and tested.

## License

[MIT](LICENSE)
