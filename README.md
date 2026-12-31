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
- **Quick fixes** for imports, unhandled errors, `mut`, `match`, struct fields and more, and an action that fills in a struct
- **Completion** that puts first what fits, writes values, loops and other code (`items.for!`) and adds the imports it needs, and signature help
- **Navigation**: definitions, implementations, references and symbols
- **Rename** across the project, refused if any name would change its meaning, with a note if databases may keep the old one
- **Queries in `sql`** with their columns known, and a warning for those that V would leave out without telling
- **Formatting** with `v fmt`, semantic colors and, if you want them, inlay hints

When it is not certain of something it says nothing. If it reports an error, V should too, but for a
few names that do not exist and that V lets pass.

## Speed

vlupus next to [vpls](https://github.com/plos-clan/vpls) 0.2.0, which came closest to it among
the other V servers we tried:

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="bench/charts/vrepo-dark.svg">
  <img src="bench/charts/vrepo-light.svg" width="860" alt="In the repository of V, vlupus takes from 4% to 98% of the time of vpls, and 69% of its memory">
</picture>

<details>
<summary>The same in two smaller projects</summary>
<br>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="bench/charts/vlssrc-dark.svg">
  <img src="bench/charts/vlssrc-light.svg" width="860" alt="In the code of vls, vlupus takes from 8% to 97% of the time of vpls, except for the symbols of a file, where they tie, and 62% of its memory">
</picture>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="bench/charts/veyfert-dark.svg">
  <img src="bench/charts/veyfert-light.svg" width="860" alt="In veyfert, vlupus takes from 4% to 83% of the time of vpls, and 62% of its memory">
</picture>

</details>

These are medians of vlupus 0.4.0 on the Linux machines of GitHub Actions, in December 2026. The
first answer is the one after opening a project that the server had already seen. The program that
measures is in [`bench`](bench).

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
| `placeholders` | `false` | Complete a call with the name and the type of each argument in its place |
| `semanticTokens` | `true` | Color names by what they mean |

If an open folder is in the source code of V, that is the V that counts. If not, it is looked for in
`VROOT`, `VEXE`, `VLS_V_COMMAND` and the `PATH`, in that order.

## Limits

- A file that has never been saved gets no help.
- V builds its formatter the first time and after each update, so that format can take a minute.
- Renaming a field also changes its name in JSON and in the database, unless an attribute sets it.
- Inside a generic function, what depends on `T` has no type unless `[T Foo]` or `$if T is Foo` says what it is.
- A generic function without constraints is checked with the types that its own file calls it with, not with those of other files.

## Contributing

[CONTRIBUTING.md](CONTRIBUTING.md) explains how the code is organized and tested.

## License

[MIT](LICENSE)
