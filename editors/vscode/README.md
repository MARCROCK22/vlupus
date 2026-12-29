# vlupus

Fast language support for [V](https://vlang.io). Install it and open a `.v` file: the server
comes with the extension, and there is nothing to configure.

![Errors in V code, and two quick fixes for a match that lacks a branch](https://raw.githubusercontent.com/MARCROCK22/vlupus/master/editors/vscode/screenshot.png)

- **Errors as you type**, without running the compiler
- **Quick fixes** (`Ctrl+.`) for imports, unhandled errors, `mut`, `match`, struct fields and more, and an action that fills in a struct
- **Completion** that puts first what fits, writes values, loops and other code (`items.for!`) and adds the imports it needs, and signature help
- **Navigation**: definitions, implementations, references and symbols
- **Rename** across the project, refused if any name would change its meaning
- **Formatting** with `v fmt` when you save, semantic colors and inlay hints

When it is not certain of something it says nothing. If it reports an error, V should too, but for a
few names that do not exist and that V lets pass.

You need [V](https://github.com/vlang/v#installing-v-from-source) installed.

## Settings

| Setting | Default | Meaning |
| --- | --- | --- |
| `vlupus.inlayHints` | `false` | Show the types of variables in the code |
| `vlupus.placeholders` | `false` | Complete a call with the name and the type of each argument in its place |
| `vlupus.vroot` | found by itself | Folder where V is installed |
| `vlupus.path` | the one it comes with | Another server to run |

To stop formatting when you save:

```json
"[v]": { "editor.formatOnSave": false }
```

## With the official V extension

You can keep both. That one starts a language server too, so vlupus offers to turn it off:
otherwise each error would appear twice.

## Problems

Run **vlupus: Show log** and [open an issue](https://github.com/MARCROCK22/vlupus/issues) with
the code that fails. **vlupus: Restart server** starts it again.
