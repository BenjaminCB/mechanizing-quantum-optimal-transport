# Mechanizing quantum optimal transport

A Rocq/MathComp formalization of quantum optimal transport, starting from
Müller-Hermès, ["On the monotonicity of a quantum optimal transport
cost"](https://arxiv.org/abs/2211.11713) (PDF in `docs/papers/`). See
`docs/foundations.md` for what has been formalized so far and why.

Built on a Nix dev shell for Rocq development, wired for both interactive
proof work in VS Code and for coding agents (Claude Code, Codex) through
MCP.

## Getting started

```sh
direnv allow      # or: nix develop
just build
```

`just --list` shows every recipe. `just build` regenerates `CoqMakeFile` from
`_CoqProject` and compiles, so a newly added file is picked up without a manual
step.

## Using QOT as a library in another flake

This flake exposes the development as an installable Rocq package,
`packages.<system>.default` (logical library name `QOT`, so proofs import it
with `From QOT Require Import ...`). It carries its MathComp dependencies as
`propagatedBuildInputs`, so a consumer only needs to list the QOT package
itself:

```nix
{
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    qot.url = "github:BenjaminCB/mechanizing-quantum-optimal-transport";
  };

  outputs = {nixpkgs, qot, ...}: let
    system = "x86_64-linux";
    pkgs = import nixpkgs {inherit system;};
  in {
    devShells.${system}.default = pkgs.mkShell {
      packages = [
        (pkgs.coqPackages.rocq-core.withPackages (ps:
          [ps.stdlib qot.packages.${system}.default]))
      ];
    };
  };
}
```

`ps.stdlib` and `qot.packages.${system}.default` are just entries in the list
`withPackages` takes — the QOT package does not need to come from the same
`coqPackages` set, and its own `propagatedBuildInputs` (MathComp,
`mathcomp-analysis`, `hierarchy-builder`, ...) are pulled in transitively.
`nix build .#qot` builds the library standalone.

## Important

The development shell uses the `coq-lsp` VS Code extension and language server.
It reads `_CoqProject` for the project load path and checks documents
incrementally.

The current version of the tooling does not load `_RocqProject`, so the project
manifest keeps the old Coq names (`_CoqProject`, `CoqMakeFile`).

The Nix shell regenerates `.vscode/settings.json` on every entry. Make
persistent editor configuration changes in `settingsJson` in `flake.nix`, not in
the generated file.

## What is included

- A VS Code installation with `coq-lsp` configured for lazy incremental
  checking. Move the cursor to a proof sentence to display its goal state.
- A `justfile` with `generate`, `build`, `clean`, and `rebuild`.
- A `rocq-mcp` wrapper on `PATH` that runs the
  [rocq-mcp](https://github.com/LLM4Rocq/rocq-mcp) server against the same
  `coqc`, `coq-lsp`, `pet`, and libraries as the rest of the shell.
- MCP configuration for both agents, so no per-user setup is needed:
  `.mcp.json` for Claude Code (with `.claude/settings.json` enabling the servers
  and raising the MCP timeouts) and `.codex/config.toml` for Codex. Both declare
  the `rocq` server and a `local-rag` server that indexes `docs/`.
- `AGENTS.md` with the working rules agents should follow in this repository.
- MathComp (`ssreflect`, `algebra`, `field`, `finmap`), MathComp-real-closed
  (complex numbers), MathComp-Analysis (classical sets, extended reals) and
  MathComp-reals-stdlib in `rocqEnv`, plus the `mathcomp-algebra-tactics`/
  `mathcomp-zify` reflexive tactics — see `docs/foundations.md` for why
  these and not [CoqQ](https://github.com/coq-quantum/CoqQ).

The shell deliberately does **not** install Claude Code or Codex; bring your own
installation. Further libraries (Equations, Coquelicot, ...) can still be added
to `rocqEnv` in `flake.nix` — the list of the usual suspects is in a comment
right above it — then re-enter the dev shell.
