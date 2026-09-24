{
  description = "Rocq/MathComp formalization of quantum optimal transport, importable as a flake";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = {
    self,
    nixpkgs,
    flake-utils,
  }:
    flake-utils.lib.eachDefaultSystem (
      system: let
        pkgs = import nixpkgs {
          inherit system;
          config.allowUnfree = true;
        };

        /*
        Use one coherent Coq/Rocq package set for the whole project.

        This is important: rocq (the compiler driver), coq-lsp, pet, and your
        Coq/Rocq libraries should all come from the same package set.
        */
        coqPackages = pkgs.coqPackages;

        /*
        The Coq/Rocq libraries QOT depends on, as a plain list.

        This same list backs both `rocqEnv` (the interactive dev shell) and
        the `qot` library derivation below (as `propagatedBuildInputs`), so a
        flake that imports `packages.default` from this repo automatically
        pulls in a matching set of dependencies without restating them.
        */
        qotDeps = with coqPackages; [
          # MathComp: finite-dimensional linear algebra (matrices, Hermitian/
          # sesquilinear forms, spectral theory) for density operators.
          mathcomp
          mathcomp-ssreflect
          mathcomp-algebra
          mathcomp-field
          mathcomp-finmap

          # MathComp-real-closed: R[i] complex numbers over a real closed
          # field, needed for a genuine numClosedFieldType.
          mathcomp-real-closed

          # MathComp-analysis: classical sets and extended reals (\bar R),
          # used to state the optimal transport cost as a genuine infimum.
          mathcomp-analysis

          # Gives Stdlib's R both a realType and an rcfType instance, so
          # R[i] is simultaneously algebraically closed (via real-closed)
          # and supports Dedekind-complete infima (via analysis).
          mathcomp-reals-stdlib

          # Reflexive ring/field/lra/nra tactics for MathComp structures.
          mathcomp-algebra-tactics
          mathcomp-zify

          hierarchy-builder
        ];

        /*
        The Coq/Rocq environment used for interactive work in this repo:
        rocq (rocq compile, rocq makefile, rocq top), coq-lsp, pet, and
        `qotDeps` — the same libraries the `qot` package below depends on.
        */
        rocqEnv = coqPackages.rocq-core.withPackages (ps:
          with ps; [stdlib coq-lsp] ++ qotDeps);

        /*
        The QOT library itself, as an installable Rocq package.

        Compiles `src/*.v` (per `_CoqProject`) and installs the resulting
        `.vo` files under `$out/lib/coq/<rocq-version>/user-contrib/QOT`,
        the layout `rocq-core.withPackages` expects. `propagatedBuildInputs`
        carries `qotDeps` along, so any flake that adds this package to its
        own `withPackages` list gets MathComp etc. for free — see the
        `packages.default` doc comment in this flake's README for the
        expected consumer usage.
        */
        qot = pkgs.stdenv.mkDerivation {
          pname = "coq-mechanizing-quantum-optimal-transport";
          version = "0.1.0";

          src = pkgs.lib.fileset.toSource {
            root = ./.;
            fileset = pkgs.lib.fileset.unions [./src ./_CoqProject];
          };

          nativeBuildInputs = [pkgs.which];
          buildInputs = [coqPackages.rocq-core] ++ qotDeps;
          propagatedBuildInputs = qotDeps;

          enableParallelBuilding = true;

          buildPhase = ''
            runHook preBuild
            rocq makefile -f _CoqProject -o CoqMakeFile
            make -f CoqMakeFile -j''${NIX_BUILD_CORES:-1}
            runHook postBuild
          '';

          installPhase = ''
            runHook preInstall
            make -f CoqMakeFile install \
              COQLIBINSTALL=$out/lib/coq/${coqPackages.rocq-core.rocq-version}/user-contrib
            runHook postInstall
          '';

          meta = with pkgs.lib; {
            description = "Rocq/MathComp formalization of quantum optimal transport";
            homepage = "https://github.com/BenjaminCB/mechanizing-quantum-optimal-transport";
            license = licenses.gpl3Plus;
            platforms = coqPackages.rocq-core.meta.platforms;
          };
        };

        coqLspExtension = pkgs.vscode-utils.buildVscodeMarketplaceExtension {
          mktplcRef = {
            name = "coq-lsp";
            publisher = "ejgallego";
            version = "0.2.4";
            hash = "sha256-s2f2i3sNZ3EdCHDgkYPPiXDp25cViAZy+DpnDxfWaSo=";
          };
        };

        wasmWasiCoreExtension =
          pkgs.vscode-utils.buildVscodeMarketplaceExtension
          {
            mktplcRef = {
              name = "wasm-wasi-core";
              publisher = "ms-vscode";
              version = "1.0.2";
              hash = "sha256-hrzPNPaG8LPNMJq/0uyOS8jfER1Q0CyFlwR42KmTz8g=";
            };
          };

        vscode = pkgs.vscode-with-extensions.override {
          vscode = pkgs.vscode;
          vscodeExtensions = [
            wasmWasiCoreExtension
            coqLspExtension
            pkgs.vscode-extensions.vscodevim.vim
          ];
        };

        settingsJson = builtins.toJSON {
          "coq-lsp.path" = "${rocqEnv}/bin/coq-lsp";
          "coq-lsp.args" = [];
          "coq-lsp.check_only_on_request" = true;
          "coq-lsp.check_on_scroll" = true;
          "coq-lsp.completion.unicode.enabled" = "off";
          "coq-lsp.eager_diagnostics" = true;
          "coq-lsp.goal_after_tactic" = false;
          "coq-lsp.show_coq_info_messages" = false;
          "coq-lsp.show_goals_on" = 3;
          "coq-lsp.trace.server" = "off";
          "files.exclude" = {
            "**/*.vo" = true;
            "**/*.vok" = true;
            "**/*.vos" = true;
            "**/*.glob" = true;
            "**/*.aux" = true;
          };
        };

        /*
        MCP server wrapper.

        This makes sure rocq-mcp sees the same rocq, coq-lsp, pet,
        and Coq libraries as the rest of the dev shell. .mcp.json and
        .codex/config.toml refer to this command by name, so any agent
        started from the dev shell picks it up without further setup.
        */
        rocqMcp = pkgs.writeShellApplication {
          name = "rocq-mcp";

          runtimeInputs = [
            pkgs.uv
            pkgs.git
            pkgs.dune_3
            rocqEnv
          ];

          text = ''
            export ROCQ_WORKSPACE="''${ROCQ_WORKSPACE:-$PWD}"

            exec uvx \
              --from git+https://github.com/LLM4Rocq/rocq-mcp \
              rocq-mcp "$@"
          '';
        };
      in {
        packages.default = qot;
        packages.qot = qot;

        checks.qot = qot;

        devShells.default = pkgs.mkShell {
          packages = [
            vscode

            rocqEnv
            rocqMcp

            pkgs.just
            pkgs.uv
            pkgs.git
            pkgs.dune_3
            pkgs.ripgrep
            pkgs.jq
            pkgs.nodejs_22
          ];

          shellHook = ''
                        mkdir -p .vscode

                        cat > .vscode/settings.json <<'JSON'
            ${settingsJson}
            JSON

                        echo "Wrote .vscode/settings.json"
                        echo "Welcome to rocq dev shell"

                        echo "rocq:      $(command -v rocq || true)"
                        echo "coq-lsp:   $(command -v coq-lsp || true)"
                        echo "pet:       $(command -v pet || true)"
                        echo "rocq-mcp:  $(command -v rocq-mcp || true)"
                        echo "just:      $(command -v just || true)"
          '';
        };
      }
    );
}
