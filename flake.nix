{
  description = "SpecAMQP — lock-pinned Lean environment for the AMQP 1.0 specification";

  # Lean and mathlib are pinned to this repository's own Lean 4.35.0 closure.
  # TemperMint, the downstream implementation work, remains at its Lean 4.31
  # pin (`../TemperMint/toolchain/pins.toml`), so the two toolchains diverge:
  # the specification's modules cannot be required by that downstream proof
  # work until TemperMint moves or pins an older SpecAMQP revision. The values
  # are repeated literally here because Nix only sees files tracked by Git, and
  # `toolchain/downstream-pins.toml` records TemperMint's values so the
  # divergence stays explicit.
  #
  # This repository needs no Rust, Charon or Aeneas: the Rust implementation and
  # its extraction belong to TemperMint.
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/b3d51a0365f6695e7dd5cdf3e180604530ed33b4";

    # The RabbitMQ 4.3.1 server used only by the additive `rabbitmq-server`
    # package output and the `rabbitmq-smoke` dev shell. The repository's main
    # nixpkgs pin predates 4.3.1; this input is locked separately and does not
    # change the existing shells or packages.
    nixpkgs-rabbitmq.url = "github:NixOS/nixpkgs/151fa4e8ddfdd8dd25d945ad94ed54a13de9f6e4";

    mathlib = {
      url = "github:leanprover-community/mathlib4/56a005855ea17e0b0958f73ec801ae140b0a1679";
      flake = false;
    };
    batteries = {
      url = "github:leanprover-community/batteries/66e469188fe07963e5cf666c7d4433f45b8131c5";
      flake = false;
    };
    quote4 = {
      url = "github:leanprover-community/quote4/dce0ad79c486cb1fb504af04f953c3466b0c6db8";
      flake = false;
    };
    aesop = {
      url = "github:leanprover-community/aesop/4a174c490d8707121c4a9290800489f105d85e07";
      flake = false;
    };
    proofwidgets = {
      url = "github:leanprover-community/ProofWidgets4/df72b022e558978a1c50264cfc4d7fec86fa8e04";
      flake = false;
    };
    importGraph = {
      url = "github:leanprover-community/import-graph/a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93";
      flake = false;
    };
    leanSearchClient = {
      url = "github:leanprover-community/LeanSearchClient/d6b4c7be5be75ec4917c873ac50c756dc1436372";
      flake = false;
    };
    plausible = {
      url = "github:leanprover-community/plausible/dfa4f38190d07c37e315953e08b90fe2d95b3c24";
      flake = false;
    };
    lean4cli = {
      url = "github:leanprover/lean4-cli/c24fe6078c630e89b489bffe59b3e20ac30d12c8";
      flake = false;
    };

    # The LeanIn runtime package v0.34.0 and the sc_tls session bridge v0.9.0
    # (the package requires both directly; LeanIn 0.34 declares only its
    # sibling leanin-core). These are the upstream release commits;
    # `flake.lock` records them, and the shells materialise the trees so the
    # package builds offline.
    leanin = {
      url = "github:scidonia/leanin/49e73fd50da0d53ab2f9dbf07b659b24ef84397d";
      flake = false;
    };
    sc_tls = {
      url = "github:scidonia/sc-tls-lean/d6496a88f9a08288b9fb418a40144095175deb86";
      flake = false;
    };
  };

  outputs =
    {
      self,
      nixpkgs,
      nixpkgs-rabbitmq,
      mathlib,
      batteries,
      quote4,
      aesop,
      proofwidgets,
      importGraph,
      leanSearchClient,
      plausible,
      lean4cli,
      leanin,
      sc_tls,
      ...
    }:
    let
      system = "x86_64-linux";

      pkgs = import nixpkgs { inherit system; };
      rabbitmqPkgs = import nixpkgs-rabbitmq { inherit system; };

      # Lean `v4.35.0`, the toolchain the pinned mathlib revision expects. The
      # release tarball is pinned by SHA-256 rather than installed through elan:
      # elan resolves `lean-toolchain` by downloading from the network, which an
      # offline acceptance run may not do.
      leanDistribution = pkgs.stdenv.mkDerivation {
        pname = "lean4";
        version = "4.35.0";

        src = pkgs.fetchurl {
          url = "https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst";
          hash = "sha256-colZekRUMkbJInuMrlAXZ+CVzhf21Ei5X8So3Jcmj20=";
        };

        nativeBuildInputs = [
          pkgs.autoPatchelfHook
          pkgs.zstd.bin
        ];
        buildInputs = [ pkgs.stdenv.cc.cc.lib ];

        sourceRoot = "lean-4.35.0-linux";
        dontConfigure = true;
        dontBuild = true;

        installPhase = ''
          runHook preInstall
          mkdir -p $out
          cp -r . $out/
          runHook postInstall
        '';
      };

      # The pinned mathlib closure, materialised so that Lake resolves it
      # without network access.
      #
      # Lake refuses a git dependency that is not a Git repository, so each
      # materialised source gets a local repository whose commit ids are
      # deterministic (fixed author, committer and dates); the upstream
      # revision and content hash of every source stay in `flake.lock`. The
      # manifest Lake reads is mathlib's own committed
      # `lake-manifest.json`, retargeted at these copies: mathlib's requires
      # then resolve locally instead of being fetched.
      #
      # The specification's mathlib imports are compiled here so that the store
      # path carries their `.olean` files. Every later build is offline and
      # starts from compiled dependencies rather than recompiling a mathlib
      # cone. `--no-cache` keeps the build from consulting a remote cache.
      leanWorkspace = pkgs.stdenv.mkDerivation {
        pname = "specamqp-lean-workspace";
        version = "1";

        nativeBuildInputs = [
          leanDistribution
          pkgs.git
          pkgs.python3
        ];

        dontUnpack = true;
        # The workspace carries prebuilt `.olean` artifacts; leave them alone.
        dontStrip = true;
        dontFixup = true;

        buildPhase = ''
          runHook preBuild
          export HOME="$TMPDIR"
          mkdir -p workspace/.lake/packages

          materialise_dependency() {
            local name="$1" source="$2" target="workspace/.lake/packages/$1"
            cp -r "$source" "$target"
            chmod -R u+w "$target"
            git -C "$target" init -q -b main
            git -C "$target" add -A
            GIT_AUTHOR_DATE="2000-01-01T00:00:00+0000" \
            GIT_COMMITTER_DATE="2000-01-01T00:00:00+0000" \
              git -C "$target" \
                -c user.name="SpecAMQP pin" \
                -c user.email="pins@specamqp.invalid" \
                commit -q -m "SpecAMQP: pinned dependency source"
          }

          materialise_dependency mathlib ${mathlib}
          materialise_dependency batteries ${batteries}
          materialise_dependency Qq ${quote4}
          materialise_dependency aesop ${aesop}
          materialise_dependency proofwidgets ${proofwidgets}
          materialise_dependency importGraph ${importGraph}
          materialise_dependency LeanSearchClient ${leanSearchClient}
          materialise_dependency plausible ${plausible}
          materialise_dependency Cli ${lean4cli}

          # The specification's own package: mathlib is a path dependency, and
          # every transitive dependency is materialised above.
          cat > workspace/lakefile.lean <<'LAKEFILE'
          import Lake
          open Lake DSL

          require mathlib from "./.lake/packages/mathlib"

          package specamqp

          @[default_target] lean_lib Prewarm
          LAKEFILE

          mkdir -p workspace/Prewarm
          cat > workspace/Prewarm.lean <<'PREWARM'
          /-
          The specification's mathlib surface, compiled into this store path so
          that offline builds start from compiled dependencies. Keep this list to
          what `lean/Spec` actually imports: the point is a small, reviewable
          prewarm, not a mathlib build.
          -/
          import Mathlib.Algebra.BigOperators.Group.List.Basic
          import Mathlib.Algebra.Order.BigOperators.Group.List
          import Mathlib.Data.List.Basic
          PREWARM

          cp ${mathlib}/lake-manifest.json workspace/lake-manifest.json
          chmod -R u+w workspace
          python3 - <<'PY'
          import json, subprocess

          path = "workspace/lake-manifest.json"
          with open(path) as handle:
              manifest = json.load(handle)

          manifest["name"] = "specamqp"
          for entry in manifest["packages"]:
              entry["inherited"] = True
              repo = "workspace/.lake/packages/%s" % entry["name"]
              entry["rev"] = subprocess.check_output(
                  ["git", "-C", repo, "rev-parse", "HEAD"], text=True
              ).strip()
          manifest["packages"].append({
              "type": "path",
              "scope": "",
              "name": "mathlib",
              "manifestFile": "lake-manifest.json",
              "inherited": False,
              "dir": "./.lake/packages/mathlib",
              "configFile": "lakefile.lean",
          })
          with open(path, "w") as handle:
              json.dump(manifest, handle, indent=1)
          PY

          ( cd workspace && lake build --no-cache Prewarm )

          runHook postBuild
        '';

        installPhase = ''
          runHook preInstall
          mkdir -p $out
          cp -r workspace/. $out/
          runHook postInstall
        '';
      };

      # Lake reads the `HEAD` of every materialised dependency through `git`.
      # The prewarmed workspace lives in the read-only store, so git's ownership
      # check reports it as a dubious repository and Lake would try to re-fetch
      # it. Mark exactly those trees as trusted instead of weakening the check
      # globally.
      leanWorkspaceGitSafeDirectory =
        let
          repositories = map (name: "${leanWorkspace}/.lake/packages/${name}") [
            "mathlib"
            "batteries"
            "Qq"
            "aesop"
            "proofwidgets"
            "importGraph"
            "LeanSearchClient"
            "plausible"
            "Cli"
          ];
          entries = pkgs.lib.imap0
            (index: path: [
              {
                name = "GIT_CONFIG_KEY_${toString index}";
                value = "safe.directory";
              }
              {
                name = "GIT_CONFIG_VALUE_${toString index}";
                value = path;
              }
            ])
            repositories;
        in
        pkgs.lib.listToAttrs (pkgs.lib.concatLists entries)
        // {
          GIT_CONFIG_COUNT = toString (builtins.length repositories);
        };

      mkLeanShell =
        {
          name,
          nativePackages ? [ ],
        }:
        pkgs.mkShell {
          inherit name;

          packages = [
            leanDistribution
            leanWorkspace
            pkgs.git
            pkgs.python3
          ] ++ nativePackages;

          env = leanWorkspaceGitSafeDirectory // {
            SPECAMQP_LEAN_TOOLCHAIN = "leanprover/lean4:v4.35.0";
            SPECAMQP_MATHLIB_REVISION = "56a005855ea17e0b0958f73ec801ae140b0a1679";

            # The prewarmed workspace the shell provisions from: a store path,
            # so nothing is fetched.
            SPECAMQP_LEAN_WORKSPACE = "${leanWorkspace}";

            # The LeanIn and sc_tls sources at the revisions in `flake.lock`.
            # The shell copies them into the package's configured path
            # dependencies; every byte comes from these store paths, so the
            # copies are the locked sources and nothing is fetched. The LeanIn
            # tree includes its sibling `leanin-core` package. These are
            # sources only: the `leanin` shell adds the native inputs.
            SPECAMQP_LEANIN_SOURCE = "${leanin}";
            SPECAMQP_SC_TLS_SOURCE = "${sc_tls}";
          };

          shellHook = ''
          # The host may have an unrelated elan/lean on PATH; the pinned
          # toolchain must win, otherwise `lake` would resolve `lean-toolchain`
          # through elan and try to download a toolchain during an offline run.
          export PATH="${leanDistribution}/bin''${PATH:+:$PATH}"

          # Lean elaborates with every core it can find, which on a working
          # desktop starves interactive audio and editors for minutes at a time.
          # `lake` and `lean` are therefore wrapped to run under `nice -n 19` by
          # default. The wrapper execs the pinned binary by absolute path, so the
          # tool, its version, arguments, output and exit status are the pinned
          # ones and only the scheduling priority differs; elaboration then
          # consumes genuinely idle CPU and yields to anything interactive.
          #
          # Targets are written from `${leanDistribution}/bin`, never from a
          # `command -v` lookup. A lookup can return an exported shell function's
          # name, or some other host tool of the same name, and a wrapper built
          # from that re-enters itself instead of reaching the pinned binary.
          # Installation is all-or-nothing for the same kind of reason: a shell
          # that announces low-priority Lean and then runs it at normal priority
          # is reporting success for something it did not do.
          #
          # Applied to every command this shell runs, interactive or not. The
          # classification is per repository and rests on that repository's
          # evidence contract: nothing here compares a recorded environment.
          # `s0_lean_environment.sh` reads `lean --version` and the committed
          # Lake resolution manifest rather than executable-path identity, and
          # the wrapper execs the same pinned store binary unchanged, so what a
          # contract observes is unchanged by construction.
          # SPECAMQP_LEAN_NICE=0 is the only opt-out: set it before entering the
          # shell for a diagnostic or evidence shell that must see an unmodified
          # PATH.
          if [ "''${SPECAMQP_LEAN_NICE:-1}" != "0" ]; then
            spec_nice_dir="''${TMPDIR:-/tmp}/specamqp-lean-nice"
            spec_nice_failure=""
            mkdir -p "$spec_nice_dir" || spec_nice_failure="mkdir -p $spec_nice_dir"
            if [ -z "$spec_nice_failure" ]; then
              for spec_tool in lake lean; do
                printf '#!/bin/sh\nexec nice -n 19 %s "$@"\n' "${leanDistribution}/bin/$spec_tool" \
                  >"$spec_nice_dir/$spec_tool" &&
                  chmod +x "$spec_nice_dir/$spec_tool" ||
                  { spec_nice_failure="installing the $spec_tool wrapper in $spec_nice_dir"; break; }
              done
            fi
            if [ -z "$spec_nice_failure" ]; then
              export PATH="$spec_nice_dir:$PATH"
              # The pinned toolchain must win, which the PATH entry above only
              # achieves against executables: in bash a function beats a PATH
              # entry, so an inherited `lake` function would shadow the shim and
              # silently run an unniced, possibly unrelated tool. These
              # definitions close that hole. `export -n` matters: redefining an
              # imported exported function would otherwise inherit its export
              # attribute and hand the function to every child shell, so
              # clearing it is what keeps child processes resolving through the
              # shim.
              lake() { command "${pkgs.coreutils}/bin/nice" -n 19 "${leanDistribution}/bin/lake" "$@"; }
              lean() { command "${pkgs.coreutils}/bin/nice" -n 19 "${leanDistribution}/bin/lean" "$@"; }
              export -nf lake lean
            else
              printf '${name}: the low-priority Lean shim could not be installed: %s\n' "$spec_nice_failure" >&2
              printf '${name}: Lean would run at normal priority, which this shell does not do\n' >&2
              printf '${name}: set SPECAMQP_LEAN_NICE=0 if an unshimmed shell is what you want\n' >&2
              # Louder than the provisioning policy below, which warns in an
              # interactive shell: an unshimmed Lean is not the state this shell
              # promises, and the escape hatch exists to make that deliberate.
              exit 1
            fi
          fi

          # The Lean project resolves its pinned mathlib closure from its
          # gitignored `lean/.lake`, and `lean/lake-manifest.json` records
          # exactly that layout. Lake rewrites artifacts there when it considers
          # a dependency module stale, which the read-only store cannot allow, so
          # those paths are backed by a writable copy of the prewarmed workspace
          # under the gitignored `lean/.lake/workspace`. The copy is reused while
          # its marker names the current workspace, and otherwise refreshed by
          # staging and renaming it into place, so a partial copy is never
          # accepted and iterating on the specification never re-copies from
          # scratch. A path that already exists as a real directory is left
          # alone.
          #
          # Every step below reports its own failure and hands it back to the
          # caller: a half-provisioned `.lake` must never look like success,
          # because the acceptance commands would then run against a partial
          # dependency copy. The hook decides whether that failure is fatal; the
          # marker stays absent after any failure, so the next entry retries.
          provision_step_failed() {
            printf '${name}: provisioning the writable Lean workspace failed: %s\n' "$1" >&2
            printf '${name}: the Lean project would resolve against an incomplete %s/.lake\n' "$PWD/lean" >&2
          }

          provision_lean_project() {
            local project="$PWD/lean" cache marker entry link target
            [ -n "''${SPECAMQP_LEAN_WORKSPACE:-}" ] || return 0
            [ -d "$project" ] || return 0
            cache="$project/.lake/workspace"
            marker="$cache/.specamqp-source"
            # `.lake` has to exist before the staging directory inside it is
            # created, otherwise the copy fails and every later step fails with
            # it.
            mkdir -p "$project/.lake" ||
              { provision_step_failed "mkdir -p $project/.lake"; return 1; }
            if [ "$(cat "$marker" 2>/dev/null)" != "$SPECAMQP_LEAN_WORKSPACE" ]; then
              staging="$project/.lake/.workspace.staging"
              rm -rf "$staging" ||
                { provision_step_failed "rm -rf $staging"; return 1; }
              cp -a "$SPECAMQP_LEAN_WORKSPACE" "$staging" ||
                { provision_step_failed "cp -a $SPECAMQP_LEAN_WORKSPACE $staging"; return 1; }
              chmod -R u+w "$staging" ||
                { provision_step_failed "chmod -R u+w $staging"; return 1; }
              printf '%s\n' "$SPECAMQP_LEAN_WORKSPACE" >"$staging/.specamqp-source" ||
                { provision_step_failed "writing $staging/.specamqp-source"; return 1; }
              rm -rf "$cache" ||
                { provision_step_failed "rm -rf $cache"; return 1; }
              mv "$staging" "$cache" ||
                { provision_step_failed "mv $staging $cache"; return 1; }
            fi
            for entry in packages; do
              case "$entry" in
                packages) target="$cache/.lake/packages" ;;
                *) target="$cache/$entry" ;;
              esac
              link="$project/.lake/$entry"
              if [ -L "$link" ] || [ ! -e "$link" ]; then
                ln -sfn "$target" "$link" ||
                  { provision_step_failed "ln -sfn $target $link"; return 1; }
              fi
            done
          }

          # The package's two path dependencies are materialised through the
          # flake at the revisions in `flake.lock` and copied into the ignored
          # `lean/.lake/amqp-leanin/packages` tree that the package's Lake
          # configuration names. The LeanIn copy carries its sibling
          # `leanin-core` package, which the package requires by its own path.
          # Lake therefore resolves them without a Git revision to fetch, and
          # the package directory holds no dependency copy. The marker names
          # the source store path, so a changed pin replaces both copies while
          # an unchanged one is left alone.
          provision_leanin_dependencies() {
            local project="$PWD/lean" root marker dep source stamp
            [ -n "''${SPECAMQP_LEANIN_SOURCE:-}" ] || return 0
            [ -n "''${SPECAMQP_SC_TLS_SOURCE:-}" ] || return 0
            [ -d "$project" ] || return 0
            root="$project/.lake/amqp-leanin"
            marker="$root/.specamqp-source"
            stamp="$SPECAMQP_LEANIN_SOURCE:$SPECAMQP_SC_TLS_SOURCE"
            if [ "$(cat "$marker" 2>/dev/null)" != "$stamp" ]; then
              mkdir -p "$root/packages" ||
                { provision_step_failed "mkdir -p $root/packages"; return 1; }
              for dep in LeanIn sc_tls; do
                case "$dep" in
                  LeanIn) source="$SPECAMQP_LEANIN_SOURCE" ;;
                  sc_tls) source="$SPECAMQP_SC_TLS_SOURCE" ;;
                esac
                rm -rf "$root/packages/$dep" ||
                  { provision_step_failed "rm -rf $root/packages/$dep"; return 1; }
                cp -a "$source" "$root/packages/$dep" ||
                  { provision_step_failed "cp -a $source $root/packages/$dep"; return 1; }
                chmod -R u+w "$root/packages/$dep" ||
                  { provision_step_failed "chmod -R u+w $root/packages/$dep"; return 1; }
              done
              printf '%s\n' "$stamp" >"$marker" ||
                { provision_step_failed "writing $marker"; return 1; }
            fi
          }

          # Automation (including `nix develop --command`) must fail loudly
          # rather than run with an unusable Lean project, so a failed
          # provisioning exits the shell. An interactive shell is only warned:
          # tearing down the user's session would be worse than the diagnostic
          # above, and the next entry retries once the cause is fixed.
          provision_failed() {
            case "$-" in
              *i*) printf '${name}: this interactive shell keeps running with an unusable Lean project\n' >&2 ;;
              *) printf '${name}: refusing to run commands against a half-provisioned Lean project\n' >&2
                 exit 1 ;;
            esac
          }

          if ! provision_lean_project || ! provision_leanin_dependencies; then
            provision_failed
          fi
        '';
      };

      specShell = mkLeanShell { name = "spec"; };

      leaninShell = mkLeanShell {
        name = "leanin";
        # The LeanIn runtime and the sc_tls OpenSSL bridge both compile native
        # archives and link libuv/OpenSSL, so the package's default library and
        # executable build in this shell. LeanIn 0.34 folds its production
        # archives into its shared library and sc_tls compiles its OpenSSL
        # bridge against the headers; both need the development inputs, and the
        # executable links libssl/libcrypto. The root `spec` shell keeps its
        # compiler-only environment.
        nativePackages = [
          pkgs.libuv
          pkgs.libuv.dev
          pkgs.openssl
          pkgs.openssl.dev
        ];
      };

      # The dedicated live-smoke shell: the same LeanIn native inputs as the
      # `leanin` shell plus the RabbitMQ server from the locked
      # `nixpkgs-rabbitmq` input.
      # It is additive; the `spec` and `leanin` shells keep their packages and
      # environment.
      rabbitmqSmokeShell = mkLeanShell {
        name = "rabbitmq-smoke";
        nativePackages = [
          pkgs.libuv
          pkgs.libuv.dev
          pkgs.openssl
          pkgs.openssl.dev
          rabbitmqPkgs.rabbitmq-server
        ];
      };
    in
    {
      devShells.${system} = {
        spec = specShell;
        leanin = leaninShell;
        rabbitmq-smoke = rabbitmqSmokeShell;
      };

      packages.${system} = {
        inherit leanDistribution leanWorkspace;
        rabbitmq-server = rabbitmqPkgs.rabbitmq-server;
        default = specShell;
      };
    };
}
