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

    # The LeanIn runtime package v0.34.1 and the sc_tls session bridge v0.9.0
    # (the package requires both directly; LeanIn declares only its sibling
    # leanin-core). These are the upstream release commits; `flake.lock`
    # records them, and the shells materialise the pinned Git closure so the
    # package builds offline.
    leanin = {
      url = "github:scidonia/leanin/8fd028ee28d00368e40c2fcfad1c31258f4ef099";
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

      # The `amqp-leanin` package resolves every dependency as a pinned Git
      # requirement. Lake's offline fast path accepts an existing repository
      # when its HEAD equals the manifest revision, its origin URL equals the
      # manifest URL, and `git diff --exit-code HEAD` is clean, and it writes
      # the origin only when it differs, so the repositories must already carry
      # the right metadata. Each upstream repository is fetched with `fetchgit`
      # retaining `.git`, then repaired into a standalone repository with that
      # origin URL, an index built from HEAD, and a local pin ref.
      #
      # The closure holds one directory per pinned dependency repository
      # `dirName`: 12 directories (`leanin`, `tls`, `specamqp`, `mathlib` and
      # mathlib's eight inherited dependencies). `«leanin-core»` is not a
      # direct Git requirement of the package: LeanIn's sibling `leanin-core/`
      # source tree lives inside the pinned `leanin` checkout at v0.34.1, so no
      # separate top-level `leanin-core` directory is materialised. The
      # committed package manifest omits the `«leanin-core»` path entry;
      # external consumers resolve it from LeanIn's own manifest path entry,
      # while the closure carries a `package-overrides.json` outside the 12
      # repository directories derived from the pinned `leanin` checkout's
      # committed manifest, and the shells copy it to the package-local
      # `.lake/package-overrides.json` path entry for in-repository builds
      # without `lake update`. The closure is a read-only store path; the
      # shells stage a writable copy because Lake compiles dependency modules
      # into each package's own `.lake/build`.
      leaninDependencySources = {
        leanin = pkgs.fetchgit {
          url = "https://github.com/scidonia/leanin";
          rev = "8fd028ee28d00368e40c2fcfad1c31258f4ef099";
          leaveDotGit = true;
          deepClone = false;
          fetchSubmodules = false;
          hash = "sha256-VhBcv4Vefsj/Yp3kkR9IApXgGHydefFU+5kMinbjT+c=";
        };
        scTls = pkgs.fetchgit {
          url = "https://github.com/scidonia/sc-tls-lean";
          rev = "d6496a88f9a08288b9fb418a40144095175deb86";
          leaveDotGit = true;
          deepClone = false;
          fetchSubmodules = false;
          hash = "sha256-30Z9cBO7Zu9rED4hFNIXaZymF3wq2MsSxZo2kXPPXd8=";
        };
        specamqp = pkgs.fetchgit {
          url = "https://github.com/scidonia/specamqp";
          rev = "314c92c662ae417261168dbf04cfe7fb7efc0932";
          leaveDotGit = true;
          deepClone = false;
          fetchSubmodules = false;
          hash = "sha256-Ef+zXAGfs5C5jwjsFWdJ6mx3IWjpzWEq6owwBZFjUg4=";
        };
        mathlib = pkgs.fetchgit {
          url = "https://github.com/leanprover-community/mathlib4";
          rev = "56a005855ea17e0b0958f73ec801ae140b0a1679";
          leaveDotGit = true;
          deepClone = false;
          fetchSubmodules = false;
          hash = "sha256-VI/9uU+2R3TRcL8TRYoPtdLY8SbDzf+HLuMadSf63Rc=";
        };
        plausible = pkgs.fetchgit {
          url = "https://github.com/leanprover-community/plausible";
          rev = "dfa4f38190d07c37e315953e08b90fe2d95b3c24";
          leaveDotGit = true;
          deepClone = false;
          fetchSubmodules = false;
          hash = "sha256-Snq3lmQa2wWLbRw6TE4Cvf9g3S0TEgFeiYTWkWI2YwA=";
        };
        leanSearchClient = pkgs.fetchgit {
          url = "https://github.com/leanprover-community/LeanSearchClient";
          rev = "d6b4c7be5be75ec4917c873ac50c756dc1436372";
          leaveDotGit = true;
          deepClone = false;
          fetchSubmodules = false;
          hash = "sha256-oY5OugxrJ2mQQjP9NDrp9TPRo1jHK0PudoCiYZ1uSbI=";
        };
        importGraph = pkgs.fetchgit {
          url = "https://github.com/leanprover-community/import-graph";
          rev = "a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93";
          leaveDotGit = true;
          deepClone = false;
          fetchSubmodules = false;
          hash = "sha256-DvbdapcyKICcYmd65PpLWnl/E4c5NgTmqKRP5U4snIU=";
        };
        proofwidgets = pkgs.fetchgit {
          url = "https://github.com/leanprover-community/ProofWidgets4";
          rev = "df72b022e558978a1c50264cfc4d7fec86fa8e04";
          leaveDotGit = true;
          deepClone = false;
          fetchSubmodules = false;
          hash = "sha256-z2oJNtpeDVGqRVwxWwAuo3QA0vAT+I6/BuqOulh3+50=";
        };
        aesop = pkgs.fetchgit {
          url = "https://github.com/leanprover-community/aesop";
          rev = "4a174c490d8707121c4a9290800489f105d85e07";
          leaveDotGit = true;
          deepClone = false;
          fetchSubmodules = false;
          hash = "sha256-7bmgvZeYjc0MhBUtorPDCr1QxOPFXkg1dDmQXJ9to4Q=";
        };
        quote4 = pkgs.fetchgit {
          url = "https://github.com/leanprover-community/quote4";
          rev = "dce0ad79c486cb1fb504af04f953c3466b0c6db8";
          leaveDotGit = true;
          deepClone = false;
          fetchSubmodules = false;
          hash = "sha256-I+ZYY+xq0JP3HbdOVnJ92W1aZTmTbtlLafg39Cf9msk=";
        };
        batteries = pkgs.fetchgit {
          url = "https://github.com/leanprover-community/batteries";
          rev = "66e469188fe07963e5cf666c7d4433f45b8131c5";
          leaveDotGit = true;
          deepClone = false;
          fetchSubmodules = false;
          hash = "sha256-Ag9zSwBu3Wi5BM4jjn8R7gZV2ki8fiO1wRs4cGWDZmM=";
        };
        lean4cli = pkgs.fetchgit {
          url = "https://github.com/leanprover/lean4-cli";
          rev = "c24fe6078c630e89b489bffe59b3e20ac30d12c8";
          leaveDotGit = true;
          deepClone = false;
          fetchSubmodules = false;
          hash = "sha256-5YnYQh8f+lhQrwAPBqBvuQ25pQsguyrKPG0Ye5FJcGY=";
        };
      };

      repairLeaninRepo =
        {
          name,
          source,
          url,
          rev,
        }:
        pkgs.stdenv.mkDerivation {
          pname = "specamqp-leanin-repo-${name}";
          version = "1";

          nativeBuildInputs = [ pkgs.git ];
          dontUnpack = true;
          dontFixup = true;

          installPhase = ''
            runHook preInstall
            export HOME="$TMPDIR"
            cp -a ${source} $out
            chmod -R u+w $out
            cd $out
            if [ ! -d .git ]; then
              printf 'repairing %s: the fetched tree has no .git directory\n' "$out" >&2
              exit 1
            fi
            git config --local --replace-all remote.origin.url ${pkgs.lib.escapeShellArg url}
            git read-tree HEAD
            git update-ref "refs/tags/pin-${name}" HEAD
            actual_rev="$(git rev-parse HEAD)"
            if [ "$actual_rev" != "${rev}" ]; then
              printf 'repairing %s: HEAD is %s, expected the pinned revision %s\n' "$out" "$actual_rev" "${rev}" >&2
              exit 1
            fi
            actual_url="$(git remote get-url origin)"
            if [ "$actual_url" != "${url}" ]; then
              printf 'repairing %s: origin is %s, expected %s\n' "$out" "$actual_url" "${url}" >&2
              exit 1
            fi
            git diff --exit-code HEAD
            runHook postInstall
          '';
        };

      leaninRepos = {
        leanin = {
          source = leaninDependencySources.leanin;
          url = "https://github.com/scidonia/leanin";
          rev = "8fd028ee28d00368e40c2fcfad1c31258f4ef099";
        };
        tls = {
          source = leaninDependencySources.scTls;
          url = "https://github.com/scidonia/sc-tls-lean";
          rev = "d6496a88f9a08288b9fb418a40144095175deb86";
        };
        specamqp = {
          source = leaninDependencySources.specamqp;
          url = "https://github.com/scidonia/specamqp";
          rev = "314c92c662ae417261168dbf04cfe7fb7efc0932";
        };
        mathlib = {
          source = leaninDependencySources.mathlib;
          url = "https://github.com/leanprover-community/mathlib4";
          rev = "56a005855ea17e0b0958f73ec801ae140b0a1679";
        };
        plausible = {
          source = leaninDependencySources.plausible;
          url = "https://github.com/leanprover-community/plausible";
          rev = "dfa4f38190d07c37e315953e08b90fe2d95b3c24";
        };
        LeanSearchClient = {
          source = leaninDependencySources.leanSearchClient;
          url = "https://github.com/leanprover-community/LeanSearchClient";
          rev = "d6b4c7be5be75ec4917c873ac50c756dc1436372";
        };
        importGraph = {
          source = leaninDependencySources.importGraph;
          url = "https://github.com/leanprover-community/import-graph";
          rev = "a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93";
        };
        proofwidgets = {
          source = leaninDependencySources.proofwidgets;
          url = "https://github.com/leanprover-community/ProofWidgets4";
          rev = "df72b022e558978a1c50264cfc4d7fec86fa8e04";
        };
        aesop = {
          source = leaninDependencySources.aesop;
          url = "https://github.com/leanprover-community/aesop";
          rev = "4a174c490d8707121c4a9290800489f105d85e07";
        };
        Qq = {
          source = leaninDependencySources.quote4;
          url = "https://github.com/leanprover-community/quote4";
          rev = "dce0ad79c486cb1fb504af04f953c3466b0c6db8";
        };
        batteries = {
          source = leaninDependencySources.batteries;
          url = "https://github.com/leanprover-community/batteries";
          rev = "66e469188fe07963e5cf666c7d4433f45b8131c5";
        };
        Cli = {
          source = leaninDependencySources.lean4cli;
          url = "https://github.com/leanprover/lean4-cli";
          rev = "c24fe6078c630e89b489bffe59b3e20ac30d12c8";
        };
      };

      repairedLeaninRepos =
        pkgs.lib.mapAttrs
          (name: spec: repairLeaninRepo (spec // { inherit name; }))
          leaninRepos;

      leaninPackages = pkgs.stdenv.mkDerivation {
        pname = "specamqp-leanin-packages";
        version = "1";

        dontUnpack = true;
        dontFixup = true;

        nativeBuildInputs = [ pkgs.python3 ];

        installPhase = ''
          runHook preInstall
          mkdir -p $out
          ${pkgs.lib.concatStringsSep "\n" (
            pkgs.lib.mapAttrsToList
              (name: repo: "cp -a ${repo} $out/${name}")
              repairedLeaninRepos
          )}
          # The package-local override is derived from the pinned LeanIn
          # checkout's committed manifest rather than duplicated as a literal,
          # so its schema version and entry `configFile` follow that pin.
          python3 - "$out" <<'PY'
          import json
          import os
          import sys

          out = sys.argv[1]
          manifest_path = os.path.join(out, "leanin", "lake-manifest.json")
          with open(manifest_path, encoding="utf-8") as handle:
              manifest = json.load(handle)
          manifest_version = manifest.get("version") or manifest.get("schemaVersion")
          if manifest_version is None:
              sys.exit(f"{manifest_path} has neither version nor schemaVersion")
          matches = [
              entry
              for entry in manifest["packages"]
              if entry.get("name") == "«leanin-core»"
          ]
          if len(matches) != 1:
              sys.exit(
                  f"expected one «leanin-core» entry in {manifest_path}, found {len(matches)}"
              )
          core = matches[0]
          if core.get("type") != "path":
              sys.exit(
                  f"expected «leanin-core» entry type path in {manifest_path}, got {core.get('type')!r}"
              )
          if core.get("dir") != "leanin-core":
              sys.exit(
                  f"expected «leanin-core» entry dir leanin-core in {manifest_path}, got {core.get('dir')!r}"
              )
          if "configFile" not in core:
              sys.exit(f"«leanin-core» entry in {manifest_path} has no configFile")
          overrides = {
              "schemaVersion": manifest_version,
              "packages": [
                  {
                      "type": "path",
                      "scope": "",
                      "name": "«leanin-core»",
                      "manifestFile": "lake-manifest.json",
                      "inherited": True,
                      "dir": ".lake/packages/leanin/leanin-core",
                      "copy": False,
                      "configFile": core["configFile"],
                  }
              ],
          }
          overrides_path = os.path.join(out, "package-overrides.json")
          with open(overrides_path, "w", encoding="utf-8") as handle:
              json.dump(overrides, handle, ensure_ascii=False, indent=2)
              handle.write("\n")
          PY
          runHook postInstall
        '';
      };

      # Lake reads the `HEAD` of every materialised dependency through `git`.
      # The prewarmed workspace and the repaired amqp-leanin closure live in
      # the read-only store, so git's ownership check reports them as dubious
      # repositories. Lake reads and writes only the user-owned writable copy
      # of the package closure; these entries allow direct read-only Git access
      # to the store trees instead of weakening the check globally.
      leanWorkspaceGitSafeDirectory =
        let
          repositories =
            map (name: "${leanWorkspace}/.lake/packages/${name}") [
              "mathlib"
              "batteries"
              "Qq"
              "aesop"
              "proofwidgets"
              "importGraph"
              "LeanSearchClient"
              "plausible"
              "Cli"
            ]
            ++ map (name: "${leaninPackages}/${name}") (builtins.attrNames repairedLeaninRepos);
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
            leaninPackages
            pkgs.git
            pkgs.python3
          ] ++ nativePackages;

          env = leanWorkspaceGitSafeDirectory // {
            SPECAMQP_LEAN_TOOLCHAIN = "leanprover/lean4:v4.35.0";
            SPECAMQP_MATHLIB_REVISION = "56a005855ea17e0b0958f73ec801ae140b0a1679";

            # The prewarmed workspace the shell provisions from: a store path,
            # so nothing is fetched.
            SPECAMQP_LEAN_WORKSPACE = "${leanWorkspace}";

            # The repaired closure of pinned Git dependency repositories, one
            # directory per manifest Git dirName (12 repositories; the `leanin`
            # checkout carries its sibling `leanin-core/` source and there is
            # no top-level `leanin-core`). The shell hook stages a writable
            # copy into the gitignored `packages/amqp-leanin/.lake/packages`
            # because Lake compiles dependency modules into each package's own
            # build directory; the store closure itself is never written.
            # The closure also carries `package-overrides.json`, derived from
            # the pinned `leanin` checkout's committed manifest; the hook copies
            # it to the package-local
            # `packages/amqp-leanin/.lake/package-overrides.json` resolving
            # `«leanin-core»` inside the pinned `leanin` checkout, because the
            # committed package manifest omits that entry.
            SPECAMQP_LEANIN_PACKAGES = "${leaninPackages}";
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
            printf '${name}: provisioning the writable dependency tree failed: %s\n' "$1" >&2
            printf '${name}: the Lean project or the amqp-leanin package would resolve against an incomplete .lake\n' >&2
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

          # The amqp-leanin package resolves its dependencies as pinned Git
          # requirements, one directory per manifest Git dirName under the
          # gitignored package-local `packages/amqp-leanin/.lake/packages`.
          # `«leanin-core»` is LeanIn's sibling path package inside the pinned
          # `leanin` checkout; the committed package manifest omits it because
          # external Lake rebases a committed path entry, so this hook copies
          # the closure's manifest-derived `package-overrides.json` to the
          # package-local `.lake/package-overrides.json` inherited path entry
          # resolving it in-repository without `lake update`.
          # Lake accepts the offline closure only when every repository's HEAD
          # and origin already match its manifest, and it compiles dependency
          # modules into each package's own `.lake/build`, which the read-only
          # store cannot allow. The shell therefore stages a writable copy of
          # the repaired closure, preserving `.git`, and reuses it while its
          # marker names the current closure store path; a partial copy carries
          # no marker and is never accepted, and staging renames into place so
          # a failure leaves no accepted marker and the next entry retries. It
          # also provisions the package build directory and the compatibility
          # symlink that older scripts use for the built package binaries.
          # The override file is copied from the closure on every entry, even
          # when the closure marker matches, so a missing or stale override is
          # repaired before an in-repository build.
          provision_leanin_packages() {
            local project="$PWD/packages/amqp-leanin" lake cache marker staging build
            local override override_tmp
            [ -n "''${SPECAMQP_LEANIN_PACKAGES:-}" ] || return 0
            [ -d "$project" ] || return 0
            lake="$project/.lake"
            cache="$lake/packages"
            marker="$cache/.specamqp-source"
            build="$lake/build"
            override="$lake/package-overrides.json"
            override_tmp="$lake/.package-overrides.json.tmp"
            mkdir -p "$lake" ||
              { provision_step_failed "mkdir -p $lake"; return 1; }
            mkdir -p "$build" ||
              { provision_step_failed "mkdir -p $build"; return 1; }
            chmod u+w "$build" ||
              { provision_step_failed "chmod u+w $build"; return 1; }
            if [ "$(cat "$marker" 2>/dev/null)" != "$SPECAMQP_LEANIN_PACKAGES" ]; then
              staging="$lake/.packages.staging"
              rm -rf "$staging" ||
                { provision_step_failed "rm -rf $staging"; return 1; }
              cp -a "$SPECAMQP_LEANIN_PACKAGES" "$staging" ||
                { provision_step_failed "cp -a $SPECAMQP_LEANIN_PACKAGES $staging"; return 1; }
              chmod -R u+w "$staging" ||
                { provision_step_failed "chmod -R u+w $staging"; return 1; }
              printf '%s\n' "$SPECAMQP_LEANIN_PACKAGES" >"$staging/.specamqp-source" ||
                { provision_step_failed "writing $staging/.specamqp-source"; return 1; }
              rm -rf "$cache" ||
                { provision_step_failed "rm -rf $cache"; return 1; }
              mv "$staging" "$cache" ||
                { provision_step_failed "mv $staging $cache"; return 1; }
            fi
            rm -f "$cache/package-overrides.json" ||
              { provision_step_failed "rm -f $cache/package-overrides.json"; return 1; }
            cp "$SPECAMQP_LEANIN_PACKAGES/package-overrides.json" "$override_tmp" ||
              { provision_step_failed "cp $SPECAMQP_LEANIN_PACKAGES/package-overrides.json $override_tmp"; rm -f "$override_tmp"; return 1; }
            mv -f "$override_tmp" "$override" ||
              { provision_step_failed "mv $override_tmp $override"; rm -f "$override_tmp"; return 1; }
          }

          # Scripts and contract documents that predate the package-local build
          # directory still look for the package binaries under the root
          # project's ignored tree, so the shell keeps a compatibility symlink
          # there pointing at the writable package build directory, replacing a
          # stale directory or wrong link left by an earlier layout.
          provision_leanin_build_link() {
            local link="$PWD/lean/.lake/amqp-leanin/build" target="../../../packages/amqp-leanin/.lake/build" parent
            [ -d "$PWD/packages/amqp-leanin" ] || return 0
            parent="$(dirname "$link")"
            mkdir -p "$parent" ||
              { provision_step_failed "mkdir -p $parent"; return 1; }
            if [ -L "$link" ] && [ "$(readlink "$link")" = "$target" ]; then
              return 0
            fi
            if [ -e "$link" ] || [ -L "$link" ]; then
              rm -rf "$link" ||
                { provision_step_failed "rm -rf $link"; return 1; }
            fi
            ln -s "$target" "$link" ||
              { provision_step_failed "ln -s $target $link"; return 1; }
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

          if ! provision_lean_project || ! provision_leanin_packages || ! provision_leanin_build_link; then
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
