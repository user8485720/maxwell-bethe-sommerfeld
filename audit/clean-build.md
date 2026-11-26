# Independent Maxwell clean-build audit

## Setup

Copied all 140 package files and confirmed the copy matched the delivered tree. The package contained 131 Lean modules under `Maxwell/` and one umbrella module, `Maxwell.lean`. The copy had **zero** `.olean` files before compilation. Only the existing `.lake/packages` dependency cache was linked. The project's `.lake/build` was created inside the copy.

- Toolchain `leanprover/lean4:v4.27.0`, Lean commit `db93fe1608548721853390a10cd40580fe7d22ae`, Lake `5.0.0-src+db93fe1`.
- Mathlib commit `a3a10db0e9d66acbebf76c5e6a135066525ac900`. The nine cached dependency Git revisions matched `lake-manifest.json`, with no tracked worktree changes.
- Package digest `b39fd07aefe061733d2c3cbf1f300ee95146598c0be4cbc1bfb73c83fd6ea3a3`. This is the SHA-256 of the manifest formed by concatenating `<file SHA-256>  <relative POSIX path>\n` for all package files in path order, excluding `.lake`.

## Commands

The recorded run extracted a separate copy of the archived source package, verified its contents, and linked only the pinned dependency directory. To reproduce that layout from the repository root with an existing verified dependency cache, run the following. The `find` checks should give 0 project objects and 131 implementation files before compilation.

```sh
repo_root=$(pwd)
audit_dir=$(mktemp -d)
unzip -q archive/formalization-snapshot.zip -d "$audit_dir"
cd "$audit_dir/maxwell-lean"
mkdir -p .lake
ln -s "$repo_root/.lake/packages" .lake/packages
find . -name '*.olean' -print | wc -l
find Maxwell -name '*.lean' -print | wc -l
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=2
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=protocol.allow GIT_CONFIG_VALUE_0=never
lake --no-cache --no-ansi build
lake env lean Audit.lean
lake env lean CheckTarget.lean
lake env lean Replay.lean
```

## Results

Run started at 13:39 UTC on 2026-11-26. The four timed commands took 999.41 s in total.

| Command | Exit | Wall time | Verified |
| --- | ---: | ---: | --- |
| `lake --no-cache --no-ansi build` | 0 | 894.68 s | Lake reported 8,017 jobs. All 131 submodule `.olean` files and `Maxwell.olean` were freshly produced. The build log contained no warnings or errors. |
| `lake env lean Audit.lean` | 0 | 11.30 s | Reached every source under the umbrella. Audited 3,509 declarations across 132 Maxwell modules, with axioms `[propext, Quot.sound, Classical.choice]`. |
| `lake env lean CheckTarget.lean` | 0 | 10.66 s | Checked `Maxwell.continuousDielectricCounterexample` at its exact declared unconditional target type with the same axioms. The example spelling out the one-period scalar Maxwell half-line negation also elaborated. |
| `lake env lean Replay.lean` | 0 | 82.77 s | Rechecked 3,508 safe Maxwell declarations in a fresh Mathlib environment. Lean.Replay omitted the compiler-only unsafe recursor `Maxwell.Fiber.CellSobolev._unsafe_rec`. |

The copied package still matched `outputs/maxwell-lean` excluding `.lake` after the build. The Maxwell source-to-olean filename sets matched exactly. All nine cached dependency revisions still matched the lock after the build, with no tracked changes.

Raw command output is preserved in the [project build log](clean-build.log), [axiom audit](axioms.txt), [literal target check](target.txt), and [kernel replay](replay.txt). The [input checksums](LEAN-SHA256SUMS) compare the formal source and checking programs in the current repository with the audited copy.
