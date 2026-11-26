#!/usr/bin/env python3
"""Run the genuine Maxwell checkers on a built project and on isolated controls.

Run from the project root, or pass --project path/to/maxwell-lean. The project
must already have been built with its pinned toolchain and dependencies.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

FIXTURE = """import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Interval.Set.Basic

namespace Maxwell

abbrev Space := Fin 3 → ℝ

def ContinuousDielectricCounterexample : Prop := True

def RealSpectrum (_ : Space → ℝ) : Set ℝ := ∅

theorem not_continuous_scalar_maxwell_halfLine :
    ¬ ∀ ε : Space → ℝ, Continuous ε →
      (∀ (n : Fin 3 → ℤ) (x : Space), ε (fun i => x i + (n i : ℝ)) = ε x) →
      (∀ x, 0 < ε x) → ∃ R : ℝ, Set.Ici R ⊆ RealSpectrum ε := by
  intro h
  obtain ⟨R, hR⟩ := h (fun _ => 1) continuous_const (fun _ _ => rfl)
    (fun _ => zero_lt_one)
  exact hR (show R ∈ Set.Ici R from Set.mem_Ici.mpr le_rfl)

end Maxwell
"""

GOOD = """
theorem fixtureTarget : ContinuousDielectricCounterexample := trivial
"""

AXIOM = """
private axiom fixtureHiddenAxiom : True
private theorem fixtureBridge : True := fixtureHiddenAxiom

theorem fixtureTarget : ContinuousDielectricCounterexample := fixtureBridge
"""

CONDITIONAL = """
theorem fixtureTarget (_ : True) : ContinuousDielectricCounterexample := trivial
"""

AUDITED = "Audited "
CHECKED = "Checked unconditional theorem:"
OMITTED = "Maxwell audit cannot cover sources missing from the umbrella import:"
BAD_AUDIT = "Maxwell axiom audit failed. Unapproved axioms:"
BAD_TARGET = "uses unapproved axioms:"
NO_TARGET = "No checked unconditional theorem has type Maxwell.ContinuousDielectricCounterexample"


def run(command, cwd, env=None):
    return subprocess.run(
        [str(arg) for arg in command], cwd=cwd, env=env, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, timeout=180, check=False,
    )


def require_success(result, label):
    if result.returncode != 0:
        raise RuntimeError(f"{label} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def check(command, cwd, label, diagnostic, success=True, detail=None, env=None):
    result = run(command, cwd, env)
    lines = result.stdout.splitlines()
    errors = [line for line in lines if "error:" in line]
    if success:
        matches = result.returncode == 0 and any(diagnostic in line for line in lines)
    else:
        matches = result.returncode > 0 and len(errors) == 1 and diagnostic in errors[0]
    if not matches or (detail and detail not in result.stdout):
        raise RuntimeError(f"{label}: unexpected exit {result.returncode}\n{result.stdout}")
    print(f"PASS {label} (exit {result.returncode}) | {diagnostic}"
          + (f" {detail}" if detail else ""), flush=True)


def fixture(root, project, lean, dependencies, name, proof, audit, target):
    case = root / name
    modules = case / "Maxwell"
    modules.mkdir(parents=True)
    (modules / "Fixture.lean").write_text(FIXTURE, encoding="utf-8")
    (case / "Maxwell.lean").write_text(
        f"import Maxwell.Fixture\n\nnamespace Maxwell\n{proof}\nend Maxwell\n", encoding="utf-8",
    )
    if name == "omitted-source":
        (modules / "Omitted.lean").write_text("theorem omittedFixture : True := trivial\n", encoding="utf-8")
    for checker in ("Audit.lean", "CheckTarget.lean"):
        shutil.copyfile(project / checker, case / checker)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(case), *dependencies]))
    require_success(run([lean, "-o", modules / "Fixture.olean", "Maxwell/Fixture.lean"],
                        case, env), f"{name}: compile fixture declarations")
    require_success(run([lean, "-o", case / "Maxwell.olean", "Maxwell.lean"], case, env),
                    f"{name}: compile fixture umbrella")
    for checker, (diagnostic, success, detail) in (("Audit.lean", audit), ("CheckTarget.lean", target)):
        check([lean, checker], case, f"{name} {checker}", diagnostic, success, detail, env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path.cwd(), help="already built project root")
    parser.add_argument("--lake", default="lake", help="Lake executable, normally supplied by Elan")
    args = parser.parse_args()
    project = args.project.resolve()
    for filename in ("Audit.lean", "CheckTarget.lean", "lake-manifest.json"):
        if not (project / filename).is_file():
            parser.error(f"missing {filename} in {project}")
    try:
        for checker, diagnostic in (("Audit.lean", AUDITED), ("CheckTarget.lean", CHECKED)):
            check([args.lake, "env", "lean", checker], project, f"library {checker}", diagnostic)

        prefix = require_success(run([args.lake, "env", "lean", "--print-prefix"], project),
                                 "read Lake's Lean toolchain prefix").strip()
        lean = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
        search_path = require_success(
            run([args.lake, "env", sys.executable, "-c",
                 "import os; print(os.environ.get('LEAN_PATH', ''))"], project),
            "read Lake's LEAN_PATH",
        ).strip()
        # Keep dependency oleans, but never import the real Maxwell build in a fixture.
        dependencies = []
        for entry in search_path.split(os.pathsep):
            if not entry:
                continue
            directory = (project / entry).resolve()
            if not (directory / "Maxwell.olean").exists() and not (directory / "Maxwell").exists():
                dependencies.append(str(directory))

        good = (AUDITED, True, None), (CHECKED, True, "Maxwell.fixtureTarget")
        with tempfile.TemporaryDirectory(prefix="maxwell-publication-controls-") as temp:
            root = Path(temp)
            fixture(root, project, lean, dependencies, "clean-fixture", GOOD, *good)
            fixture(root, project, lean, dependencies, "omitted-source", GOOD,
                    (OMITTED, False, "Maxwell.Omitted"), good[1])
            fixture(root, project, lean, dependencies, "transitive-private-axiom", AXIOM,
                    (BAD_AUDIT, False, "fixtureHiddenAxiom"), (BAD_TARGET, False, "fixtureHiddenAxiom"))
            fixture(root, project, lean, dependencies, "conditional-only", CONDITIONAL,
                    good[0], (NO_TARGET, False, None))
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as err:
        parser.exit(1, f"Publication controls failed: {err}\n")


if __name__ == "__main__":
    main()
