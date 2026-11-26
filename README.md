# Maxwell–Bethe–Sommerfeld counterexamples in every spatial dimension n ≥ 3

**Lean proves that in every spatial dimension $n\ge 3$, a single continuous periodic scalar dielectric can have infinitely many complete Maxwell spectral gaps at arbitrarily high frequencies.** For every $\alpha>0$, the dielectric $\varepsilon$ can be chosen real, positive and $\mathbb Z^n$-periodic with $\|\varepsilon-1\|_\infty<\alpha$. Each gap excludes every Bloch wavevector and polarization, so the whole-space spectrum contains no half-line. The proof uses unit magnetic permeability, an electric one-form and a closed magnetic two-form. [All-dimensional Lean theorem](higher-dimensions/lean/MaxwellND/Counterexample.lean) · [Manuscript (PDF)](higher-dimensions/maxwell-higher-dimensions.pdf) · [Verification](higher-dimensions/lean/audit/README.md)

**The 3D case settles the original continuous-dielectric conjecture in the negative.** Ammari, Gao and Qiu conjectured in §1.3(ii) that every continuous, positive, periodic scalar dielectric in three dimensions has a Maxwell spectrum containing a half-line. In 3D the Hodge star identifies the differential-form operator with the classical vector operator $\operatorname{curl}(\varepsilon^{-1}\operatorname{curl} H)$ on divergence-free fields. The gaps above therefore give a counterexample for precisely the operator in their conjecture. [Original conjecture](https://arxiv.org/html/2611.20188v1#S1.SS3) · [3D equivalence](higher-dimensions/lean/MaxwellND/Three.lean) · [Direct Lean disproof](Maxwell/Counterexample.lean)

Ammari, Gao and Qiu developed thin-layer induction for planar transverse-electric modes and announced a three-dimensional extension. Part (i) of their conjecture concerns planar matrix coefficients. [All-dimensional proof guide](higher-dimensions/lean/README.md) · [3D manuscript (PDF)](paper/maxwell-gaps.pdf) · [3D LaTeX source](paper/maxwell-gaps.tex) · [3D audit](audit/README.md) · [Numerical supplement](supplement/README.md) · [Archive](archive/README.md)

The main theorem and the two classical 3D declarations are

```lean
MaxwellND.allDimensionsCounterexample :
  MaxwellND.AllDimensionsCounterexample

Maxwell.continuousDielectricCounterexample :
  Maxwell.ContinuousDielectricCounterexample

Maxwell.not_continuous_scalar_maxwell_halfLine :
  ¬ ∀ ε : Maxwell.Space → ℝ, Continuous ε →
    Maxwell.InvariantUnder Maxwell.latticeTranslate ε →
    (∀ x, 0 < ε x) → ∃ R : ℝ, Set.Ici R ⊆ Maxwell.RealSpectrum ε
```

## The classical 3D operator

The operator is curl (ε⁻¹ curl H) with magnetic permeability one. It acts on divergence-free, complex, vector-valued L² fields on all of ℝ³. Its domain uses distributional curls. An energy belongs to the real resolvent precisely when the shifted operator is bijective with a bounded inverse in the physical L² norm. The energy variable is squared angular frequency. Each positive-width interval in positive energy therefore yields a positive-width frequency interval by taking square roots. As a control, the library also proves that the spectrum for every positive constant dielectric is the entire nonnegative half-line. [Operator](Maxwell/Operator.lean) · [Statement](Maxwell/Statement.lean) · [Homogeneous spectrum](Maxwell/SeedScaling.lean)

## 3D proof guide

| Step | Result and source |
|---|---|
| Pass from fibers to the whole space | Exclusion of nonzero weak Maxwell cell modes throughout the closed reciprocal box gives a bounded inverse for the whole-space operator. The proof uses the Fourier curl graph and enforces the divergence constraint. [FiberExclusion](Maxwell/FiberExclusion.lean) |
| Construct a diagonal seed | For a diagonal tensor determined by one-dimensional profiles, a weak vector cell mode forces three simultaneous Hill levels. Two concatenated gratings restrict the admissible energies near the poles and on the intervening intervals. A finite cover leaves a closed interval of positive length. [ProfileExclusion](Maxwell/ProfileExclusion.lean) · [TwoStageGrating](Maxwell/TwoStageGrating.lean) · [PoleAdmission](Maxwell/PoleAdmission.lean) · [RegularAdmissionPhysical](Maxwell/RegularAdmissionPhysical.lean) |
| Obtain a scalar dielectric with one complete gap | Explicit scalar correctors and a compactness argument transfer the mode exclusion to a finite oscillation scale uniformly in energy and quasimomentum. Compressing the period gives a smooth unit-periodic scalar seed at every positive contrast tolerance. [Scalarization](Maxwell/Scalarization.lean) · [UnitCellSeed](Maxwell/UnitCellSeed.lean) · [ScalarSeed](Maxwell/ScalarSeed.lean) |
| Insert a gap above a prescribed energy | Insert a compressed seed in a thin layer around the cell faces. Sixteen collar estimates control the defect when a Bloch field is cut off and given periodic boundary conditions. A transverse resolvent estimate yields a nearby exact periodic frequency. The periodic frequency count is cubic in the compression factor, leaving an interval missed by every fiber. Smoothing the coefficient retains that interval and restores a vacuum collar for the next insertion. [CollarLocalization](Maxwell/CollarLocalization.lean) · [CellInteriorCutoff](Maxwell/CellInteriorCutoff.lean) · [CellResidualFrequency](Maxwell/CellResidualFrequency.lean) · [CompositeFrequencyProximity](Maxwell/CompositeFrequencyProximity.lean) · [CompositeInsertion](Maxwell/CompositeInsertion.lean) |
| Retain infinitely many gaps in one medium | At each stage, bound the next perturbation so that all earlier closed resolvent intervals survive. The uniform limit is continuous, periodic and positive. Unboundedness of the physical spectrum places the escaping intervals in infinitely many distinct resolvent components. [Continuity](Maxwell/Continuity.lean) · [HighEnergy](Maxwell/HighEnergy.lean) · [Limit](Maxwell/Limit.lean) · [Statement](Maxwell/Statement.lean) |

## Reproduce the checks

The commands below run in the repository root and verify the classical 3D result. To check the all-dimensional theorem, change to `higher-dimensions/lean`, run `lake build`, then `lake env lean CheckAllDimensions.lean`. [Full extension audit commands](higher-dimensions/lean/README.md)

Use Lean 4.27.0 and the exact Mathlib and transitive dependency revisions in [lake-manifest.json](lake-manifest.json). With those dependencies available, run the following from the directory containing `lakefile.toml`.

```sh
lake build
lake env lean Audit.lean
lake env lean CheckTarget.lean
lake env lean Replay.lean
```

The default Lake build passed for all 131 implementation modules and the umbrella. The axiom audit covered all 3,509 project declarations and found only `propext`, `Classical.choice`, and `Quot.sound`. The unconditional target and the direct negation of the half-line claim both passed. The fresh kernel replay checked all 3,508 safe project declarations, including the final theorem. Lean generated one executable helper for the recursive definition of `CellSobolev`, called `Maxwell.Fiber.CellSobolev._unsafe_rec`. The replay lists this compiler-only helper separately.

All nine dependency checkouts matched their pinned commits and had clean tracked files. The Mathlib revision was `a3a10db0e9d66acbebf76c5e6a135066525ac900`.

The audit checks that the umbrella imports every implementation source and collects the transitive axioms of all project declarations, including private declarations. The target check requires an unconditional theorem of exactly the named target type, checks its axioms, and also checks the direct half-line negation with the lattice translations written out. The replay sends the safe compiled project declarations back through the Lean kernel in a fresh environment containing only the pinned Mathlib and its dependencies. [Audit.lean](Audit.lean) · [CheckTarget.lean](CheckTarget.lean) · [Replay.lean](Replay.lean)

The one-gap seed is smooth and the infinite-gap limit is continuous. See the [audit findings](audit/README.md) for the proof method, the numerical supplements, and the provenance of this AI-assisted development.
