# Final audit of the three-dimensional Maxwell theorem

**Finding.** The formalization proves an unconditional counterexample to the continuous scalar-dielectric conjecture in §1.3(ii) of Ammari, Gao and Qiu. In particular, the theorem below negates the paper’s universal half-line assertion. The same coefficient works at every gap. [Original statement, equation (1.3) and §1.3(ii)](https://arxiv.org/html/2611.20188v1#S1.SS3) · [Lean conclusion](../Maxwell/Counterexample.lean)

```lean
example : ¬ ∀ ε : (Fin 3 → ℝ) → ℝ, Continuous ε →
    (∀ (n : Fin 3 → ℤ) (x : Fin 3 → ℝ), ε (fun i => x i + (n i : ℝ)) = ε x) →
    (∀ x, 0 < ε x) → ∃ R : ℝ, Set.Ici R ⊆ Maxwell.RealSpectrum ε :=
  Maxwell.not_continuous_scalar_maxwell_halfLine
```

## Mathematical checks

| Question | Finding |
|---|---|
| Is this the operator in the conjecture? | The graph on all of ℝ³ imposes distributional divergence zero and acts by curl (ε⁻¹ curl H) on complex vector-valued L² fields, with μ = 1. A point is in the real resolvent exactly when the domain operator at that shift is bijective with a bounded inverse. The same construction recovers the nonnegative half-line for every constant positive dielectric. [Physical target](physical-target.md) |
| Is a complete scalar seed assumed? | The project constructs a smooth scalar seed for each positive contrast tolerance. Weak Maxwell modes imply simultaneous one-dimensional Hill data. A single fixed diagonal profile excludes such data on a compact interval, and a scalar microstructure inherits the exclusion for all momenta at one finite scale. [Seed review](scalar-seed.md) |
| Does insertion account for the divergence constraint? | The argument localizes on the full curl graph. The zero-momentum variational step then projects onto the full periodic solenoidal space, including the three constant polarizations. The frequency error is $O(N^{-7/2})$ and the frequency-bin width is at least a constant times $N^{-2}$. [Insertion and limit](insertion-and-limit.md) |
| Are the infinitely many intervals gaps of one medium? | Positive-width intervals survive in the uniform limit by stability of the physical resolvent. Their left endpoints escape. Unboundedness of the spectrum forces infinitely many distinct resolvent components. [Limit argument](../Maxwell/Statement.lean) |
| Are the computations inputs to the proof? | The Lean construction is analytic. The diagnostic scripts reproduced specific Galerkin comparisons and rational single-fiber certificates. The historical numerical and quantitative results are catalogued individually. [Supplementary checks](supplements.md) |

## Reproduction

The [build transcript](clean-build.log) lists every rebuilt project module. The clean-build record uses Lean 4.27.0 and the nine dependency commits locked in the manifest. To check the proof at a fresh checkout, with the pinned dependencies available, run from the repository root.

```sh
lake build
lake env lean Audit.lean
lake env lean CheckTarget.lean
lake env lean Replay.lean
python3 audit/publication-controls.py
```

- [Clean-build and kernel verification record](clean-build.md). The build started with an empty project object directory. The previously built, pinned dependencies were reused.
- [Source checksums](LEAN-SHA256SUMS). All 138 Lean sources, checking programs and build inputs are byte-identical to the formalization audited in the clean checkout. From the repository root, `shasum -a 256 -c audit/LEAN-SHA256SUMS` verifies the list.
- [Control cases](negative-controls.md) and [observed output](negative-controls.txt). Ten expectations passed. The controls test the genuine checkers against an omitted source, a private axiom used transitively, and a theorem requiring an extra hypothesis.

The axiom audit traverses all declarations owned by project modules. The exact-target check also typechecks the explicit Cartesian half-line negation printed above. The replay begins with Mathlib alone and submits the safe project declarations to the Lean kernel by module. The sole executable auxiliary omitted by that replay is the compiler-generated `Maxwell.Fiber.CellSobolev._unsafe_rec`. Its safe recursive definition and the theorems that use it are checked.

This audit combines mechanical verification with an AI-assisted source review of the mathematical definitions and the manuscript. The theorem proves the existence of the continuous infinite-gap dielectric. The additional period bounds, spectral-measure estimates, and regularity refinements in the archive have their own evidence records.
