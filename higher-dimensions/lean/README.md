# Complete Maxwell gaps in every spatial dimension at least three

For every integer $n\ge3$ and every $\alpha>0$, there is **one** positive, continuous, $\mathbb Z^n$-periodic scalar permittivity $\varepsilon$ with $\|\varepsilon-1\|_\infty<\alpha$ whose whole-space Maxwell spectrum has infinitely many distinct bounded gaps at arbitrarily high positive energies. The dielectric can depend on $n$ and $\alpha$. It is fixed across all the gaps.

Lean proves this as `MaxwellND.allDimensionsCounterexample`. The theorem uses unit permeability, electric one-forms and closed magnetic two-forms. Its operator is $d(\varepsilon^{-1}\delta)$ on the physical $L^2$ space. Energy is squared angular frequency, so taking square roots gives open frequency gaps. In three dimensions the Hodge star identifies the entire real spectrum with that of the classical vector curl operator. [Final theorem](MaxwellND/Counterexample.lean) · [Exact definitions](MaxwellND/Statement.lean) · [Hodge equivalence](MaxwellND/Three.lean)

## How the proof works

| Step | What Lean establishes |
| --- | --- |
| Exclude an interval for a diagonal medium | A small, smooth grating excludes every compatible set of axial Hill levels on a closed interval of positive width. A hidden symmetry produces such levels from any nonzero smooth diagonal electric mode. Fourier estimates, all-order regularity and periodic reconstruction put every positive-energy weak pair under this exclusion. [Hill seed](MaxwellND/HillSeed.lean) · [Diagonal exclusion](MaxwellND/DiagonalCellExclusion.lean) · [Weak-to-smooth theorem](MaxwellND/DiagonalRegularity.lean) |
| Construct one scalar gap | Explicit electric and flux correctors allow a rapidly oscillating scalar dielectric to inherit the exclusion, uniformly over the compact set of Bloch momenta. The resulting smooth unit-periodic scalar seed has arbitrarily small prescribed contrast. [Correctors](MaxwellND/PlaneCell.lean) · [Gap transfer](MaxwellND/ScalarGap.lean) · [Scalar seed](MaxwellND/ScalarSeed.lean) |
| Insert a gap above any threshold | Put an integer compression of the seed in a strip where the starting dielectric equals one. Restriction to Fourier residue classes gives a first-order estimate with gain $K/N$. Applying $2n$ nested cutoffs and removing the Bloch phase gives a genuine periodic approximate mode for the same sharp composite, with frequency defect $O(N^{1/2-n})$. The count of periodic comparison frequencies in a window of length proportional to $N$ is at most $K N^n$. This leaves an interval of width at least a constant times $N^{1-n}$. [Folding](MaxwellND/CompressedScalarCellSeed.lean) · [Physical cutoff](MaxwellND/SharpQuasimode.lean) · [Periodic comparison](MaxwellND/PeriodicComparison.lean) · [Counting](MaxwellND/Cell.lean) |
| Pass to the whole space and one continuous coefficient | Smooth positive approximants retain a closed interval of the gap and restore the vacuum collar. A cell estimate on all phases implies bounded inversion on closed two-forms throughout physical space. Uniform convergence preserves all previously selected intervals. Unboundedness of the physical spectrum places them in infinitely many distinct bounded resolvent components. [Smooth approximants](MaxwellND/SmoothComposite.lean) · [Cell-to-space proof](MaxwellND/CellInsertion.lean) · [Insertion](MaxwellND/SeedInsertion.lean) · [Uniform limit](MaxwellND/Reduction.lean) |

The weak graph uses distributional $d$ and $\delta$. Magnetic coefficients are stored over ordered pairs of indices. This convention doubles the squared magnetic norm relative to summing over $i<j$, and the Green identity carries the corresponding factor of two. The variational characterization tests against every closed two-form whose codifferential is square-integrable. [Physical operator](MaxwellND/Operator.lean) · [Green identity](MaxwellND/Green.lean) · [Variational characterization](MaxwellND/FormRepresentation.lean)

## Reproduce the checks

Use the [pinned Lean toolchain](lean-toolchain) and run the following from this directory.

```sh
lake build
lake env lean CheckAllDimensions.lean
lake env lean CheckMilestones.lean
lake env lean Audit.lean
lake env lean Replay.lean
```

The target check requires a closed theorem whose type is exactly `MaxwellND.AllDimensionsCounterexample`. The axiom audit checks all project declarations, including private and generated helpers. Its allowed foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. A separate kernel replay starts from the pinned dependencies and rechecks every safe extension declaration. Shared compiler-generated congruence theorems have their statements compared and their proofs rechecked under fresh names. The replay transcript identifies a compiler-generated recursion helper for the Sobolev-order predicate. The kernel checks the logical definition and every theorem that uses it. [Target transcript](audit/all-dimensions.txt) · [Build](audit/build.txt) · [Axiom audit](audit/axioms.txt) · [Kernel replay](audit/replay.txt) · [File checksums](audit/SHA256SUMS)

## Provenance

Ammari, Gao and Qiu formulated the three-dimensional continuous scalar-dielectric conjecture in their work on planar TE modes. The root repository proves the counterexample for the original 3D curl operator. This extension uses the electric-one-form and magnetic-two-form Maxwell system in every dimension. Its one-dimensional Hill library, independent 3D theorem and several dimension-independent lemmas come from the pinned root development. The manifest records the source revision of every dependency. [Original conjecture, §1.3](https://arxiv.org/html/2611.20188v1#S1.SS3) · [Pinned 3D development](https://github.com/user8485720/maxwell-bethe-sommerfeld/tree/981ee416bfb9b23dcac84f236a2ab6e20299e78e) · [Manifest](lake-manifest.json)
