# Complete Maxwell spectral gaps in every dimension $n\ge3$

For every prescribed dimension $n\ge3$ and contrast $\alpha>0$, one continuous positive periodic scalar dielectric within $\alpha$ of vacuum has infinitely many distinct bounded gaps in its whole-space Maxwell spectrum. The electric field is a one-form, the magnetic flux is a closed two-form, and the permeability is one. The three-dimensional member is isospectral to the classical vector curl operator.

The manuscript gives the construction in four dimensions first, then proves the estimates for arbitrary $n$. The Lean package proves the quantified statement directly for every $n\ge3$ and builds separately from the root 3D library. [Manuscript (PDF)](maxwell-higher-dimensions.pdf) · [LaTeX source](maxwell-higher-dimensions.tex) · [Lean proof guide](lean/README.md) · [Complete Lean package (ZIP)](lean-formalization.zip)

The exact theorem is `MaxwellND.allDimensionsCounterexample`. Its proof includes weak-field regularity, a scalar medium with a complete gap, the full Bloch-phase localization, and retention of infinitely many gaps in a single uniformly convergent construction. [Theorem](lean/MaxwellND/Counterexample.lean) · [Formal statement](lean/MaxwellND/Statement.lean) · [Target check](lean/audit/all-dimensions.txt) · [Axiom audit](lean/audit/axioms.txt) · [Kernel replay](lean/audit/replay.txt)
