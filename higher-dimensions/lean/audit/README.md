# Verification of the higher-dimensional theorem

The clean build started without compiled extension modules. Lean 4.27.0 rebuilt all 82 extension source modules and the umbrella, using the local caches of the exact pinned dependency revisions. The target checker found `MaxwellND.allDimensionsCounterexample` with the closed type `MaxwellND.AllDimensionsCounterexample`. [Build log](build.txt) · [Exact-target check](all-dimensions.txt)

The axiom audit covered all 2755 declarations in the 83 modules and found only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay independently checked all 2754 safe declarations against Mathlib and the pinned three-dimensional library. Lean skips the compiler-generated executable recursor `CellSobolev._unsafe_rec`. Its logical definition is among the rechecked declarations. Two automatically generated congruence theorems also occurred in the dependency environment. Replay compared their types and checked their proofs under fresh names. [Axiom report](axioms.txt) · [Kernel replay report](replay.txt) · [Selected theorems](milestones.txt)

[Reproduction commands](../README.md) · [SHA-256 checksums](SHA256SUMS)
