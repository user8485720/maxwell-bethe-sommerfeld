import MaxwellND.SeedInsertion
import MaxwellND.DiagonalRegularity

/-! Infinitely many complete positive gaps for the Maxwell operator on closed
magnetic two-forms in every finite spatial dimension at least three. -/
namespace MaxwellND
open scoped BoundedContinuousFunction

/-- For each prescribed dimension at least three and each positive contrast,
one continuous, positive, periodic scalar permittivity has infinitely many
distinct bounded positive resolvent components at unbounded squared frequency. -/
theorem allDimensionsCounterexample : AllDimensionsCounterexample := by
  intro n hn
  cases n with
  | zero => omega
  | succ D =>
    apply counterexample_of_scalarCellSeeds (by omega)
    intro α hα
    exact Cell.exists_scalarCellSeed D (by omega) hα (Cell.diagonalPairRegularity (D+1))

/-- In each fixed dimension at least three the spectrum can miss a point
above every threshold, even at arbitrarily small uniform contrast. -/
theorem not_eventual_halfLine (n : ℕ) (hn : 3 ≤ n) (α : ℝ) (hα : 0 < α) :
    ¬ ∀ ε : Space n →ᵇ ℝ, IsDielectric ε α → ∃ R : ℝ, Set.Ici R ⊆ RealSpectrum ε :=
  not_halfLine_of_counterexample (allDimensionsCounterexample n hn) α hα

end MaxwellND
