import MaxwellND.ScalarSeed

/-! Discharge the scalar seed's remaining diagonal weak-regularity premise. -/

namespace MaxwellND.Cell

/-- Every positive-energy weak pair for a positive smooth diagonal unit cell
has the smooth electric representative required by the scalar seed construction. -/
theorem diagonalPairRegularity (n : ℕ) : DiagonalPairRegularity n := by
  intro lam hs hp hpositive k z hz B E hPair
  exact hasSmoothPeriodicRepresentative_of_smooth_diagonal_pair lam hs hp hpositive hz hPair

end MaxwellND.Cell
