import Maxwell.FiberModes
import Maxwell.PairEstimate
import Maxwell.WaveShift

/-! # Uniform cell estimates from exclusion of exact Maxwell pairs -/

noncomputable section
namespace Maxwell.Fiber
open Set

/-- The only exact pair at the specified cell energy is zero. Fields belong
to the full Fourier curl graph, and the coefficient acts on the full electric field. -/
def NoCellMode (a : ℝ) (k : Wave) (A : CellL2 →L[ℂ] CellL2) (z : ℂ) : Prop :=
  ∀ H E, CellCurl a k H (A E) → CellCurl a k E (z • H) → H = 0 ∧ E = 0

/-- The estimate is equivalent to exclusion of exact solutions at a nonzero
energy for any bounded coercive material on the cell. -/
theorem noCellMode_iff_pairBound {a : ℝ} (ha : 0 < a) (k : Wave)
    (A : CellL2 →L[ℂ] CellL2) {z : ℂ} (hz : z ≠ 0)
    {m : ℝ} (hm : 0 < m) (hA : ∀ v, m * ‖v‖^2 ≤ (inner ℂ v (A v)).re) :
    NoCellMode a k A z ↔ ∃ C : ℝ, 0 < C ∧ CellPairBound a k A z C := by
  constructor
  · intro hn
    obtain ⟨C, hC, h⟩ := Maxwell.pair_estimate_of_magnetic_compactness (CellCurl a k) A z hm hA
      (fun {_ _ _ _} h₁ h₂ => h₁.sub h₂) (fun s {_ _} h₁ => h₁.smul s)
      (fun {_ _ _ _} h₁ h₂ => (h₂.green h₁).symm)
      (isClosed_cellCurl _ _) (magnetic_compactness ha k A hz) hn
    exact ⟨C, hC, fun H E c d hc hd => h H c E d hc hd⟩
  · rintro ⟨C, _, h⟩ H E hc hd
    have hnorm := h H E _ _ hc hd
    simp only [sub_self, norm_zero, add_zero, mul_zero] at hnorm
    exact ⟨norm_eq_zero.mp (by linarith [norm_nonneg H, norm_nonneg E]),
      norm_eq_zero.mp (by linarith [norm_nonneg H, norm_nonneg E])⟩

/-- A single estimate suffices throughout a compact set of Bloch momenta if
each of its exact Maxwell kernels is trivial. -/
theorem uniform_pairBound_of_noCellMode {a : ℝ} (ha : 0 < a) (A : CellL2 →L[ℂ] CellL2)
    {z : ℂ} (hz : z ≠ 0) {m : ℝ} (hm : 0 < m)
    (hA : ∀ v, m * ‖v‖^2 ≤ (inner ℂ v (A v)).re)
    {K : Set Wave} (hK : IsCompact K) (h : ∀ k ∈ K, NoCellMode a k A z) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ K, CellPairBound a k A z C :=
  exists_uniform_cellPairBound_on_compact hK fun k hk =>
    (noCellMode_iff_pairBound ha k A hz hm hA).mp (h k hk)

end Maxwell.Fiber
