import Maxwell.CellModes
import Maxwell.CellPhysicalEstimate
import Maxwell.BrillouinBox
import Maxwell.Statement

/-! # Positive physical spectrum and exact Bloch-cell modes -/

noncomputable section
namespace Maxwell
open Set
open scoped BoundedContinuousFunction NNReal

/-- Triviality of every exact cell Maxwell kernel in a closed reciprocal box
excludes a nonzero squared frequency from the physical whole-space spectrum. -/
theorem realResolvent_of_noCellMode {T : ℝ} (hT : 0 < T) (ε : Space →ᵇ ℝ)
    {m : ℝ} (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (hp : Bloch.Periodic T (fun x => (ε x : ℂ)))
    {z : ℝ} (hz : z ≠ 0)
    (h : ∀ k ∈ Bloch.momentumBox T,
      Fiber.NoCellMode (2 * Real.pi / T) k (Fiber.cellMaterial hT.ne' ε hp) (z : ℂ)) :
    RealResolvent ε z := by
  obtain ⟨C, hC, hbound⟩ := Fiber.uniform_pairBound_of_noCellMode
    (by positivity : 0 < 2 * Real.pi / T) (Fiber.cellMaterial hT.ne' ε hp)
    (Complex.ofReal_ne_zero.mpr hz) hm (Fiber.cellMaterial_coercive hT.ne' ε hp hε)
    (Bloch.isCompact_momentumBox T) h
  let D : ℝ≥0 := ⟨C, hC.le⟩
  exact Bloch.realResolvent_of_uniform_cell_estimate hT ε hm hε hp z (2 * D)
    (Fiber.uniformPairEstimate_of_cellPairBound hT ε hp z D hbound)

/-- Every positive spectral energy of a bounded uniformly positive periodic scalar
dielectric has a nonzero exact eigenpair at one quasimomentum in the reciprocal box. -/
theorem exists_cellMode_of_mem_realSpectrum {T : ℝ} (hT : 0 < T) (ε : Space →ᵇ ℝ)
    {m : ℝ} (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (hp : Bloch.Periodic T (fun x => (ε x : ℂ)))
    {z : ℝ} (hz : 0 < z) (hs : z ∈ RealSpectrum ε) :
    ∃ k ∈ Bloch.momentumBox T, ∃ H E : Fiber.CellL2, (H ≠ 0 ∨ E ≠ 0) ∧
      Fiber.CellCurl (2 * Real.pi / T) k H (Fiber.cellMaterial hT.ne' ε hp E) ∧
      Fiber.CellCurl (2 * Real.pi / T) k E ((z : ℂ) • H) := by
  classical
  by_contra! hnone
  apply hs
  apply realResolvent_of_noCellMode hT ε hm hε hp hz.ne'
  intro k hk H E hH hE
  by_contra! hbad
  have hh : H ≠ 0 ∨ E ≠ 0 := by tauto
  exact hnone k hk H E hh hH hE

/-- Openness of the physical resolvent supplies a positive-width interval
once one energy above the threshold has been excluded. -/
theorem finiteGapInsertion_of_resolventPoint
    (h : ∀ b : Space →ᵇ ℝ, SmoothCollarDielectric b → ∀ t : ℝ, 0 < t → ∀ R : ℝ,
      ∃ (b' : Space →ᵇ ℝ) (z : ℝ), SmoothCollarDielectric b' ∧ dist b b' ≤ t ∧
        R < z ∧ RealResolvent b' z) : FiniteGapInsertion := by
  intro b hb t ht R
  obtain ⟨b', z, hb', hd, hz, hr⟩ := h b hb t ht R
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_realResolvent b') z hr
  refine ⟨b', z, z + δ / 2, hb', hd, hz, by linarith, fun y hy => ?_⟩
  apply not_not_intro
  apply hball
  change dist y z < δ
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
  linarith [hy.2]

/-- To insert infinitely many complete gaps, it suffices to construct each
new smooth unit-periodic coefficient and one high energy with trivial kernels
throughout its reciprocal box. -/
theorem continuousDielectricCounterexample_of_cellModeExclusion
    (insert : ∀ b : Space →ᵇ ℝ, SmoothCollarDielectric b → ∀ t : ℝ, 0 < t → ∀ R : ℝ,
      ∃ (b' : Space →ᵇ ℝ) (z : ℝ) (hp : Bloch.Periodic 1 (fun x => (b' x : ℂ))),
        SmoothCollarDielectric b' ∧ dist b b' ≤ t ∧ R < z ∧ 0 < z ∧
        ∀ k ∈ Bloch.momentumBox 1,
          Fiber.NoCellMode (2 * Real.pi) k (Fiber.cellMaterial one_ne_zero b' hp) (z : ℂ)) :
    ContinuousDielectricCounterexample := by
  apply continuousDielectricCounterexample_of_finiteGapInsertion
  apply finiteGapInsertion_of_resolventPoint
  intro b hb t ht R
  obtain ⟨b', z, hp, hb', hd, hzR, hz, hn⟩ := insert b hb t ht R
  obtain ⟨m, hm, he⟩ := periodic_uniform_lower_bound b' hb'.1 hb'.2.1
  refine ⟨b', z, hb', hd, hzR, realResolvent_of_noCellMode zero_lt_one b' hm he hp hz.ne' ?_⟩
  simpa only [div_one] using hn

end Maxwell
