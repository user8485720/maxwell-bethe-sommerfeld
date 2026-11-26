import Maxwell.ScalarMaterial
import Maxwell.SeedScaling

/-! # Rescaling a smooth scalar cell to unit period -/
noncomputable section
namespace Maxwell
open Set
open scoped BoundedContinuousFunction ContDiff

/-- Compressing an integer-period medium by its period makes it unit-periodic. -/
theorem rescale_period_to_one {P : ℕ} (b : Space →ᵇ ℝ)
    (hp : Bloch.Periodic P (fun x => (b x : ℂ))) :
    InvariantUnder latticeTranslate (integerRescale P b) := by
  intro n x
  change b ((P : ℝ) • latticeTranslate n x) = b ((P : ℝ) • x)
  have he : (P : ℝ) • latticeTranslate n x = (P : ℝ) • x + Bloch.latticeVector P n := by
    ext j
    simp [latticeTranslate, Bloch.latticeVector, mul_add]
  rw [he]
  exact Complex.ofReal_injective (hp n _)

/-- A scalar native cell with a compact resolvent set yields a smooth unit-periodic
material with the scaled energies excluded and the same prescribed contrast. -/
theorem smooth_unit_seed_of_native_exclusion {P : ℕ} (hP : 0 < P) {α : ℝ}
    (ε : Space →ᵇ ℝ) (hp : Bloch.Periodic P (fun x => (ε x : ℂ)))
    (hpos : ∀ x, 0 < ε x) (hc : ContDiff ℝ ∞ (ε : Space → ℝ))
    {β : ℝ} (hβα : β < α) (hb : ∀ x, |ε x - 1| ≤ β)
    {Z : Set ℝ} (hex : ∀ z ∈ Z, RealResolvent ε z) :
    IsDielectric (integerRescale P ε) α ∧
      ContDiff ℝ ∞ (integerRescale P ε : Space → ℝ) ∧
      ∀ z ∈ Z, RealResolvent (integerRescale P ε) ((P : ℝ)^2 * z) := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hb 0)
  refine ⟨⟨rescale_period_to_one _ hp, fun x => hpos _, ?_⟩, ?_, ?_⟩
  · apply lt_of_le_of_lt _ hβα
    apply (BoundedContinuousFunction.dist_le hβ).mpr
    intro x
    exact hb ((P : ℝ) • x)
  · have hscale : ContDiff ℝ ∞ (fun x : Space => (P : ℝ) • x) := by fun_prop
    exact hc.comp hscale
  · intro z hz
    exact (realResolvent_dilation_iff ε (Units.mk0 (P : ℝ) (Nat.cast_ne_zero.mpr hP.ne')) z).mpr (hex z hz)

end Maxwell
