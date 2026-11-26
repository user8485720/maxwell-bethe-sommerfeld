import MaxwellND.GaugePair
import MaxwellND.SharpCollar

/-! Apply the exact gauge-reset transfer to the concrete nested face collar. -/
noncomputable section
namespace MaxwellND.Cell
open MeasureTheory MaxwellND.SmoothComposite
open Maxwell (InvariantUnder)
open scoped BoundedContinuousFunction
local instance gaugeSharpCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
variable {n : ℕ}

/-- The two numerical outputs of sharp collar localization give a genuine
alternating periodic quasimode for the same scalar whole-cell material. -/
theorem periodic_quasimode_of_sharp_collar {a : Torus n → ℝ}
    (ha : AEMeasurable a volume) {M : ℝ} (hM : ∀ᵐ x ∂volume, |a x| ≤ M)
    {k : Symbol.Wavevector n} {w : ℝ} (hw : 0 < w)
    {freq : ℝ} (hfreq : freq ≠ 0) {B : Magnetic n} {E : Electric n}
    (hpair : FrequencyPair k (scalarMaterial a ha hM) freq B E) {η ρ : ℝ}
    (hloss : ‖B - (B - (actualCollarCutoff n w 0).b B)‖ +
      ‖E - (E - (actualCollarCutoff n w 0).e E)‖ ≤ η)
    (hdefect : ‖(actualCollarCommutator k w 0).d E‖ +
      ‖(actualCollarCommutator k w 0).δ B‖ ≤ ρ) :
    ∃ (U : Magnetic n) (V : Electric n) (F : Magnetic n) (D : Electric n),
      (∀ j, Alternating (U j)) ∧ Exterior 0 V F ∧ Codifferential 0 U D ∧
      ‖B‖ - η ≤ ‖U‖ ∧
      ‖F - (freq:ℂ) • U‖ + ‖D - (freq:ℂ) • scalarMaterial a ha hM V‖ ≤ ρ := by
  let r := w / ((2*(n:ℝ)+3)*Real.pi)
  have hr : 0 < r := div_pos hw (by positivity)
  have hf : ∀ x i (m : ℤ), |x i - (m : ℝ)| < r → (collarMask n w 0 x : ℂ) = 1 := by
    intro x i m hm
    have h := collarMask_one_inside hw (x := x) ⟨i,m,hm⟩
    exact_mod_cast h
  apply periodic_quasimode_from_collar_bounds ha hM hr (collarMaskSmooth₂ n w 0)
    (collarMaskPeriodic n w 0) hf hfreq hpair _ hdefect
  rw [sub_sub_cancel, sub_sub_cancel] at hloss
  exact (le_add_of_nonneg_right (norm_nonneg ((actualCollarCutoff n w 0).e E))).trans hloss


/-- The compressed-seed estimate yields an actual zero-momentum quasimode
for the sharp strip composite. The cutoff, its derivatives, and the phase
reset are all realized on the same torus coefficient operators. -/
theorem periodic_quasimode_of_sharp_pair {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space n →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) {M : ℝ}
    (hA : ∀ᵐ x ∂volume, |piecewiseCompositeOnTorus w b s hb hs x| ≤ M)
    (hS : ∀ᵐ x ∂volume, |fullSeedOnTorus s hs x| ≤ M)
    {k : Symbol.Wavevector n} {N K freq : ℝ} (hN : 0 < N) (hK : 0 ≤ K)
    (hwidth : w⁻¹ ≤ Real.sqrt N)
    {B : Magnetic n} {E : Electric n} (hnorm : ‖B‖ + ‖E‖ ≤ 1)
    (hp : FrequencyPair k
      (scalarMaterial _ (piecewiseCompositeOnTorus_measurable w b s hb hs).aemeasurable hA) freq B E)
    (hfreq : freq ≠ 0)
    (hseed : SeedEstimate k
      (scalarMaterial _ (fullSeedOnTorus s hs).continuous.measurable.aemeasurable hS) freq (K/N)) :
    let C := collarCommutatorConstant n
    ∃ (U : Magnetic n) (V : Electric n) (F : Magnetic n) (D : Electric n),
      (∀ j, Alternating (U j)) ∧ Exterior 0 V F ∧ Codifferential 0 U D ∧
      ‖B‖ - (K*C)^(2*n) / N^n ≤ ‖U‖ ∧
      ‖F - (freq:ℂ) • U‖ + ‖D - (freq:ℂ) •
        scalarMaterial _ (piecewiseCompositeOnTorus_measurable w b s hb hs).aemeasurable hA V‖ ≤
        (C * (K*C)^(2*n)) * Real.sqrt N / N^n := by
  obtain ⟨_,_,hloss,hdefect⟩ :=
    localize_sharp_pair hw hw' b s hb hs hA hS hN hK hwidth hnorm hp hfreq hseed
  exact periodic_quasimode_of_sharp_collar
    (piecewiseCompositeOnTorus_measurable w b s hb hs).aemeasurable hA hw hfreq hp hloss hdefect

end MaxwellND.Cell
