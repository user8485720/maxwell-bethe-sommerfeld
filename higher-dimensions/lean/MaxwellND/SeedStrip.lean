import MaxwellND.ScalarSeed
import MaxwellND.StripFamily
import MaxwellND.PhysicalSeedEstimate

/-! A fixed vacuum strip and simultaneous material bounds for a concrete seed. -/

noncomputable section

namespace MaxwellND.Cell.ScalarCellSeed

open Set Filter MeasureTheory SmoothComposite
open scoped BoundedContinuousFunction

local instance seedStripCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {n : ℕ} {t : ℝ}

private def stripRadius {b : Space n →ᵇ ℝ} (hb : SmoothCollar b) : ℝ :=
  min (1 / 2) (hb.2.2.2.choose / 2)

/-- Use the same strip at each integer compression, strictly inside the
background vacuum collar. The ellipticity bounds are common to every stage. -/
def toStripFamily (S : ScalarCellSeed n t) (b : Space n →ᵇ ℝ)
    (hb : SmoothCollar b) : StripFamily b t := by
  let bpos := periodic_uniform_lower_bound b hb.1 hb.2.1
  let spos := periodic_uniform_lower_bound S.coefficient S.isDielectric.1 S.positive
  let m := min bpos.choose spos.choose
  let M := max ‖b‖ ‖S.coefficient‖
  refine
    { seed := S.coefficient
      width := fun _ => stripRadius hb
      lower := m
      upper := M
      width_pos := fun _ => ?_
      width_le := fun _ => min_le_left _ _
      lower_pos := lt_min bpos.choose_spec.1 spos.choose_spec.1
      periodic := S.isDielectric.1
      smooth := S.smooth
      background_bounds := fun x => ?_
      seed_bounds := fun x => ?_
      flat := fun _ x hx => ?_
      contrast := fun x => ?_ }
  · exact lt_min (by norm_num) (div_pos hb.2.2.2.choose_spec.1 (by norm_num))
  · exact ⟨(min_le_left _ _).trans (bpos.choose_spec.2 x),
      (le_abs_self _).trans ((b.norm_coe_le_norm x).trans (le_max_left _ _))⟩
  · exact ⟨(min_le_right _ _).trans (spos.choose_spec.2 x),
      (le_abs_self _).trans ((S.coefficient.norm_coe_le_norm x).trans (le_max_right _ _))⟩
  · obtain ⟨i, j, hij⟩ := hx
    exact hb.2.2.2.choose_spec.2 x i j <|
      hij.trans_le ((min_le_right _ _).trans (by linarith [hb.2.2.2.choose_spec.1]))
  · have h := BoundedContinuousFunction.dist_coe_le_dist
      (f := S.coefficient) (g := BoundedContinuousFunction.const (Space n) 1) x
    change |S.coefficient x - 1| ≤ _ at h
    exact h.trans S.contrast.le

@[simp] theorem toStripFamily_seed (S : ScalarCellSeed n t) (b : Space n →ᵇ ℝ)
    (hb : SmoothCollar b) : (S.toStripFamily b hb).seed = S.coefficient := rfl

theorem toStripFamily_width_eq (S : ScalarCellSeed n t) (b : Space n →ᵇ ℝ)
    (hb : SmoothCollar b) (N M : ℕ) :
    (S.toStripFamily b hb).width N = (S.toStripFamily b hb).width M := rfl


/-- A fixed positive strip meets the reciprocal-width cutoff estimate
for every sufficiently large integer compression. -/
theorem toStripFamily_inv_width_eventually (S : ScalarCellSeed n t) (b : Space n →ᵇ ℝ)
    (hb : SmoothCollar b) :
    ∀ᶠ N : ℕ in atTop, ((S.toStripFamily b hb).width N)⁻¹ ≤ Real.sqrt N := by
  let w := (S.toStripFamily b hb).width 0
  have hw : 0 < w := (S.toStripFamily b hb).width_pos 0
  refine eventually_atTop.2 ⟨⌈w⁻¹ ^ 2⌉₊, fun N hN => ?_⟩
  have hpow : w⁻¹ ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  rw [toStripFamily_width_eq S b hb N 0]
  apply (sq_le_sq₀ (inv_nonneg.mpr hw.le) (Real.sqrt_nonneg _)).mp
  simpa only [Real.sq_sqrt (Nat.cast_nonneg N)] using hpow

/-- The compressed physical seed has one uniform first-order estimate
with gain \(K/N\) throughout its scaled frequency window. -/
theorem exists_toStripFamily_seedEstimate (S : ScalarCellSeed n t) (b : Space n →ᵇ ℝ)
    (hb : SmoothCollar b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ), 0 < N → ∀ k ∈ Floquet.momentumBox 1,
      ∀ ω ∈ Icc (Real.sqrt S.lower * N) (Real.sqrt S.upper * N),
      let pN := physicalPeriodic_of_invariant
        (integerRescale_periodic N (S.toStripFamily b hb).periodic)
      let tN := realOnCell pN (integerRescale N (S.toStripFamily b hb).seed).continuous
      SeedEstimate k (scalarMaterial tN tN.continuous.aemeasurable
        (realOnCell_aeBound pN (integerRescale N (S.toStripFamily b hb).seed).continuous))
        ω (K / (N : ℝ)) := by
  let s := S.toStripFamily b hb
  obtain ⟨ha, hab, hex⟩ := S.frequency_exclusion
  exact exists_uniform_integerRescale_seedEstimate s.seed s.periodic s.lower_pos
    (fun x => (s.seed_bounds x).1) ha hab.le hex

end MaxwellND.Cell.ScalarCellSeed
