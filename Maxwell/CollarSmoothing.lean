import Maxwell.SeedScaling
import Maxwell.CellMeasure
import Maxwell.CellMaterial
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Smooth periodic approximation of the collared composite -/

noncomputable section
namespace Maxwell.CollarSmoothing

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Open strips of width `w` around all integer coordinate planes. -/
def stripe (w : ℝ) : Set Space :=
  {x | ∃ i : Fin 3, ∃ n : ℤ, |x i - (n : ℝ)| < w}

/-- The coordinate planes themselves, across all cells. -/
def integerFaces : Set Space := {x | ∃ i : Fin 3, ∃ n : ℤ, x i = (n : ℝ)}

private def faceScore (t : ℝ) := Real.sin (Real.pi * t) ^ 2

private theorem score_nonneg (t : ℝ) : 0 ≤ faceScore t := sq_nonneg _

private theorem score_smooth : ContDiff ℝ ∞ faceScore := by
  unfold faceScore
  fun_prop

private theorem score_periodic : Function.Periodic faceScore 1 := by
  intro t
  simp only [faceScore, mul_add, mul_one, Real.sin_add_pi, neg_sq]

private theorem score_add_int (t : ℝ) (n : ℤ) : faceScore (t + (n : ℝ)) = faceScore t := by
  simpa only [zsmul_eq_mul, mul_one] using (score_periodic.zsmul n) t

private theorem score_zero_iff (t : ℝ) : faceScore t = 0 ↔ ∃ n : ℤ, t = (n : ℝ) := by
  unfold faceScore
  rw [pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0), Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (mul_right_cancel₀ Real.pi_ne_zero (hn.trans (mul_comm _ _))).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, mul_comm _ _⟩

private theorem score_abs (t : ℝ) : faceScore |t| = faceScore t := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · simp [abs_of_neg h, faceScore, mul_neg, Real.sin_neg]

private theorem score_strictMono : StrictMonoOn faceScore (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hmem (t : ℝ) (ht : t ∈ Icc 0 (1/2)) :
      Real.pi * t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · linarith [Real.pi_pos, mul_nonneg Real.pi_pos.le ht.1]
    · simpa only [mul_one_div, mul_one] using mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
  have hlt := Real.strictMonoOn_sin (hmem x hx) (hmem y hy)
    (mul_lt_mul_of_pos_left hxy Real.pi_pos)
  have hn (t : ℝ) (ht : t ∈ Icc 0 (1/2)) : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1) (by
      have h := (hmem t ht).2
      linarith [Real.pi_pos])
  exact (sq_lt_sq₀ (hn x hx) (hn y hy)).mpr hlt

private theorem score_lt_iff {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2) (t : ℝ) :
    faceScore t < faceScore w ↔ ∃ n : ℤ, |t - (n : ℝ)| < w := by
  have htw : w ∈ Icc 0 (1/2) := ⟨hw.le, hw'⟩
  have hshift (n : ℤ) : faceScore |t - (n : ℝ)| = faceScore t := by
    rw [score_abs]
    simpa using score_add_int t (-n)
  constructor
  · intro ht
    let n := ⌊t + 1/2⌋
    have hleft : (n : ℝ) ≤ t + 1/2 := Int.floor_le _
    have hright : t + 1/2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hdist : |t - (n : ℝ)| ∈ Icc 0 (1/2) :=
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    exact ⟨n, (score_strictMono.lt_iff_lt hdist htw).mp ((hshift n).trans_lt ht)⟩
  · rintro ⟨n, hn⟩
    rw [← hshift n]
    exact score_strictMono ⟨abs_nonneg _, hn.le.trans hw'⟩ htw hn

private def outerGate (w : ℝ) (n : ℕ) (t : ℝ) :=
  Real.smoothTransition (((n : ℝ) + 1) * (faceScore w - faceScore t))

private def innerGate (n : ℕ) (t : ℝ) :=
  Real.smoothTransition (((n : ℝ) + 1) * faceScore t - 1)

/-- The first product removes a smaller neighborhood of every exact face.
The second factor tends to the indicator of the union of the strips. -/
def stripeMask (w : ℝ) (n : ℕ) (x : Space) : ℝ :=
  (∏ i : Fin 3, innerGate n (x i)) * (1 - ∏ i : Fin 3, (1 - outerGate w n (x i)))

theorem stripeMask_smooth (w : ℝ) (n : ℕ) : ContDiff ℝ ∞ (stripeMask w n) := by
  have houter (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space => outerGate w n (x i)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul
      (contDiff_const.sub (score_smooth.comp (contDiff_apply ℝ ℝ i))))
  have hinner (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space => innerGate n (x i)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul
      (score_smooth.comp (contDiff_apply ℝ ℝ i))).sub contDiff_const)
  exact (contDiff_prod fun i _ => hinner i).mul
    (contDiff_const.sub (contDiff_prod fun i _ => contDiff_const.sub (houter i)))

theorem stripeMask_periodic (w : ℝ) (n : ℕ) :
    InvariantUnder latticeTranslate (stripeMask w n) := by
  intro m x
  simp only [stripeMask, innerGate, outerGate, latticeTranslate, score_add_int]

theorem stripeMask_bounds (w : ℝ) (n : ℕ) (x : Space) :
    stripeMask w n x ∈ Icc (0 : ℝ) 1 := by
  have hA₀ : 0 ≤ ∏ i : Fin 3, innerGate n (x i) :=
    Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _
  have hA₁ : (∏ i : Fin 3, innerGate n (x i)) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => Real.smoothTransition.nonneg _)
      (fun _ _ => Real.smoothTransition.le_one _)
  have hB₀ : 0 ≤ ∏ i : Fin 3, (1 - outerGate w n (x i)) :=
    Finset.prod_nonneg fun _ _ => sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hB₁ : (∏ i : Fin 3, (1 - outerGate w n (x i))) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => sub_nonneg.mpr (Real.smoothTransition.le_one _))
      (fun _ _ => sub_le_self _ (Real.smoothTransition.nonneg _))
  exact ⟨mul_nonneg hA₀ (sub_nonneg.mpr hB₁),
    mul_le_one₀ hA₁ (sub_nonneg.mpr hB₁) (sub_le_self _ hB₀)⟩

theorem stripeMask_zero_off_stripe {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2) (n : ℕ)
    {x : Space} (hx : x ∉ stripe w) : stripeMask w n x = 0 := by
  have hzero (i : Fin 3) : outerGate w n (x i) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply sub_nonpos.mpr
    exact le_of_not_gt fun h => hx ⟨i, (score_lt_iff hw hw' (x i)).mp h⟩
  simp [stripeMask, hzero]

/-- Each approximating mask vanishes on an open collar of the integer faces. -/
theorem stripeMask_zero_on_collar (w : ℝ) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : Space) (i : Fin 3) (m : ℤ),
      |x i - (m : ℝ)| < r → stripeMask w n x = 0 := by
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hcont := score_smooth.continuous.continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨r, hr, hsmall⟩ := hcont ((n : ℝ) + 1)⁻¹ (inv_pos.mpr hpos)
  refine ⟨r, hr, fun x i m hx => ?_⟩
  have h := hsmall (x := x i - (m : ℝ)) (by simpa [Real.dist_eq] using hx)
  have hscore0 : faceScore 0 = 0 := by simp [faceScore]
  rw [hscore0, Real.dist_eq, sub_zero, abs_of_nonneg (score_nonneg _)] at h
  have heq : faceScore (x i - (m : ℝ)) = faceScore (x i) := by
    simpa using score_add_int (x i) (-m)
  rw [heq] at h
  have hz : innerGate n (x i) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact sub_nonpos.mpr (by
      rw [← one_div] at h
      have hh := (lt_div_iff₀ hpos).mp h
      simpa [mul_comm] using hh.le)
  unfold stripeMask
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul]

private theorem eventually_scaled_ge {d : ℝ} (hd : 0 < d) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ ((n : ℝ) + 1) * d := by
  obtain ⟨N, hN⟩ := exists_nat_ge (C / d)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (div_le_iff₀ hd).mp
  exact hN.trans ((Nat.cast_le.mpr hn).trans (by linarith))

/-- Off the exact faces the approximants eventually equal the sharp indicator.
In particular no null-set argument is needed for the outer strip boundary. -/
theorem stripeMask_eventually_eq_indicator {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2) (x : Space)
    (hx : x ∉ integerFaces) :
    ∀ᶠ n : ℕ in atTop, stripeMask w n x = (stripe w).indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x ∈ stripe w
  · have hs : ∃ i : Fin 3, ∃ k : ℤ, |x i - (k : ℝ)| < w := h
    obtain ⟨i, hix⟩ := hs
    have ho : ∀ᶠ n : ℕ in atTop, outerGate w n (x i) = 1 :=
      (eventually_scaled_ge (sub_pos.mpr ((score_lt_iff hw hw' (x i)).mpr hix)) 1).mono
        fun _ hn => Real.smoothTransition.one_of_one_le hn
    have ha : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 3, innerGate n (x j) = 1 := by
      apply eventually_all.mpr
      intro j
      have hpos : 0 < faceScore (x j) := (score_nonneg _).lt_of_ne fun hz =>
        hx ⟨j, (score_zero_iff _).mp hz.symm⟩
      exact (eventually_scaled_ge hpos 2).mono fun _ hn =>
        Real.smoothTransition.one_of_one_le (by linarith)
    filter_upwards [ha, ho] with n hn hi
    have hprod : (∏ j : Fin 3, (1 - outerGate w n (x j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, sub_self])
    simp [stripeMask, hn, hprod, Set.indicator_of_mem h]
  · exact Eventually.of_forall fun n => by
      rw [stripeMask_zero_off_stripe hw hw' n h, Set.indicator_of_notMem h]

theorem volume_integerFaces : volume integerFaces = 0 := by
  classical
  have he : integerFaces = ⋃ i : Fin 3, ⋃ m : ℤ, {x : Space | x i = (m : ℝ)} := by
    ext x
    simp [integerFaces]
  rw [he, measure_iUnion_null_iff]
  intro i
  rw [measure_iUnion_null_iff]
  intro m
  let S (j : Fin 3) : Set ℝ := if j = i then {(m : ℝ)} else univ
  have hS : {x : Space | x i = (m : ℝ)} = univ.pi S := by
    ext x
    simp only [mem_setOf_eq, mem_univ_pi]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst j; simp [S, h]
      · simp [S, hj]
    · intro h
      simpa [S] using h i
  rw [hS, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [S])

/-- The piecewise coefficient, replacing the background by the seed in the strips. -/
def piecewiseComposite (w : ℝ) (b s : Space → ℝ) : Space → ℝ := by
  classical
  exact (stripe w).piecewise s b

/-- A smooth blend with the explicit masks. -/
def smoothComposite (w : ℝ) (b s : Space →ᵇ ℝ) (n : ℕ) : Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (1 - stripeMask w n x) * b x + stripeMask w n x * s x)
    (((continuous_const.sub (stripeMask_smooth w n).continuous).mul b.continuous).add
      ((stripeMask_smooth w n).continuous.mul s.continuous))
    (‖b‖ + ‖s‖) (fun x => by
      have h := stripeMask_bounds w n x
      have h1 : ‖1 - stripeMask w n x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr h.2)]
        exact sub_le_self _ h.1
      have h2 : ‖stripeMask w n x‖ ≤ 1 := (Real.norm_of_nonneg h.1).trans_le h.2
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_mul h1 (b.norm_coe_le_norm x) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      · rw [norm_mul]
        exact (mul_le_mul h2 (s.norm_coe_le_norm x) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _))

@[simp] theorem smoothComposite_apply (w : ℝ) (b s : Space →ᵇ ℝ) (n : ℕ) (x : Space) :
    smoothComposite w b s n x = (1 - stripeMask w n x) * b x + stripeMask w n x * s x := rfl

theorem smoothComposite_periodic (w : ℝ) (b s : Space →ᵇ ℝ) (n : ℕ)
    (hb : InvariantUnder latticeTranslate b) (hs : InvariantUnder latticeTranslate s) :
    InvariantUnder latticeTranslate (smoothComposite w b s n) := by
  intro m x
  simp only [smoothComposite_apply, stripeMask_periodic w n m x, hb m x, hs m x]

theorem smoothComposite_smooth (w : ℝ) (b s : Space →ᵇ ℝ) (n : ℕ)
    (hb : ContDiff ℝ ∞ (b : Space → ℝ)) (hs : ContDiff ℝ ∞ (s : Space → ℝ)) :
    ContDiff ℝ ∞ (smoothComposite w b s n : Space → ℝ) :=
  ((contDiff_const.sub (stripeMask_smooth w n)).mul hb).add ((stripeMask_smooth w n).mul hs)

theorem smoothComposite_mem_Icc (w : ℝ) (b s : Space →ᵇ ℝ) (n : ℕ) {m M : ℝ}
    (hb : ∀ x, b x ∈ Icc m M) (hs : ∀ x, s x ∈ Icc m M) (x : Space) :
    smoothComposite w b s n x ∈ Icc m M := by
  have h := stripeMask_bounds w n x
  have h₁ := sub_nonneg.mpr h.2
  change m ≤ smoothComposite w b s n x ∧ smoothComposite w b s n x ≤ M
  rw [smoothComposite_apply]
  constructor
  · have hg := add_le_add (mul_le_mul_of_nonneg_left (hb x).1 h₁)
      (mul_le_mul_of_nonneg_left (hs x).1 h.1)
    linarith only [hg]
  · have hg := add_le_add (mul_le_mul_of_nonneg_left (hb x).2 h₁)
      (mul_le_mul_of_nonneg_left (hs x).2 h.1)
    linarith only [hg]

/-- The approximation keeps the vacuum collar and never exceeds the seed contrast
relative to the background, when the background is vacuum on the insertion strips. -/
theorem smoothComposite_collared {w δ : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space →ᵇ ℝ) (n : ℕ) (hb : SmoothCollarDielectric b)
    (hs : InvariantUnder latticeTranslate s) (hss : ContDiff ℝ ∞ (s : Space → ℝ))
    (hsp : ∀ x, 0 < s x) (hflat : ∀ x ∈ stripe w, b x = 1)
    (hδ : 0 ≤ δ) (hcontrast : ∀ x, |s x - 1| ≤ δ) :
    SmoothCollarDielectric (smoothComposite w b s n) ∧
      dist (smoothComposite w b s n) b ≤ δ := by
  obtain ⟨r, hr, hbr⟩ := hb.2.2.2
  obtain ⟨r', hr', hmr⟩ := stripeMask_zero_on_collar w n
  refine ⟨⟨smoothComposite_periodic w b s n hb.1 hs, ?_,
    smoothComposite_smooth w b s n hb.2.2.1 hss, min r r', lt_min hr hr', ?_⟩, ?_⟩
  · intro x
    have ha := stripeMask_bounds w n x
    let m := min (b x) (s x)
    have hm : 0 < m := lt_min (hb.2.1 x) (hsp x)
    rw [smoothComposite_apply]
    have hlow := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (b x) (s x))
      (sub_nonneg.mpr ha.2)) (mul_le_mul_of_nonneg_left (min_le_right (b x) (s x)) ha.1)
    exact hm.trans_le (by linarith [show m = min (b x) (s x) from rfl])
  · intro x i k hx
    rw [smoothComposite_apply, hmr x i k (hx.trans_le (min_le_right _ _)),
      hbr x i k (hx.trans_le (min_le_left _ _))]
    ring
  · apply (BoundedContinuousFunction.dist_le hδ).mpr
    intro x
    rw [Real.dist_eq, smoothComposite_apply, show
      (1 - stripeMask w n x) * b x + stripeMask w n x * s x - b x =
        stripeMask w n x * (s x - b x) by ring]
    by_cases hx : x ∈ stripe w
    · rw [abs_mul, abs_of_nonneg (stripeMask_bounds w n x).1, hflat x hx]
      exact (mul_le_mul (stripeMask_bounds w n x).2 (hcontrast x) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · rw [stripeMask_zero_off_stripe hw hw' n hx, zero_mul, abs_zero]
      exact hδ

/-- Unit-periodic real coefficients give complex periodic functions for torus descent. -/
theorem blochPeriodic_of_invariant {f : Space → ℝ} (hf : InvariantUnder latticeTranslate f) :
    Bloch.Periodic 1 (fun x => (f x : ℂ)) := by
  intro m x
  have h : x + Bloch.latticeVector 1 m = latticeTranslate m x := by
    funext i
    simp [Bloch.latticeVector, latticeTranslate]
  change (f (x + Bloch.latticeVector 1 m) : ℂ) = (f x : ℂ)
  rw [h, hf m x]

private def torusScoreC (i : Fin 3) : C(Bloch.BrillouinTorus, ℂ) :=
  Fiber.descendCell (T := 1) one_ne_zero
    (blochPeriodic_of_invariant (f := fun x => faceScore (x i)) (fun m x => score_add_int (x i) (m i)))
    (Complex.continuous_ofReal.comp (score_smooth.continuous.comp (continuous_apply i)))

private def torusScore (i : Fin 3) (q : Bloch.BrillouinTorus) : ℝ := (torusScoreC i q).re

@[simp] private theorem torusScore_projection (i : Fin 3) (x : Space) :
    torusScore i (Fiber.cellProjection 1 x) = faceScore (x i) := by
  unfold torusScore torusScoreC
  rw [Fiber.descendCell_projection, Complex.ofReal_re]

private theorem torusScore_measurable (i : Fin 3) : Measurable (torusScore i) :=
  Complex.continuous_re.comp (torusScoreC i).continuous |>.measurable

private def torusStripe (w : ℝ) : Set Bloch.BrillouinTorus :=
  ⋃ i : Fin 3, {q | torusScore i q < faceScore w}

private def torusFaces : Set Bloch.BrillouinTorus :=
  ⋃ i : Fin 3, {q | torusScore i q = 0}

private theorem cellProjection_one_measurable : Measurable (Fiber.cellProjection 1) :=
  (continuous_pi fun i => QuotientAddGroup.continuous_mk.comp
    ((continuous_apply i : Continuous fun x : Bloch.Space => x i).div_const 1)).measurable

private theorem volume_torusFaces : volume torusFaces = 0 := by
  have hp : Fiber.cellProjection 1 ⁻¹' torusFaces = integerFaces := by
    ext x
    simp [torusFaces, integerFaces, score_zero_iff]
  have hm : MeasurableSet torusFaces := MeasurableSet.iUnion fun i =>
    (torusScore_measurable i) (measurableSet_singleton (0 : ℝ))
  have hmap := Fiber.map_cellProjection (by norm_num : (0 : ℝ) < 1)
  have he : Measure.map (Fiber.cellProjection 1)
        (volume.restrict (Bloch.cellAt 1 0)) = volume := by simpa using hmap
  rw [← he, Measure.map_apply cellProjection_one_measurable hm, hp]
  exact le_antisymm
    (((Measure.restrict_le_self (μ := volume) (s := Bloch.cellAt 1 0)) integerFaces).trans_eq
      volume_integerFaces)
    (zero_le _)

private def torusMaterial (b : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (q : Bloch.BrillouinTorus) : ℝ :=
  (Fiber.materialOnTorus (T := 1) one_ne_zero b (blochPeriodic_of_invariant hb) q).re

@[simp] private theorem torusMaterial_projection (b : Space →ᵇ ℝ)
    (hb : InvariantUnder latticeTranslate b) (x : Space) :
    torusMaterial b hb (Fiber.cellProjection 1 x) = b x := by
  simp [torusMaterial]

private theorem torusMaterial_measurable (b : Space →ᵇ ℝ)
    (hb : InvariantUnder latticeTranslate b) : Measurable (torusMaterial b hb) :=
  Complex.continuous_re.comp (Fiber.materialOnTorus _ _ _).continuous |>.measurable

/-- The actual piecewise coefficient, descended to the unit torus. -/
def piecewiseCompositeOnTorus (w : ℝ) (b s : Space →ᵇ ℝ)
    (hb : InvariantUnder latticeTranslate b) (hs : InvariantUnder latticeTranslate s) :
    Bloch.BrillouinTorus → ℝ := by
  classical
  exact (torusStripe w).piecewise (torusMaterial s hs) (torusMaterial b hb)

theorem piecewiseCompositeOnTorus_measurable (w : ℝ) (b s : Space →ᵇ ℝ)
    (hb : InvariantUnder latticeTranslate b) (hs : InvariantUnder latticeTranslate s) :
    Measurable (piecewiseCompositeOnTorus w b s hb hs) := by
  classical
  exact (torusMaterial_measurable s hs).piecewise
    (MeasurableSet.iUnion fun i => measurableSet_lt (torusScore_measurable i) measurable_const)
    (torusMaterial_measurable b hb)

theorem piecewiseCompositeOnTorus_projection {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) (x : Space) :
    piecewiseCompositeOnTorus w b s hb hs (Fiber.cellProjection 1 x) =
      piecewiseComposite w b s x := by
  have hmem : Fiber.cellProjection 1 x ∈ torusStripe w ↔ x ∈ stripe w := by
    simp [torusStripe, stripe, score_lt_iff hw hw']
  by_cases hx : x ∈ stripe w
  · have hq := hmem.mpr hx
    simp [piecewiseCompositeOnTorus, piecewiseComposite, hx, hq]
  · have hq : Fiber.cellProjection 1 x ∉ torusStripe w := fun h => hx (hmem.mp h)
    simp [piecewiseCompositeOnTorus, piecewiseComposite, hx, hq]

theorem piecewiseCompositeOnTorus_mem_Icc {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) {m M : ℝ}
    (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M) (q : Bloch.BrillouinTorus) :
    piecewiseCompositeOnTorus w b s hb hs q ∈ Icc m M := by
  obtain ⟨x, rfl⟩ := Fiber.cellProjection_surjective (T := 1) one_ne_zero q
  rw [piecewiseCompositeOnTorus_projection hw hw' b s hb hs x]
  by_cases hx : x ∈ stripe w
  · simpa [piecewiseComposite, hx] using hsl x
  · simpa [piecewiseComposite, hx] using hbl x

private theorem smoothComposite_norm_bound (w : ℝ) (b s : Space →ᵇ ℝ) (n : ℕ) :
    ‖smoothComposite w b s n‖ ≤ ‖b‖ + ‖s‖ := by
  unfold smoothComposite
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

/-- The explicit smooth composites converge in the unit-torus `L¹` norm
to the actual sharp seed/background interface. -/
theorem tendsto_smoothComposite_cell_l1 {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) :
    Tendsto (fun n => eLpNorm
      ((fun q => (Fiber.materialOnTorus (T := 1) one_ne_zero (smoothComposite w b s n)
        (blochPeriodic_of_invariant (smoothComposite_periodic w b s n hb hs)) q).re) -
          piecewiseCompositeOnTorus w b s hb hs) 1 volume) atTop (𝓝 0) := by
  let r := piecewiseCompositeOnTorus w b s hb hs
  let u (n : ℕ) := torusMaterial _ (smoothComposite_periodic w b s n hb hs)
  change Tendsto (fun n => eLpNorm (u n - r) 1 volume) atTop (𝓝 0)
  simp_rw [eLpNorm_one_eq_lintegral_enorm]
  have hlim : ∀ᵐ q ∂volume, Tendsto (fun n => ‖(u n - r) q‖ₑ) atTop (𝓝 0) := by
    have hAE : ∀ᵐ q ∂volume, q ∉ torusFaces := ae_iff.mpr (by simpa using volume_torusFaces)
    filter_upwards [hAE] with q hq
    obtain ⟨x, rfl⟩ := Fiber.cellProjection_surjective (T := 1) one_ne_zero q
    have hx : x ∉ integerFaces := by
      simpa [torusFaces, integerFaces, score_zero_iff] using hq
    apply tendsto_const_nhds.congr'
    filter_upwards [stripeMask_eventually_eq_indicator hw hw' x hx] with n hn
    change (0 : ℝ≥0∞) = ‖u n (Fiber.cellProjection 1 x) - r (Fiber.cellProjection 1 x)‖ₑ
    rw [show u n (Fiber.cellProjection 1 x) = smoothComposite w b s n x from torusMaterial_projection _ _ _,
      show r (Fiber.cellProjection 1 x) = piecewiseComposite w b s x from
        piecewiseCompositeOnTorus_projection hw hw' b s hb hs x, smoothComposite_apply, hn]
    by_cases hxw : x ∈ stripe w
    · simp [piecewiseComposite, hxw]
    · simp [piecewiseComposite, hxw]
  have hdom (n : ℕ) : ∀ᵐ q ∂volume, ‖(u n - r) q‖ₑ ≤ ‖(2 * (‖b‖ + ‖s‖) : ℝ)‖ₑ := by
    apply Eventually.of_forall
    intro q
    obtain ⟨x, rfl⟩ := Fiber.cellProjection_surjective (T := 1) one_ne_zero q
    rw [Pi.sub_apply, enorm_le_iff_norm_le,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (‖b‖ + ‖s‖)),
      show u n (Fiber.cellProjection 1 x) = smoothComposite w b s n x from torusMaterial_projection _ _ _,
      show r (Fiber.cellProjection 1 x) = piecewiseComposite w b s x from
        piecewiseCompositeOnTorus_projection hw hw' b s hb hs x]
    have hb' : ‖piecewiseComposite w b s x‖ ≤ ‖b‖ + ‖s‖ := by
      by_cases hxw : x ∈ stripe w
      · simpa [piecewiseComposite, hxw] using
          (s.norm_coe_le_norm x).trans (le_add_of_nonneg_left (norm_nonneg b))
      · simpa [piecewiseComposite, hxw] using
          (b.norm_coe_le_norm x).trans (le_add_of_nonneg_right (norm_nonneg s))
    refine (norm_sub_le _ _).trans ?_
    have hu := (smoothComposite w b s n).norm_coe_le_norm x |>.trans (smoothComposite_norm_bound w b s n)
    linarith
  have hm (n : ℕ) : Measurable (fun q => ‖(u n - r) q‖ₑ) :=
    ((torusMaterial_measurable _ _).sub (piecewiseCompositeOnTorus_measurable w b s hb hs)).enorm
  have hfinite : (∫⁻ _ : Bloch.BrillouinTorus, ‖(2 * (‖b‖ + ‖s‖) : ℝ)‖ₑ) ≠ ⊤ := by
    rw [lintegral_const, measure_univ, mul_one]
    exact enorm_ne_top
  have h := tendsto_lintegral_of_dominated_convergence
    (fun _ => ‖(2 * (‖b‖ + ‖s‖) : ℝ)‖ₑ) hm hdom hfinite hlim
  simpa using h

/-- Specialization to the insertion material `s(Nx)` at a fixed integer scale. -/
theorem smoothComposite_integerRescale_collared {w δ : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space →ᵇ ℝ) (N n : ℕ) (hb : SmoothCollarDielectric b)
    (hs : InvariantUnder latticeTranslate s) (hss : ContDiff ℝ ∞ (s : Space → ℝ))
    (hsp : ∀ x, 0 < s x) (hflat : ∀ x ∈ stripe w, b x = 1)
    (hδ : 0 ≤ δ) (hcontrast : ∀ x, |s x - 1| ≤ δ) :
    SmoothCollarDielectric (smoothComposite w b (integerRescale N s) n) ∧
      dist (smoothComposite w b (integerRescale N s) n) b ≤ δ := by
  have hscale : ContDiff ℝ ∞ (fun x : Space => (N : ℝ) • x) := by fun_prop
  exact smoothComposite_collared hw hw' b (integerRescale N s) n hb (periodic_integerRescale N hs)
    (hss.comp hscale) (fun x => hsp ((N : ℝ) • x)) hflat hδ (fun x => hcontrast ((N : ℝ) • x))

end Maxwell.CollarSmoothing
