import MaxwellND.CellProfiles
import MaxwellND.Statement
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth collared approximants to a sharp strip insertion in any dimension. -/

noncomputable section
namespace MaxwellND.SmoothComposite

open Filter MeasureTheory Set
open Maxwell (InvariantUnder)
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

/-- Open strips of width `w` around all integer coordinate planes. -/
def stripe (w : ℝ) : Set (Space d) :=
  {x | ∃ i : Fin d, ∃ n : ℤ, |x i - (n : ℝ)| < w}

/-- The coordinate planes themselves, across all cells. -/
def integerFaces : Set (Space d) := {x | ∃ i : Fin d, ∃ n : ℤ, x i = (n : ℝ)}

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
def stripeMask (w : ℝ) (n : ℕ) (x : (Space d)) : ℝ :=
  (∏ i : Fin d, innerGate n (x i)) * (1 - ∏ i : Fin d, (1 - outerGate w n (x i)))

theorem stripeMask_smooth (w : ℝ) (n : ℕ) : ContDiff ℝ ∞ (stripeMask (d := d) w n) := by
  have houter (i : Fin d) : ContDiff ℝ ∞ (fun x : (Space d) => outerGate w n (x i)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul
      (contDiff_const.sub (score_smooth.comp (contDiff_apply ℝ ℝ i))))
  have hinner (i : Fin d) : ContDiff ℝ ∞ (fun x : (Space d) => innerGate n (x i)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul
      (score_smooth.comp (contDiff_apply ℝ ℝ i))).sub contDiff_const)
  exact (contDiff_prod fun i _ => hinner i).mul
    (contDiff_const.sub (contDiff_prod fun i _ => contDiff_const.sub (houter i)))

theorem stripeMask_periodic (w : ℝ) (n : ℕ) :
    InvariantUnder latticeTranslate (stripeMask (d := d) w n) := by
  intro m x
  simp only [stripeMask, innerGate, outerGate, latticeTranslate, score_add_int]

theorem stripeMask_bounds (w : ℝ) (n : ℕ) (x : (Space d)) :
    stripeMask w n x ∈ Icc (0 : ℝ) 1 := by
  have hA₀ : 0 ≤ ∏ i : Fin d, innerGate n (x i) :=
    Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _
  have hA₁ : (∏ i : Fin d, innerGate n (x i)) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => Real.smoothTransition.nonneg _)
      (fun _ _ => Real.smoothTransition.le_one _)
  have hB₀ : 0 ≤ ∏ i : Fin d, (1 - outerGate w n (x i)) :=
    Finset.prod_nonneg fun _ _ => sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hB₁ : (∏ i : Fin d, (1 - outerGate w n (x i))) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => sub_nonneg.mpr (Real.smoothTransition.le_one _))
      (fun _ _ => sub_le_self _ (Real.smoothTransition.nonneg _))
  exact ⟨mul_nonneg hA₀ (sub_nonneg.mpr hB₁),
    mul_le_one₀ hA₁ (sub_nonneg.mpr hB₁) (sub_le_self _ hB₀)⟩

theorem stripeMask_zero_off_stripe {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2) (n : ℕ)
    {x : (Space d)} (hx : x ∉ stripe w) : stripeMask w n x = 0 := by
  have hzero (i : Fin d) : outerGate w n (x i) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply sub_nonpos.mpr
    exact le_of_not_gt fun h => hx ⟨i, (score_lt_iff hw hw' (x i)).mp h⟩
  simp [stripeMask, hzero]

/-- Each approximating mask vanishes on an open collar of the integer faces. -/
theorem stripeMask_zero_on_collar (w : ℝ) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : (Space d)) (i : Fin d) (m : ℤ),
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
theorem stripeMask_eventually_eq_indicator {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2) (x : (Space d))
    (hx : x ∉ integerFaces) :
    ∀ᶠ n : ℕ in atTop, stripeMask w n x = (stripe w).indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x ∈ stripe w
  · have hs : ∃ i : Fin d, ∃ k : ℤ, |x i - (k : ℝ)| < w := h
    obtain ⟨i, hix⟩ := hs
    have ho : ∀ᶠ n : ℕ in atTop, outerGate w n (x i) = 1 :=
      (eventually_scaled_ge (sub_pos.mpr ((score_lt_iff hw hw' (x i)).mpr hix)) 1).mono
        fun _ hn => Real.smoothTransition.one_of_one_le hn
    have ha : ∀ᶠ n : ℕ in atTop, ∀ j : Fin d, innerGate n (x j) = 1 := by
      apply eventually_all.mpr
      intro j
      have hpos : 0 < faceScore (x j) := (score_nonneg _).lt_of_ne fun hz =>
        hx ⟨j, (score_zero_iff _).mp hz.symm⟩
      exact (eventually_scaled_ge hpos 2).mono fun _ hn =>
        Real.smoothTransition.one_of_one_le (by linarith)
    filter_upwards [ha, ho] with n hn hi
    have hprod : (∏ j : Fin d, (1 - outerGate w n (x j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, sub_self])
    simp [stripeMask, hn, hprod, Set.indicator_of_mem h]
  · exact Eventually.of_forall fun n => by
      rw [stripeMask_zero_off_stripe hw hw' n h, Set.indicator_of_notMem h]

theorem volume_integerFaces : volume (integerFaces (d := d)) = 0 := by
  classical
  have he : integerFaces = ⋃ i : Fin d, ⋃ m : ℤ, {x : (Space d) | x i = (m : ℝ)} := by
    ext x
    simp [integerFaces]
  rw [he, measure_iUnion_null_iff]
  intro i
  rw [measure_iUnion_null_iff]
  intro m
  let S (j : Fin d) : Set ℝ := if j = i then {(m : ℝ)} else univ
  have hS : {x : (Space d) | x i = (m : ℝ)} = univ.pi S := by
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
def piecewiseComposite (w : ℝ) (b s : (Space d) → ℝ) : (Space d) → ℝ := by
  classical
  exact (stripe w).piecewise s b

/-- A smooth blend with the explicit masks. -/
def smoothComposite (w : ℝ) (b s : (Space d) →ᵇ ℝ) (n : ℕ) : (Space d) →ᵇ ℝ :=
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

@[simp] theorem smoothComposite_apply (w : ℝ) (b s : (Space d) →ᵇ ℝ) (n : ℕ) (x : (Space d)) :
    smoothComposite w b s n x = (1 - stripeMask w n x) * b x + stripeMask w n x * s x := rfl

theorem smoothComposite_periodic (w : ℝ) (b s : (Space d) →ᵇ ℝ) (n : ℕ)
    (hb : InvariantUnder latticeTranslate b) (hs : InvariantUnder latticeTranslate s) :
    InvariantUnder latticeTranslate (smoothComposite w b s n) := by
  intro m x
  simp only [smoothComposite_apply, stripeMask_periodic w n m x, hb m x, hs m x]

theorem smoothComposite_smooth (w : ℝ) (b s : (Space d) →ᵇ ℝ) (n : ℕ)
    (hb : ContDiff ℝ ∞ (b : (Space d) → ℝ)) (hs : ContDiff ℝ ∞ (s : (Space d) → ℝ)) :
    ContDiff ℝ ∞ (smoothComposite w b s n : (Space d) → ℝ) :=
  ((contDiff_const.sub (stripeMask_smooth w n)).mul hb).add ((stripeMask_smooth w n).mul hs)

theorem smoothComposite_mem_Icc (w : ℝ) (b s : (Space d) →ᵇ ℝ) (n : ℕ) {m M : ℝ}
    (hb : ∀ x, b x ∈ Icc m M) (hs : ∀ x, s x ∈ Icc m M) (x : (Space d)) :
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
    (b s : (Space d) →ᵇ ℝ) (n : ℕ) (hb : SmoothCollar b)
    (hs : InvariantUnder latticeTranslate s) (hss : ContDiff ℝ ∞ (s : (Space d) → ℝ))
    (hsp : ∀ x, 0 < s x) (hflat : ∀ x ∈ stripe w, b x = 1)
    (hδ : 0 ≤ δ) (hcontrast : ∀ x, |s x - 1| ≤ δ) :
    SmoothCollar (smoothComposite w b s n) ∧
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

theorem measurableSet_stripe (w : ℝ) : MeasurableSet (stripe (d := d) w) := by
  have he : (stripe (d := d) w) =
      ⋃ i : Fin d, ⋃ m : ℤ, {x : Space d | |x i - (m : ℝ)| < w} := by
    ext x
    simp [stripe]
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun m =>
    measurableSet_lt (((continuous_apply i).sub continuous_const).abs.measurable) measurable_const

theorem piecewiseComposite_measurable (w : ℝ) (b s : Space d →ᵇ ℝ) :
    Measurable (piecewiseComposite w b s) := by
  exact s.continuous.measurable.piecewise (measurableSet_stripe w) b.continuous.measurable

theorem piecewiseComposite_periodic {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space d → ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) : InvariantUnder latticeTranslate (piecewiseComposite w b s) := by
  intro j x
  have he : latticeTranslate j x ∈ stripe w ↔ x ∈ stripe w := by
    change (∃ i : Fin d, ∃ m : ℤ, |(latticeTranslate j x) i - (m : ℝ)| < w) ↔
      (∃ i : Fin d, ∃ m : ℤ, |x i - (m : ℝ)| < w)
    simp_rw [← score_lt_iff hw hw', latticeTranslate, score_add_int]
  by_cases hx : x ∈ stripe w
  · simp [piecewiseComposite, hx, he.mpr hx, hs j x]
  · have hq : latticeTranslate j x ∉ stripe w := hx ∘ he.mp
    simp [piecewiseComposite, hx, hq, hb j x]

theorem piecewiseComposite_mem_Icc (w : ℝ) (b s : Space d → ℝ) {m M : ℝ}
    (hb : ∀ x, b x ∈ Icc m M) (hs : ∀ x, s x ∈ Icc m M) (x : Space d) :
    piecewiseComposite w b s x ∈ Icc m M := by
  by_cases hx : x ∈ stripe w
  · simpa [piecewiseComposite, hx] using hs x
  · simpa [piecewiseComposite, hx] using hb x

theorem smoothComposite_eventually_eq_piecewise {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space d →ᵇ ℝ) {x : Space d} (hx : x ∉ integerFaces) :
    ∀ᶠ j : ℕ in atTop, smoothComposite w b s j x = piecewiseComposite w b s x := by
  filter_upwards [stripeMask_eventually_eq_indicator hw hw' x hx] with j hj
  by_cases h : x ∈ stripe w <;> simp [smoothComposite_apply, hj, piecewiseComposite, h]

theorem smoothComposite_tendsto_ae {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space d →ᵇ ℝ) :
    ∀ᵐ x ∂volume, Tendsto (fun j => smoothComposite w b s j x) atTop
      (𝓝 (piecewiseComposite w b s x)) := by
  have hAE : ∀ᵐ x ∂volume, x ∉ integerFaces (d := d) :=
    ae_iff.mpr (by simpa using (volume_integerFaces (d := d)))
  filter_upwards [hAE] with x hx
  exact tendsto_const_nhds.congr' ((smoothComposite_eventually_eq_piecewise hw hw' b s hx).mono
    (fun _ h => h.symm))

/-- Unit-lattice periodicity in the normalization used by torus descent. -/
theorem physicalPeriodic_of_invariant {f : Space d → ℝ}
    (hf : InvariantUnder latticeTranslate f) : Physical.LatticePeriodic 1 f := by
  intro j x
  have he : x + Floquet.latticeVector 1 j = latticeTranslate j x := by
    funext i
    simp [Floquet.latticeVector, latticeTranslate]
  exact he ▸ hf j x

private def torusScore (i : Fin d) : C(Cell.Torus d,ℝ) :=
  Cell.realOnCell
    (physicalPeriodic_of_invariant (f := fun x => faceScore (x i))
      (fun m x => score_add_int (x i) (m i)))
    (score_smooth.continuous.comp (continuous_apply i))

@[simp] private theorem torusScore_projection (i : Fin d) (x : Space d) :
    torusScore i (Smooth.cellProjection 1 x) = faceScore (x i) := by
  unfold torusScore
  rw [Cell.realOnCell_projection]

private def torusStripe (w : ℝ) : Set (Cell.Torus d) :=
  ⋃ i : Fin d, {q | torusScore i q < faceScore w}

private def torusFaces : Set (Cell.Torus d) :=
  ⋃ i : Fin d, {q | torusScore i q = 0}

private theorem not_torusFaces_projection {x : Space d}
    (h : Smooth.cellProjection 1 x ∉ torusFaces) : x ∉ integerFaces := by
  simpa [torusFaces, integerFaces, score_zero_iff] using h

private theorem torusFace_eq (i : Fin d) :
    {q : Cell.Torus d | torusScore i q = 0} = {q | q i = 0} := by
  ext q
  obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := d) one_ne_zero q
  simp only [mem_setOf_eq, torusScore_projection, score_zero_iff]
  change (∃ m : ℤ, x i = (m : ℝ)) ↔ ((x i / 1 : ℝ) : UnitAddCircle) = 0
  rw [div_one, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

private theorem volume_circle_zero : volume ({0} : Set UnitAddCircle) = 0 := by
  have hc : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      ((volume : Measure ℝ).restrict (Set.Ico 0 1)) volume := by
    have h := @AddCircle.measurePreserving_mk 1 (by infer_instance) 0
    simpa only [zero_add, restrict_Ico_eq_restrict_Ioc, AddCircle.volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one, one_smul] using h
  rw [← hc.map_eq, Measure.map_apply hc.measurable (measurableSet_singleton 0),
    Measure.restrict_apply (hc.measurable (measurableSet_singleton 0))]
  apply measure_mono_null _ (measure_singleton (0 : ℝ))
  rintro x ⟨hx, hI⟩
  have hz : (x : UnitAddCircle) = 0 := hx
  exact (AddCircle.coe_eq_zero_iff_of_mem_Ico hI).mp hz

private theorem volume_torusFaces : volume (torusFaces (d := d)) = 0 := by
  classical
  unfold torusFaces
  rw [measure_iUnion_null_iff]
  intro i
  rw [torusFace_eq]
  let S (j : Fin d) : Set UnitAddCircle := if j = i then {(0 : UnitAddCircle)} else univ
  have hS : {q : Cell.Torus d | q i = 0} = univ.pi S := by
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
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [S] using volume_circle_zero)

/-- The sharp strip coefficient descended as a piecewise measurable torus function. -/
def piecewiseCompositeOnTorus (w : ℝ) (b s : Space d →ᵇ ℝ)
    (hb : InvariantUnder latticeTranslate b) (hs : InvariantUnder latticeTranslate s) :
    Cell.Torus d → ℝ := by
  classical
  exact (torusStripe w).piecewise
    (Cell.realOnCell (physicalPeriodic_of_invariant hs) s.continuous)
    (Cell.realOnCell (physicalPeriodic_of_invariant hb) b.continuous)

theorem piecewiseCompositeOnTorus_measurable (w : ℝ) (b s : Space d →ᵇ ℝ)
    (hb : InvariantUnder latticeTranslate b) (hs : InvariantUnder latticeTranslate s) :
    Measurable (piecewiseCompositeOnTorus w b s hb hs) := by
  classical
  apply (Cell.realOnCell (physicalPeriodic_of_invariant hs) s.continuous).continuous.measurable.piecewise
  · exact MeasurableSet.iUnion fun i =>
      measurableSet_lt (torusScore i).continuous.measurable measurable_const
  · exact (Cell.realOnCell (physicalPeriodic_of_invariant hb) b.continuous).continuous.measurable

theorem piecewiseCompositeOnTorus_projection {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space d →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) (x : Space d) :
    piecewiseCompositeOnTorus w b s hb hs (Smooth.cellProjection 1 x) =
      piecewiseComposite w b s x := by
  have hmem : Smooth.cellProjection 1 x ∈ torusStripe w ↔ x ∈ stripe w := by
    simp [torusStripe, stripe, score_lt_iff hw hw']
  by_cases hx : x ∈ stripe w
  · have hq := hmem.mpr hx
    simp [piecewiseCompositeOnTorus, piecewiseComposite, hx, hq, Cell.realOnCell_projection]
  · have hq : Smooth.cellProjection 1 x ∉ torusStripe w := fun h => hx (hmem.mp h)
    simp [piecewiseCompositeOnTorus, piecewiseComposite, hx, hq, Cell.realOnCell_projection]

theorem piecewiseCompositeOnTorus_mem_Icc {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space d →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) {m M : ℝ}
    (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M) (q : Cell.Torus d) :
    piecewiseCompositeOnTorus w b s hb hs q ∈ Icc m M := by
  obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := d) one_ne_zero q
  rw [piecewiseCompositeOnTorus_projection hw hw']
  exact piecewiseComposite_mem_Icc w b s hbl hsl x

/-- Continuous torus representatives of the smooth approximating materials. -/
def smoothCompositeOnTorus (w : ℝ) (b s : Space d →ᵇ ℝ)
    (hb : InvariantUnder latticeTranslate b) (hs : InvariantUnder latticeTranslate s)
    (j : ℕ) : C(Cell.Torus d,ℝ) :=
  Cell.realOnCell
    (physicalPeriodic_of_invariant (smoothComposite_periodic w b s j hb hs))
    (smoothComposite w b s j).continuous

@[simp] theorem smoothCompositeOnTorus_projection (w : ℝ) (b s : Space d →ᵇ ℝ)
    (hb : InvariantUnder latticeTranslate b) (hs : InvariantUnder latticeTranslate s)
    (j : ℕ) (x : Space d) :
    smoothCompositeOnTorus w b s hb hs j (Smooth.cellProjection 1 x) =
      smoothComposite w b s j x := by
  unfold smoothCompositeOnTorus
  rw [Cell.realOnCell_projection]

theorem smoothCompositeOnTorus_mem_Icc (w : ℝ) (b s : Space d →ᵇ ℝ)
    (hb : InvariantUnder latticeTranslate b) (hs : InvariantUnder latticeTranslate s)
    (j : ℕ) {m M : ℝ} (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M)
    (q : Cell.Torus d) : smoothCompositeOnTorus w b s hb hs j q ∈ Icc m M := by
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := d) one_ne_zero q
  rw [smoothCompositeOnTorus_projection]
  exact smoothComposite_mem_Icc w b s j hbl hsl x

theorem smoothCompositeOnTorus_tendsto_ae {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space d →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) :
    ∀ᵐ q ∂volume, Tendsto (fun j => smoothCompositeOnTorus w b s hb hs j q) atTop
      (𝓝 (piecewiseCompositeOnTorus w b s hb hs q)) := by
  have hAE : ∀ᵐ q ∂volume, q ∉ torusFaces (d := d) :=
    ae_iff.mpr (by simpa using (volume_torusFaces (d := d)))
  filter_upwards [hAE] with q hq
  obtain ⟨x,rfl⟩ := Smooth.cellProjection_surjective (d := d) one_ne_zero q
  apply tendsto_const_nhds.congr'
  filter_upwards [smoothComposite_eventually_eq_piecewise hw hw' b s
    (not_torusFaces_projection hq)] with j hj
  rw [smoothCompositeOnTorus_projection, piecewiseCompositeOnTorus_projection hw hw']
  exact hj.symm

/-- The seed compressed by a fixed integer. -/
def integerRescale (N : ℕ) (s : Space d →ᵇ ℝ) : Space d →ᵇ ℝ :=
  s.compContinuous ⟨fun x => (N : ℝ) • x, continuous_const.smul continuous_id⟩

theorem integerRescale_periodic (N : ℕ) {s : Space d →ᵇ ℝ}
    (hs : InvariantUnder latticeTranslate s) :
    InvariantUnder latticeTranslate (integerRescale N s) := by
  intro m x
  change s ((N : ℝ) • latticeTranslate m x) = s ((N : ℝ) • x)
  have he : (N : ℝ) • latticeTranslate m x =
      latticeTranslate (fun i => (N : ℤ) * m i) ((N : ℝ) • x) := by
    funext i
    simp [latticeTranslate, smul_eq_mul, mul_add]
  rw [he, hs]

/-- At any fixed integer compression, the approximants retain the vacuum
collar and are no farther from the background than the original seed contrast. -/
theorem smoothComposite_integerRescale_collared {w t : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space d →ᵇ ℝ) (N j : ℕ) (hb : SmoothCollar b)
    (hs : InvariantUnder latticeTranslate s) (hss : ContDiff ℝ ∞ (s : Space d → ℝ))
    (hsp : ∀ x, 0 < s x) (hflat : ∀ x ∈ stripe w, b x = 1)
    (ht : 0 ≤ t) (hcontrast : ∀ x, |s x - 1| ≤ t) :
    SmoothCollar (smoothComposite w b (integerRescale N s) j) ∧
      dist (smoothComposite w b (integerRescale N s) j) b ≤ t := by
  have hscale : ContDiff ℝ ∞ (fun x : Space d => (N : ℝ) • x) := by fun_prop
  exact smoothComposite_collared hw hw' b (integerRescale N s) j hb
    (integerRescale_periodic N hs) (hss.comp hscale)
    (fun x => hsp ((N : ℝ) • x)) hflat ht (fun x => hcontrast ((N : ℝ) • x))

end MaxwellND.SmoothComposite
