import Maxwell.HillBand
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Pointwise bounds for normalized Hill modes

Integration by parts with matching Bloch phases bounds the derivative's
(L^2) mass. The total variation of the squared Cauchy norm is then controlled
by the same cell mass, so the state is bounded independently of the cell length.
-/

noncomputable section

namespace Maxwell.Hill

open ComplexConjugate MeasureTheory Set
open scoped RealInnerProductSpace

/-- A unit Bloch multiplier cancels the boundary term in integration by parts. -/
theorem integral_sq_du_le {q : ℝ → ℝ} {P θ K : ℝ}
    (hq : Continuous q) (hP : 0 ≤ P) (hbound : ∀ x ∈ Icc 0 P, |q x| ≤ K)
    (y : Solution q) (hy : PhaseBoundary y P θ)
    (hmass : (∫ x in 0..P, ‖y.u x‖ ^ 2) = 1) :
    (∫ x in 0..P, ‖y.du x‖ ^ 2) ≤ K := by
  have huc : Continuous y.u := continuous_iff_continuousAt.mpr fun x => (y.hu x).continuousAt
  have hduc : Continuous y.du := continuous_iff_continuousAt.mpr fun x => (y.hdu x).continuousAt
  let b := fun x => ⟪y.u x, y.du x⟫
  have hbd (x : ℝ) : HasDerivAt b (‖y.du x‖ ^ 2 + q x * ‖y.u x‖ ^ 2) x := by
    have hd := HasDerivAt.inner ℝ (y.hu x) (y.hdu x)
    change HasDerivAt b (⟪y.u x, q x • y.u x⟫ + ⟪y.du x, y.du x⟫) x at hd
    rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
      real_inner_self_eq_norm_mul_norm, add_comm] at hd
    simpa only [pow_two] using hd
  have hbP : b P = b 0 := by
    change (y.du P * conj (y.u P)).re = (y.du 0 * conj (y.u 0)).re
    rw [hy.1, hy.2, map_mul]
    congr 1
    calc
      _ = (y.du 0 * conj (y.u 0)) * (conj (phaseMultiplier θ) * phaseMultiplier θ) := by ring
      _ = _ := by rw [phase_conj_mul_self, mul_one]
  have hduInt := (hduc.norm.pow 2).intervalIntegrable (μ := volume) 0 P
  have hqInt := (hq.mul (huc.norm.pow 2)).intervalIntegrable (μ := volume) 0 P
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hbd x)
    (hduInt.add hqInt)
  rw [hbP, sub_self, intervalIntegral.integral_add hduInt hqInt] at hI
  have hIne := intervalIntegral.integral_mono_on hP hqInt.neg
    ((continuous_const.mul (huc.norm.pow 2)).intervalIntegrable 0 P)
    (fun x hx => show -(q x * ‖y.u x‖ ^ 2) ≤ K * ‖y.u x‖ ^ 2 by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hbound x hx)) (sq_nonneg _))
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    hmass, mul_one] at hIne
  linarith

private theorem abs_sub_le_cellIntegral {f d G : ℝ → ℝ} {P x t : ℝ}
    (hd : ∀ s, HasDerivAt f (d s) s) (hdc : Continuous d)
    (hGc : Continuous G) (hG₀ : ∀ s, 0 ≤ G s)
    (hG : ∀ s ∈ Icc 0 P, |d s| ≤ G s) (hx : x ∈ Icc 0 P) (ht : t ∈ Icc 0 P) :
    |f x - f t| ≤ ∫ s in 0..P, G s := by
  have hordered {a b : ℝ} (ha : a ∈ Icc 0 P) (hb : b ∈ Icc 0 P) (hab : a ≤ b) :
      |f b - f a| ≤ ∫ s in 0..P, G s := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hdc.intervalIntegrable a b)]
    calc
      _ ≤ ∫ s in a..b, |d s| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ s in a..b, G s := intervalIntegral.integral_mono_on hab
        (hdc.abs.intervalIntegrable a b) (hGc.intervalIntegrable a b)
        (fun s hs => hG s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)
      _ ≤ _ := intervalIntegral.integral_mono_interval ha.1 hab hb.2
        (Filter.Eventually.of_forall hG₀) (hGc.intervalIntegrable 0 P)
  rcases le_total t x with htx | hxt
  · exact hordered ht hx htx
  · rw [abs_sub_comm]
    exact hordered hx ht hxt

/-- The normalized Cauchy state is bounded throughout a cell of length at least
one by a constant depending only on the coefficient bound. -/
theorem normalized_state_bound {q : ℝ → ℝ} {P θ K : ℝ}
    (hq : Continuous q) (hP : 1 ≤ P) (hbound : ∀ x ∈ Icc 0 P, |q x| ≤ K)
    (y : Solution q) (hy : PhaseBoundary y P θ)
    (hmass : (∫ x in 0..P, ‖y.u x‖ ^ 2) = 1)
    {x : ℝ} (hx : x ∈ Icc 0 P) :
    ‖y.u x‖ ≤ K + 2 ∧ ‖y.du x‖ ≤ K + 2 := by
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hK : 0 ≤ K := (abs_nonneg (q 0)).trans (hbound 0 ⟨le_rfl, hP₀.le⟩)
  have huc : Continuous y.u := continuous_iff_continuousAt.mpr fun s => (y.hu s).continuousAt
  have hduc : Continuous y.du := continuous_iff_continuousAt.mpr fun s => (y.hdu s).continuousAt
  let g := fun s => ‖y.u s‖ ^ 2 + ‖y.du s‖ ^ 2
  have hg₀ (s : ℝ) : 0 ≤ g s := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgc : Continuous g := (huc.norm.pow 2).add (hduc.norm.pow 2)
  have hgint : (∫ s in 0..P, g s) ≤ 1 + K := by
    dsimp [g]
    rw [intervalIntegral.integral_add ((huc.norm.pow 2).intervalIntegrable 0 P)
      ((hduc.norm.pow 2).intervalIntegrable 0 P), hmass]
    exact add_le_add_right (integral_sq_du_le hq hP₀.le hbound y hy hmass) 1
  obtain ⟨t, ht, htg⟩ : ∃ t ∈ Icc 0 P, g t ≤ 1 + K := by
    by_contra! h
    have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun _ => 1 + K) (g := g) hP₀ continuousOn_const hgc.continuousOn
      (fun s hs => (h s (Ioc_subset_Icc_self hs)).le) ⟨0, ⟨le_rfl, hP₀.le⟩,
        h 0 ⟨le_rfl, hP₀.le⟩⟩
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    have hLower := le_mul_of_one_le_left (show 0 ≤ 1 + K by positivity) hP
    exact (not_lt_of_ge (hgint.trans hLower)) hi
  let d := fun s => 2 * (1 + q s) * ⟪y.u s, y.du s⟫
  have hd (s : ℝ) : HasDerivAt g (d s) s := by
    have h := (y.hu s).norm_sq.add (y.hdu s).norm_sq
    change HasDerivAt g (2 * ⟪y.u s, y.du s⟫ + 2 * ⟪y.du s, q s • y.u s⟫) s at h
    rw [real_inner_smul_right, real_inner_comm (y.du s) (y.u s)] at h
    convert h using 1
    dsimp [d]
    ring
  have hdc : Continuous d :=
    (continuous_const.mul (continuous_const.add hq)).mul (huc.inner hduc)
  have hG (s : ℝ) (hs : s ∈ Icc 0 P) : |d s| ≤ (1 + K) * g s := by
    have hq' : |1 + q s| ≤ 1 + K :=
      (abs_add_le _ _).trans (by simpa only [abs_one] using add_le_add_right (hbound s hs) 1)
    let B : ℝ := ⟪y.u s, y.du s⟫
    have hB : |B| ≤ ‖y.u s‖ * ‖y.du s‖ := abs_real_inner_le_norm _ _
    have hinner : 2 * |B| ≤ g s := by
      change 2 * |B| ≤ ‖y.u s‖ ^ 2 + ‖y.du s‖ ^ 2
      nlinarith only [sq_nonneg (‖y.u s‖ - ‖y.du s‖), hB]
    change |2 * (1 + q s) * B| ≤ (1 + K) * g s
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = |1 + q s| * (2 * |B|) := by ac_rfl
      _ ≤ (1 + K) * g s := mul_le_mul hq' hinner (by positivity) (by positivity)
  have hdif := abs_sub_le_cellIntegral hd hdc (continuous_const.mul hgc)
    (fun s => mul_nonneg (by positivity) (hg₀ s)) hG hx ht
  rw [intervalIntegral.integral_const_mul] at hdif
  have hz : g x ≤ (1 + K) + (1 + K) * (1 + K) := by
    have hDiff := (le_abs_self (g x - g t)).trans hdif
    linarith [mul_le_mul_of_nonneg_left hgint (show 0 ≤ 1 + K by positivity)]
  have hpart {a : ℝ} (ha : 0 ≤ a) (ha' : a ^ 2 ≤ g x) : a ≤ K + 2 := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0 < a + (K + 2) by linarith)
    nlinarith
  exact ⟨hpart (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)),
    hpart (norm_nonneg _) (le_add_of_nonneg_left (sq_nonneg _))⟩

end Maxwell.Hill
