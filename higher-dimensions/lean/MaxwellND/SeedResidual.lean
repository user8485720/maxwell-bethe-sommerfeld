import MaxwellND.Collar
import MaxwellND.CellEstimate

/-! A positive cell gap yields a uniform first-order estimate on physical pairs. -/
noncomputable section
namespace MaxwellND.Cell

open Set
open scoped InnerProductSpace

variable {n : ℕ}

/-- A compact positive-energy cell gap gives a uniform residual estimate for
both fields in frequency normalization, on the full graphs of the physical
1- and 2-form spaces. -/
theorem exists_uniform_seedEstimate_of_no_pairs (A : Electric n →L[ℂ] Electric n)
    (hsa : IsSelfAdjoint A) {m : ℝ} (hm : 0 < m)
    (hco : ∀ v, m * ‖v‖ ^ 2 ≤ (inner ℂ (A v) v).re)
    {T : Set (Symbol.Wavevector n)} (hT : IsCompact T) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hex : ∀ k ∈ T, ∀ z ∈ Icc (a^2) (b^2), ∀ H E, Pair k A z H E → H = 0 ∧ E = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ k ∈ T, ∀ ω ∈ Icc a b, SeedEstimate k A ω K := by
  obtain ⟨J, hJ, hMag⟩ := exists_uniform_pair_estimate A hsa hm hco hT (sq_pos_of_pos ha) hex
  have hb : 0 < b := ha.trans_le hab
  let L := J * max 1 b
  have hL : 0 < L := mul_pos hJ (zero_lt_one.trans_le (le_max_left _ _))
  let Λ := (b * L ^ 2 + L) / 2
  have hΛ : 0 ≤ Λ := div_nonneg
    (add_nonneg (mul_nonneg hb.le (sq_nonneg _)) hL.le) (by norm_num)
  let K := L + max 1 ((Λ + 1) / (m*a))
  have hK : 0 < K := add_pos hL (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨K, hK, ?_⟩
  intro k hk ω hω B E C D hAlt he hd
  let X := C - (ω : ℂ) • B
  let Y := D - (ω : ℂ) • A E
  let R := ‖X‖ + ‖Y‖
  have hωp : 0 < ω := ha.trans_le hω.1
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hX : ‖X‖ ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hY : ‖Y‖ ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  have hz : ω^2 ∈ Icc (a^2) (b^2) :=
    ⟨pow_le_pow_left₀ ha.le hω.1 2, pow_le_pow_left₀ hωp.le hω.2 2⟩
  have he' : Exterior k ((ω : ℂ) • E) ((ω : ℂ) • C) := by
    intro q
    change exteriorMode (wave k q) ((ω : ℂ) • E q) = (ω : ℂ) • C q
    rw [map_smul, he q]
  have hb' := hMag k hk (ω^2) hz B ((ω : ℂ) • C) ((ω : ℂ) • E) D hAlt hd he'
  have hzscale : ((ω ^ 2 : ℝ) : ℂ) • B = (ω : ℂ) • ((ω : ℂ) • B) := by
    rw [smul_smul, Complex.ofReal_pow, pow_two]
  rw [map_smul, hzscale, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hωp] at hb'
  change ‖B‖ ≤ J * (‖Y‖ + ω * ‖X‖) at hb'
  have hbR : ‖B‖ ≤ L * R := by
    calc
      ‖B‖ ≤ J * (‖Y‖ + ω * ‖X‖) := hb'
      _ ≤ J * (max 1 b * ‖Y‖ + max 1 b * ‖X‖) := by
        apply mul_le_mul_of_nonneg_left _ hJ.le
        exact add_le_add (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) b) (norm_nonneg Y))
          (mul_le_mul_of_nonneg_right (hω.2.trans (le_max_right _ _)) (norm_nonneg X))
      _ = L * R := by dsimp only [L, R]; ring
  have hC : ‖C‖ ≤ ‖X‖ + ω * ‖B‖ := by
    have h := norm_add_le X ((ω : ℂ) • B)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hωp] at h
    simpa only [X, sub_add_cancel] using h
  have hCB : ‖C‖ ≤ (1 + b * L) * R := by
    calc
      ‖C‖ ≤ ‖X‖ + ω * ‖B‖ := hC
      _ ≤ R + b * (L * R) := add_le_add hX (mul_le_mul hω.2 hbR (norm_nonneg _) hb.le)
      _ = _ := by ring
  have hG : 2 * (inner ℂ D E).re ≤ ‖B‖ * ‖C‖ := by
    have heq : (inner ℂ B C).re = 2 * (inner ℂ D E).re := by
      simpa [Complex.mul_re] using congrArg Complex.re (green hAlt he hd)
    rw [← heq]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hG' : (inner ℂ D E).re ≤ Λ * R^2 := by
    have hbC := mul_le_mul hbR hCB (norm_nonneg C) (mul_nonneg hL.le hR)
    have hbC' : ‖B‖ * ‖C‖ ≤ 2 * (Λ * R^2) := by
      refine hbC.trans_eq ?_
      dsimp only [Λ]
      ring
    linarith only [hG, hbC']
  have hcY : (inner ℂ (-Y) E).re ≤ R * ‖E‖ := by
    have hc := (Complex.re_le_norm (inner ℂ (-Y) E)).trans (norm_inner_le_norm _ _)
    rw [norm_neg] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
  have hYeq : (ω : ℂ) • A E = D + (-Y) := by
    dsimp only [Y]
    abel
  have heq : ω * (inner ℂ (A E) E).re =
      (inner ℂ D E).re + (inner ℂ (-Y) E).re := by
    have h := congrArg (fun u : Electric n => (inner ℂ u E).re) hYeq
    simpa only [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, inner_add_left, Complex.add_re] using h
  have hco' : (m*a) * ‖E‖^2 ≤ Λ * R^2 + R * ‖E‖ := by
    have hp : (m*a) * ‖E‖^2 ≤ ω * (inner ℂ (A E) E).re := by
      calc
        _ = a * (m * ‖E‖^2) := by ring
        _ ≤ ω * (m * ‖E‖^2) := mul_le_mul_of_nonneg_right hω.1 (mul_nonneg hm.le (sq_nonneg _))
        _ ≤ _ := mul_le_mul_of_nonneg_left (hco E) hωp.le
    rw [heq] at hp
    exact hp.trans (add_le_add hG' hcY)
  have heR : ‖E‖ ≤ max 1 ((Λ + 1) / (m*a)) * R := by
    by_cases hsmall : ‖E‖ ≤ R
    · exact hsmall.trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) ((Λ+1)/(m*a))) hR)
    · have hbig : R < ‖E‖ := lt_of_not_ge hsmall
      have hEpos : 0 < ‖E‖ := hR.trans_lt hbig
      have hRR : R^2 ≤ R * ‖E‖ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hbig.le hR
      have hh : (m*a) * ‖E‖^2 ≤ (Λ+1)*R*‖E‖ := by
        have ht := mul_le_mul_of_nonneg_left hRR hΛ
        nlinarith only [hco', ht]
      have hf : ‖E‖ ≤ ((Λ + 1) / (m*a)) * R := by
        have hn : (m*a)*‖E‖ ≤ (Λ+1)*R := by
          apply le_of_mul_le_mul_right _ hEpos
          nlinarith only [hh]
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ (mul_pos hm ha)).mpr (by nlinarith only [hn])
      exact hf.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)
  change ‖B‖ + ‖E‖ ≤ K * R
  rw [show K * R = L * R + max 1 ((Λ+1)/(m*a)) * R by dsimp only [K]; ring]
  exact add_le_add hbR heR

end MaxwellND.Cell
