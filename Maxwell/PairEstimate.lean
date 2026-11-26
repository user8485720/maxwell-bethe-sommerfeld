import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic

/-! # A paired curl estimate from compactness of the magnetic field -/

namespace Maxwell

open Filter Topology
open scoped InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

private theorem pair_coercivity (G : X → X → Prop) (T : X →L[ℂ] X) {b : ℝ}
    (hT : ∀ E, b * ‖E‖ ^ 2 ≤ (inner ℂ E (T E)).re)
    (hgreen : ∀ {H c E d}, G H c → G E d → inner ℂ E c = inner ℂ d H)
    {H c E d : X} (hH : G H c) (hE : G E d) :
    b * ‖E‖ ^ 2 ≤ ‖d‖ * ‖H‖ + ‖E‖ * ‖c - T E‖ := by
  have hh : (inner ℂ E (T E)).re =
      (inner ℂ d H).re + (inner ℂ E (T E - c)).re := by
    rw [inner_sub_right, Complex.sub_re, hgreen hH hE]
    ring
  have hd := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) d H)
  have hr := (Complex.re_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) E (T E - c))
  rw [norm_sub_rev (T E) c] at hr
  exact (hT E).trans (hh ▸ add_le_add hd hr)

private theorem electric_cauchy_of_magnetic_tendsto
    (G : X → X → Prop) (T : X →L[ℂ] X) (z : ℂ) {b : ℝ}
    (hb : 0 < b) (hT : ∀ E, b * ‖E‖ ^ 2 ≤ (inner ℂ E (T E)).re)
    (hsub : ∀ {H c E d}, G H c → G E d → G (H - E) (c - d))
    (hgreen : ∀ {H c E d}, G H c → G E d → inner ℂ E c = inner ℂ d H)
    {H c E d : ℕ → X} (hH : ∀ n, G (H n) (c n)) (hE : ∀ n, G (E n) (d n))
    (hEn : ∀ n, ‖E n‖ ≤ 1)
    (hc : Tendsto (fun n => c n - T (E n)) atTop (𝓝 0))
    (hd : Tendsto (fun n => d n - z • H n) atTop (𝓝 0))
    {u : X} (hHu : Tendsto H atTop (𝓝 u)) : CauchySeq E := by
  have hdu : Tendsto d atTop (𝓝 (z • u)) := by
    simpa only [sub_add_cancel, zero_add] using hd.add (hHu.const_smul z)
  let pairs : Filter (ℕ × ℕ) := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)
  have difference {f : ℕ → X} {a : X} (hf : Tendsto f atTop (𝓝 a)) :
      Tendsto (fun p : ℕ × ℕ => ‖f p.1 - f p.2‖) pairs (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((hf.comp Filter.tendsto_fst).sub (hf.comp Filter.tendsto_snd)).norm
  let bound (p : ℕ × ℕ) :=
    ‖d p.1 - d p.2‖ * ‖H p.1 - H p.2‖ +
      2 * ‖(c p.1 - T (E p.1)) - (c p.2 - T (E p.2))‖
  have hbound : Tendsto bound pairs (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((difference hdu).mul (difference hHu)).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (difference hc))
  have hcoer (m n : ℕ) : b * ‖E m - E n‖ ^ 2 ≤ bound (m, n) := by
    have h := pair_coercivity G T hT hgreen (hsub (hH m) (hH n)) (hsub (hE m) (hE n))
    rw [T.map_sub, sub_sub_sub_comm] at h
    have hn : ‖E m - E n‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hEn m, hEn n])
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) _)
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hεb : 0 < b * ε ^ 2 := mul_pos hb (sq_pos_of_pos hε)
  have hsmall := (tendsto_order.mp hbound).2 _ hεb
  change ∀ᶠ p in (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ), bound p < b * ε ^ 2 at hsmall
  rw [prod_atTop_atTop_eq, eventually_atTop] at hsmall
  obtain ⟨⟨m, n⟩, hmn⟩ := hsmall
  refine ⟨max m n, fun j hj k hk => ?_⟩
  rw [dist_eq_norm]
  have hstrict := (hcoer j k).trans_lt
    (hmn (j, k) ⟨(le_max_left _ _).trans hj, (le_max_right _ _).trans hk⟩)
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((mul_lt_mul_iff_right₀ hb).mp hstrict)

/-- Compactness of the magnetic component, Green's identity and electric coercivity
give a uniform fixed-parameter estimate when the exact pair has trivial kernel. -/
theorem pair_estimate_of_magnetic_compactness [CompleteSpace X]
    (G : X → X → Prop) (T : X →L[ℂ] X) (z : ℂ) {b : ℝ}
    (hb : 0 < b) (hT : ∀ E, b * ‖E‖ ^ 2 ≤ (inner ℂ E (T E)).re)
    (hsub : ∀ {H c E d}, G H c → G E d → G (H - E) (c - d))
    (hsmul : ∀ (a : ℂ) {H c}, G H c → G (a • H) (a • c))
    (hgreen : ∀ {H c E d}, G H c → G E d → inner ℂ E c = inner ℂ d H)
    (hclosed : IsClosed {p : X × X | G p.1 p.2})
    (hcompact : ∀ (H c E d : ℕ → X), (∀ n, G (H n) (c n)) → (∀ n, G (E n) (d n)) →
      (∀ n, ‖H n‖ + ‖E n‖ = 1) →
      Tendsto (fun n => c n - T (E n)) atTop (𝓝 0) →
      Tendsto (fun n => d n - z • H n) atTop (𝓝 0) →
      ∃ (u : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (H ∘ φ) atTop (𝓝 u))
    (hzero : ∀ H E, G H (T E) → G E (z • H) → H = 0 ∧ E = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ H c E d, G H c → G E d →
      ‖H‖ + ‖E‖ ≤ C * (‖c - T E‖ + ‖d - z • H‖) := by
  classical
  by_contra! h
  have bad (n : ℕ) : ∃ H c E d, G H c ∧ G E d ∧
      ((n : ℝ) + 1) * (‖c - T E‖ + ‖d - z • H‖) < ‖H‖ + ‖E‖ :=
    h ((n : ℝ) + 1) (by positivity)
  have normalized (n : ℕ) : ∃ H c E d, G H c ∧ G E d ∧
      ‖H‖ + ‖E‖ = 1 ∧ ‖c - T E‖ + ‖d - z • H‖ ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨H, c, E, d, hH, hE, hbad⟩ := bad n
    let s := ‖H‖ + ‖E‖
    have hs : 0 < s := lt_of_le_of_lt (by positivity) hbad
    let a : ℂ := (s⁻¹ : ℝ)
    have ha : ‖a‖ = s⁻¹ := by
      simp [a, hs.le]
    refine ⟨a • H, a • c, a • E, a • d, hsmul a hH, hsmul a hE, ?_, ?_⟩
    · simp only [norm_smul, ha, ← mul_add]
      exact inv_mul_cancel₀ hs.ne'
    · rw [T.map_smul, smul_comm z a H, ← smul_sub, ← smul_sub]
      simp only [norm_smul, ha, ← mul_add]
      have hn : 0 < (n : ℝ) + 1 := by positivity
      apply le_of_lt
      rw [inv_mul_eq_div, div_lt_div_iff₀ hs hn, one_mul, mul_comm]
      exact hbad
  choose H c E d hH hE hnorm hbound using normalized
  have tendsto_norm (F : ℕ → X) (hF : ∀ n, ‖F n‖ ≤ 1 / ((n : ℝ) + 1)) :
      Tendsto F atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hF tendsto_one_div_add_atTop_nhds_zero_nat)
  have hc := tendsto_norm (fun n => c n - T (E n))
    (fun n => (le_add_of_nonneg_right (norm_nonneg _)).trans (hbound n))
  have hd := tendsto_norm (fun n => d n - z • H n)
    (fun n => (le_add_of_nonneg_left (norm_nonneg _)).trans (hbound n))
  obtain ⟨u, φ, hφ, hu⟩ := hcompact H c E d hH hE hnorm hc hd
  have hφ' := hφ.tendsto_atTop
  have hEn (n : ℕ) : ‖E (φ n)‖ ≤ 1 := by
    linarith [hnorm (φ n), norm_nonneg (H (φ n))]
  have hEc : CauchySeq (E ∘ φ) :=
    electric_cauchy_of_magnetic_tendsto G T z hb hT hsub hgreen
      (fun n => hH (φ n)) (fun n => hE (φ n)) hEn (hc.comp hφ') (hd.comp hφ') hu
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hEc
  have hcv : Tendsto (c ∘ φ) atTop (𝓝 (T v)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      (hc.comp hφ').add (T.continuous.tendsto v |>.comp hv)
  have hdu : Tendsto (d ∘ φ) atTop (𝓝 (z • u)) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      (hd.comp hφ').add (hu.const_smul z)
  obtain ⟨rfl, rfl⟩ := hzero u v
    (hclosed.mem_of_tendsto (hu.prodMk_nhds hcv) (Eventually.of_forall fun n => hH (φ n)))
    (hclosed.mem_of_tendsto (hv.prodMk_nhds hdu) (Eventually.of_forall fun n => hE (φ n)))
  have hlim := hu.norm.add hv.norm
  have hone : Tendsto (fun n => ‖(H ∘ φ) n‖ + ‖(E ∘ φ) n‖) atTop (𝓝 1) := by
    simp only [Function.comp_apply, hnorm]
    exact tendsto_const_nhds
  norm_num at hlim
  exact zero_ne_one (tendsto_nhds_unique hlim hone)

end Maxwell
