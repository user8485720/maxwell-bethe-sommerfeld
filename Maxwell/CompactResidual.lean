import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A quantitative residual criterion for compact self-adjoint operators -/

noncomputable section

namespace Maxwell

open Filter Set Metric
open scoped InnerProductSpace NNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A self-adjoint operator with a small strict residual has a real spectral
point strictly closer to zero than the residual threshold. -/
theorem exists_real_spectrum_near_zero_of_selfAdjoint_residual
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) {δ : ℝ}
    (hδ : 0 < δ) (hu : ‖A u‖ < δ * ‖u‖) :
    ∃ t : ℝ, t ∈ spectrum ℝ A ∧ |t| < δ := by
  by_contra! hgap
  have hle : algebraMap ℝ (H →L[ℂ] H) (δ^2) ≤ A^2 := by
    rw [← cfc_const (δ^2) A (ha := hA), ← cfc_pow_id (R := ℝ) A 2 (ha := hA)]
    apply (cfc_le_iff (fun _ : ℝ => δ^2) (fun t : ℝ => t^2) A
      (by fun_prop) (by fun_prop) hA).2
    intro t ht
    have hm := (sq_le_sq₀ hδ.le (abs_nonneg t)).2 (hgap t ht)
    rwa [sq_abs] at hm
  have hpositive : (A^2 - algebraMap ℝ (H →L[ℂ] H) (δ^2)).IsPositive :=
    (ContinuousLinearMap.le_def _ _).mp hle
  have hq := hpositive.re_inner_nonneg_left u
  have hA₂ : (A^2) u = A (A u) := by rw [pow_two, ContinuousLinearMap.mul_apply]
  change 0 ≤ (inner ℂ ((A^2 - algebraMap ℝ (H →L[ℂ] H) (δ^2)) u) u).re at hq
  rw [ContinuousLinearMap.sub_apply, hA₂] at hq
  change 0 ≤ (inner ℂ (A (A u) - ((δ^2 : ℝ) : ℂ) • u) u).re at hq
  have hs : inner ℂ (A (A u)) u = inner ℂ (A u) (A u) :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA) (A u) u
  rw [inner_sub_left, inner_smul_left, hs, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul,
    show (inner ℂ (A u) (A u)).re = ‖A u‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (A u),
    show (inner ℂ u u).re = ‖u‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) u] at hq
  have hlt := (sq_lt_sq₀ (norm_nonneg (A u)) (mul_nonneg hδ.le (norm_nonneg u))).2 hu
  rw [mul_pow] at hlt
  linarith

/-- Every nonzero real spectral point of a compact self-adjoint operator
is attained by a unit eigenvector. -/
theorem exists_unit_eigenvector_of_nonzero_real_spectrum
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) (hsa : IsSelfAdjoint K)
    {s : ℝ} (hspec : s ∈ spectrum ℝ K) (hs : s ≠ 0) :
    ∃ v : H, ‖v‖ = 1 ∧ K v = (s : ℂ) • v := by
  let B := algebraMap ℝ (H →L[ℂ] H) s - K
  have hB : IsSelfAdjoint B := (IsSelfAdjoint.algebraMap _ (.all s)).sub hsa
  have hB_apply (x : H) : B x = (s : ℂ) • x - K x := rfl
  have hnot : ¬ IsUnit B := spectrum.mem_iff.mp hspec
  let M (n : ℕ) : ℝ := (n : ℝ) + 1
  have hM (n : ℕ) : 0 < M n := by dsimp [M]; positivity
  have hseq (n : ℕ) : ∃ x : H, M n * ‖B x‖ < ‖x‖ := by
    by_contra! hb
    apply hnot
    let C : ℝ≥0 := ⟨M n, (hM n).le⟩
    have ha := B.antilipschitz_of_bound (K := C) (fun x => hb x)
    rw [ContinuousLinearMap.isUnit_iff_bijective,
      ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
    refine ⟨?_, ⟨C, ha⟩⟩
    rw [Submodule.topologicalClosure_eq_top_iff, B.orthogonal_range,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hB, LinearMap.ker_eq_bot]
    exact ha.injective
  choose x hx using hseq
  have hxpos (n : ℕ) : 0 < ‖x n‖ :=
    (mul_nonneg (hM n).le (norm_nonneg _)).trans_lt (hx n)
  let u (n : ℕ) : H := ((‖x n‖ : ℂ)⁻¹) • x n
  have hu (n : ℕ) : ‖u n‖ = 1 := by
    rw [show ‖u n‖ = ‖((‖x n‖ : ℂ)⁻¹)‖ * ‖x n‖ from norm_smul _ _,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (hxpos n).ne']
  have hBu (n : ℕ) : ‖B (u n)‖ < 1 / M n := by
    change ‖B (((‖x n‖ : ℂ)⁻¹) • x n)‖ < _
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), ← div_eq_inv_mul,
      div_lt_div_iff₀ (hxpos n) (hM n)]
    simpa only [one_mul, mul_one, mul_comm] using hx n
  have hzero : Tendsto (fun n => B (u n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hBu n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n => 1 / M n) atTop (𝓝 0))
  let C := closure (K '' closedBall (0 : H) 1)
  have hC : IsCompact C := hK.isCompact_closure_image_closedBall (f := K.toLinearMap) 1
  have hmem (n : ℕ) : K (u n) ∈ C :=
    subset_closure ⟨u n, by simp [Metric.mem_closedBall, hu], rfl⟩
  obtain ⟨p, _, σ, hσ, hp⟩ := hC.tendsto_subseq hmem
  have hsum := hp.add (hzero.comp hσ.tendsto_atTop)
  have hscl : Tendsto (fun n => (s : ℂ) • u (σ n)) atTop (𝓝 p) := by
    change Tendsto (fun n => K (u (σ n)) + B (u (σ n))) atTop (𝓝 (p + 0)) at hsum
    simpa only [hB_apply, add_sub_cancel, add_zero] using hsum
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  let v := (s : ℂ)⁻¹ • p
  have hv : Tendsto (fun n => u (σ n)) atTop (𝓝 v) := by
    simpa only [v, smul_smul, inv_mul_cancel₀ hsC, one_smul] using hscl.const_smul (s : ℂ)⁻¹
  have hunit : ‖v‖ = 1 := tendsto_nhds_unique hv.norm (by simpa only [hu] using tendsto_const_nhds)
  have hkv : K v = p := tendsto_nhds_unique ((K.continuous.tendsto v).comp hv) hp
  refine ⟨v, hunit, hkv.trans ?_⟩
  simp [v, smul_smul, hsC]

/-- A compact self-adjoint operator with a strict residual bound has an
eigenvalue within that radius when the interval excludes zero. -/
theorem exists_eigenvalue_near_of_compact_selfAdjoint_residual
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) (hsa : IsSelfAdjoint K) (u : H)
    {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    (hres : ‖K u - (r : ℂ) • u‖ < δ * ‖u‖) :
    ∃ s : ℝ, |s-r| < δ ∧ ∃ v : H, v ≠ 0 ∧ K v = (s : ℂ) • v := by
  let A := K - algebraMap ℝ (H →L[ℂ] H) r
  have hA : IsSelfAdjoint A := hsa.sub (IsSelfAdjoint.algebraMap _ (.all r))
  obtain ⟨t, ht, htd⟩ :=
    exists_real_spectrum_near_zero_of_selfAdjoint_residual A hA u hδ hres
  let s := r + t
  have hs : 0 < s := by
    dsimp only [s]
    linarith [(abs_lt.mp htd).1]
  have hspec : s ∈ spectrum ℝ K := by
    have h := spectrum.mem_iff.mp ht
    apply spectrum.mem_iff.mpr
    have he : algebraMap ℝ (H →L[ℂ] H) s - K = algebraMap ℝ (H →L[ℂ] H) t - A := by
      simp only [s, A, map_add]
      abel
    rw [he]
    exact h
  obtain ⟨v, hv, he⟩ := exists_unit_eigenvector_of_nonzero_real_spectrum K hK hsa hspec hs.ne'
  refine ⟨s, ?_, v, ?_, he⟩
  · simpa only [s, add_sub_cancel_left] using htd
  · intro h
    rw [h, norm_zero] at hv
    norm_num at hv

end Maxwell
