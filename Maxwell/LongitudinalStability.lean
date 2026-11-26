import Maxwell.Coercive

/-! # Stability of the longitudinal component under coefficient convergence -/

noncomputable section
namespace Maxwell

open Filter
open scoped InnerProductSpace Topology

/-- Under uniformly bounded, uniformly coercive coefficient operators that converge
strongly, convergence of the transverse component and vanishing of the longitudinal
defect imply strong convergence of the full field. -/
theorem tendsto_of_starProjection_defect {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] (K : Submodule ℂ X) [CompleteSpace K]
    (A_n : ℕ → X →L[ℂ] X) (A : X →L[ℂ] X) {m M : ℝ}
    (hm : 0 < m) (hM : ∀ n, ‖A_n n‖ ≤ M)
    (hcoer : ∀ n x, m * ‖x‖ ^ 2 ≤ (inner ℂ x (A_n n x)).re)
    (hcoerA : ∀ x, m * ‖x‖ ^ 2 ≤ (inner ℂ x (A x)).re)
    (hA : ∀ x, Tendsto (fun n => A_n n x) atTop (𝓝 (A x)))
    {E : ℕ → X} {v : X}
    (htrans : Tendsto (fun n => E n - K.starProjection (E n)) atTop (𝓝 v))
    (hdefect : Tendsto (fun n => K.starProjection (A_n n (E n))) atTop (𝓝 0)) :
    ∃ e, Tendsto E atTop (𝓝 e) ∧ K.starProjection (A e) = 0 := by
  let P := K.starProjection
  let B : K →L[ℂ] K := K.orthogonalProjection.comp (A.comp K.subtypeL)
  have hB (u : K) : m * ‖u‖ ^ 2 ≤ (inner ℂ u (B u)).re := by
    change m * ‖(u : X)‖ ^ 2 ≤ (inner ℂ u (K.orthogonalProjection (A u))).re
    rw [Submodule.inner_orthogonalProjection_eq_of_mem_left]
    exact hcoerA u
  obtain ⟨eL, heL⟩ := surjective_of_re_inner_coercive B hm hB (-K.orthogonalProjection (A v))
  let e := v + (eL : X)
  have he : P (A e) = 0 := by
    have h : P (A eL) = -P (A v) := congrArg (fun u : K => (u : X)) heL
    change P (A (v + eL)) = 0
    rw [map_add, map_add, h, add_neg_cancel]
  refine ⟨e, ?_, he⟩
  let f (n : ℕ) := E n - P (E n) - v
  let w (n : ℕ) := P (E n) - (eL : X)
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa only [f, sub_self] using htrans.sub (tendsto_const_nhds (x := v))
  have hAf : Tendsto (fun n => A_n n (f n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hlim : Tendsto (fun n => M * ‖f n‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hf.norm.const_mul M
    exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
      ((A_n n).le_opNorm (f n)).trans (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))) hlim
  have hPAf : Tendsto (fun n => P (A_n n (f n))) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_apply] using (P.continuous.tendsto 0).comp hAf
  have hPAe : Tendsto (fun n => P (A_n n e)) atTop (𝓝 0) := by
    simpa only [he, Function.comp_apply] using (P.continuous.tendsto (A e)).comp (hA e)
  have hw_eq (n : ℕ) : w n = E n - e - f n := by
    dsimp only [w, e, f]
    abel
  have hPAw : Tendsto (fun n => P (A_n n (w n))) atTop (𝓝 0) := by
    simpa only [hw_eq, map_sub, sub_zero] using (hdefect.sub hPAe).sub hPAf
  have hbound (n : ℕ) : ‖w n‖ ≤ m⁻¹ * ‖P (A_n n (w n))‖ := by
    have hmem : w n ∈ K := K.sub_mem (K.starProjection_apply_mem _) eL.property
    have hP : P (w n) = w n := Submodule.starProjection_eq_self_iff.mpr hmem
    have hinner : inner ℂ (w n) (P (A_n n (w n))) = inner ℂ (w n) (A_n n (w n)) := by
      rw [← K.inner_starProjection_left_eq_right, hP]
    have hco := hcoer n (w n)
    rw [← hinner] at hco
    have hb := hco.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    rw [le_inv_mul_iff₀ hm]
    by_cases hz : w n = 0
    · simp [hz]
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hz)).mp (by nlinarith only [hb])
  have hw : Tendsto w atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hlim : Tendsto (fun n => m⁻¹ * ‖P (A_n n (w n))‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hPAw.norm.const_mul m⁻¹
    exact squeeze_zero (fun n => norm_nonneg _) hbound hlim
  have hsum (n : ℕ) : f n + w n + e = E n := by
    dsimp only [w, e, f]
    abel
  simpa only [hsum, add_zero, zero_add] using (hf.add hw).add (tendsto_const_nhds (x := e))

end Maxwell
