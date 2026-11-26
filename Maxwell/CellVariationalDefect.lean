import Maxwell.CellVariationalSpectrum

/-! # Cell resolvent defect of weak cutoff fields

The solenoidal projection preserves the full weak curl. Testing the
difference from the transverse resolvent against itself turns the two
Maxwell residuals into an estimate in the magnetic norm.
-/

noncomputable section

namespace Maxwell.Fiber

open scoped InnerProductSpace

private theorem norm_le_of_coercive_defect {b Y D G F : ℝ} (hb : 0 < b)
    (hY : 0 ≤ Y) (hG : 0 ≤ G) (hF : 0 ≤ F)
    (h : Y ^ 2 + b * D ^ 2 ≤ Y * G + D * F) :
    Y ≤ G + F / Real.sqrt b := by
  let r := Real.sqrt b
  have hr : 0 < r := Real.sqrt_pos.mpr hb
  have hr₂ : r ^ 2 = b := Real.sq_sqrt hb.le
  have hcross : (r * D) * (F / r) = D * F := by
    field_simp
  have hsq : (r * D) ^ 2 = b * D ^ 2 := by rw [mul_pow, hr₂]
  have hD : 0 ≤ (r * D - F / r) ^ 2 := sq_nonneg _
  have hp : Y ^ 2 ≤ G ^ 2 + (F / r) ^ 2 := by
    nlinarith only [h, hcross, hsq, hD, sq_nonneg (Y - G)]
  apply (sq_le_sq₀ hY (add_nonneg hG (div_nonneg hF hr.le))).mp
  nlinarith only [hp, mul_nonneg hG (div_nonneg hF hr.le)]

/-- The weak Maxwell residuals bound the magnetic defect for the transverse
inverse at minus one and the size of the discarded longitudinal component. -/
theorem cellVariational_defect {a : ℝ} {k : Wave} {A T R : CellL2 →L[ℂ] CellL2}
    (hTA : ∀ u, T (A u) = u)
    (hR : ∀ u, SolvesTransverseForm a k T (R u) u)
    {b z : ℝ} (hb : 0 < b) (hT : ∀ c, b*‖c‖^2 ≤ (inner ℂ c (T c)).re) (hz : 0 < z)
    {H E c d : CellL2} (hc : CellCurl a k H c) (hd : CellCurl a k E d) :
    let x := (cellSolenoidal a k).starProjection H
    ‖x - ((1+z : ℝ) : ℂ) • R x‖ ≤
      2 * ‖d - (z : ℂ) • H‖ + (‖T‖ / Real.sqrt b) * ‖c - A E‖ ∧
      z * ‖H-x‖ ≤ ‖d - (z : ℂ) • H‖ := by
  let S := cellSolenoidal a k
  let x := S.starProjection H
  let f := c - A E
  let g := d - (z : ℂ) • H
  let scale : ℂ := ((1+z : ℝ) : ℂ)
  change ‖x - scale • R x‖ ≤ 2 * ‖g‖ + (‖T‖ / Real.sqrt b) * ‖f‖ ∧
    z * ‖H-x‖ ≤ ‖g‖
  have horth : H-x ∈ Sᗮ := S.sub_starProjection_mem_orthogonal H
  obtain ⟨r, hr, hform⟩ := hR x
  have hRmem : R x ∈ S := mem_cellSolenoidal.mpr fun n => (hr n).1
  have hrsmem : scale • R x ∈ S := S.smul_mem scale hRmem
  have hrscurl : CellCurl a k (scale • R x) (scale • r) :=
    (show CellCurl a k (R x) r from fun n => (hr n).2).smul scale
  have hrs : TransverseCurl a k (scale • R x) (scale • r) :=
    fun n => ⟨mem_cellSolenoidal.mp hrsmem n, hrscurl n⟩
  let y := x - scale • R x
  let e := c - scale • r
  have hy : TransverseCurl a k y e := hc.project_solenoidal.sub hrs
  have hyMem : y ∈ S := mem_cellSolenoidal.mpr fun n => (hy n).1
  have hyCurl : CellCurl a k y e := fun n => (hy n).2
  have hGreen : inner ℂ e E = inner ℂ y d := hyCurl.green hd
  have horthEq : inner ℂ y H = inner ℂ y x := by
    have h := Submodule.inner_right_of_mem_orthogonal hyMem horth
    rw [inner_sub_right] at h
    exact sub_eq_zero.mp h
  have hTf : T f = T c - E := by dsimp [f]; rw [map_sub, hTA]
  have hYY : inner ℂ y y = inner ℂ y x - scale * inner ℂ y (R x) := by
    change inner ℂ y (x - scale • R x) = _
    rw [inner_sub_right, inner_smul_right]
  have hEE : inner ℂ e (T e) = inner ℂ e (T c) - scale * inner ℂ e (T r) := by
    change inner ℂ e (T (c - scale • r)) = _
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right]
  have hG : inner ℂ y g = inner ℂ y d - (z : ℂ) * inner ℂ y x := by
    change inner ℂ y (d - (z : ℂ) • H) = _
    rw [inner_sub_right, inner_smul_right, horthEq]
  have hvar : inner ℂ y y + inner ℂ e (T e) = inner ℂ y g + inner ℂ e (T f) := by
    rw [hYY, hEE, hG, hTf, inner_sub_right]
    unfold scale
    push_cast
    linear_combination -(1 + (z : ℂ)) * (hform y e hy) + hGreen
  have henergy : ‖y‖^2 + b*‖e‖^2 ≤ ‖y‖ * ‖g‖ + ‖e‖ * ‖T f‖ := by
    have h := congrArg Complex.re hvar
    simp only [Complex.add_re,
      show (inner ℂ y y).re = ‖y‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) y] at h
    have hgy : (inner ℂ y g).re ≤ ‖y‖*‖g‖ := re_inner_le_norm (𝕜 := ℂ) y g
    have hfe : (inner ℂ e (T f)).re ≤ ‖e‖*‖T f‖ := re_inner_le_norm (𝕜 := ℂ) e (T f)
    linarith [hT e]
  constructor
  · have hD := norm_le_of_coercive_defect hb (norm_nonneg y) (norm_nonneg g)
      (norm_nonneg (T f)) henergy
    have hQ : ‖T f‖ / Real.sqrt b ≤ (‖T‖ / Real.sqrt b) * ‖f‖ := by
      calc
        _ ≤ (‖T‖ * ‖f‖) / Real.sqrt b :=
          div_le_div_of_nonneg_right (T.le_opNorm f) (Real.sqrt_nonneg _)
        _ = _ := by ring
    change ‖y‖ ≤ _
    linarith [norm_nonneg g]
  · have hdS : d ∈ S := hd.output_solenoidal
    have hdQ : Sᗮ.starProjection d = 0 := by
      rw [Submodule.starProjection_orthogonal_val, S.starProjection_eq_self_iff.mpr hdS, sub_self]
    have hgQ : Sᗮ.starProjection g = -((z : ℂ) • (H-x)) := by
      change Sᗮ.starProjection (d - (z : ℂ) • H) = _
      rw [map_sub, map_smul, hdQ, Submodule.starProjection_orthogonal_val, zero_sub]
    have h := Sᗮ.norm_starProjection_apply_le g
    rw [hgQ, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz] at h
    exact h

end Maxwell.Fiber
