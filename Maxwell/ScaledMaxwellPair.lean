import Maxwell.CellModes

/-! # Normalized high-frequency Maxwell pairs -/

noncomputable section
namespace Maxwell.Fiber

open scoped InnerProductSpace

/-- Normalize the magnetic norm to one and scale the electric field so both
curl equations carry one factor of the integer frequency scale. -/
theorem exists_normalized_cellMode_of_not_noCellMode {a : ℝ} {k : Wave}
    (A : CellL2 →L[ℂ] CellL2) {m : ℝ} (hm : 0 < m)
    (hA : ∀ u, m * ‖u‖^2 ≤ (inner ℂ u (A u)).re)
    {N : ℕ} (hN : 0 < N) {z : ℝ}
    (hn : ¬ NoCellMode a k A (((N : ℂ)^2) * (z : ℂ))) :
    ∃ H E : CellL2, ‖H‖ = 1 ∧ CellCurl a k H ((N : ℂ) • A E) ∧
      CellCurl a k E (((N : ℂ) * (z : ℂ)) • H) := by
  classical
  simp only [NoCellMode, not_forall] at hn
  obtain ⟨H, E, hH, hE, hne⟩ := hn
  have hHne : H ≠ 0 := by
    intro hh
    subst H
    have hAE : A E = 0 := by
      apply lp.ext
      funext n
      have h := hH n
      change curlL _ 0 = A E n at h
      simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply] using h.symm
    have hEne : E ≠ 0 := fun he => hne ⟨rfl, he⟩
    have hb := hA E
    rw [hAE, inner_zero_right, Complex.zero_re] at hb
    exact (not_le_of_gt (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hEne)))) hb
  let t : ℝ := ‖H‖⁻¹
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hHne)
  have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨(t : ℂ) • H, (N : ℂ)⁻¹ • ((t : ℂ) • E), ?_, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hHne)
  · rw [map_smul, smul_smul, mul_inv_cancel₀ hNz, one_smul, map_smul]
    exact hH.smul (t : ℂ)
  · have h := (hE.smul (t : ℂ)).smul (N : ℂ)⁻¹
    have he : (N : ℂ)⁻¹ * ((t : ℂ) * ((N : ℂ)^2 * (z : ℂ))) =
        ((N : ℂ) * (z : ℂ)) * (t : ℂ) := by
      field_simp [hNz]
    simpa only [smul_smul, he] using h

/-- The Green identity gives the sharp coercive bound on the scaled electric
norm when the magnetic norm equals one. -/
theorem norm_electric_le_div_sqrt_of_scaled_cellMode {a : ℝ} {k : Wave}
    (A : CellL2 →L[ℂ] CellL2) {m : ℝ} (hm : 0 < m)
    (hA : ∀ u, m * ‖u‖^2 ≤ (inner ℂ u (A u)).re)
    {N : ℕ} (hN : 0 < N) {z B : ℝ} (hB : 0 ≤ B) (hzB : z ≤ B^2)
    {H E : CellL2} (hMass : ‖H‖ = 1)
    (hH : CellCurl a k H ((N : ℂ) • A E))
    (hE : CellCurl a k E (((N : ℂ) * (z : ℂ)) • H)) :
    ‖E‖ ≤ B / Real.sqrt m := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hh := hE.green hH
  rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at hh
  have hc : star ((N : ℂ) * (z : ℂ)) = (N : ℂ) * (z : ℂ) := by simp
  change star ((N : ℂ) * (z : ℂ)) * ((‖H‖ : ℂ)^2) =
    (N : ℂ) * inner ℂ E (A E) at hh
  rw [hc, hMass, Complex.ofReal_one, one_pow, mul_one] at hh
  have hEinner : inner ℂ E (A E) = (z : ℂ) :=
    (mul_left_cancel₀ hn hh).symm
  have hbound : m * ‖E‖^2 ≤ B^2 := by
    exact (by simpa only [hEinner, Complex.ofReal_re] using hA E : m * ‖E‖^2 ≤ z).trans hzB
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hm)).mpr
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) hB).mp
  rw [mul_pow, Real.sq_sqrt hm.le, mul_comm]
  exact hbound

/-- An exact mode in a positively scaled frequency window supplies a unit
magnetic field and a uniformly bounded scaled electric field. -/
theorem exists_normalized_scaled_cellMode_of_not_noCellMode {a : ℝ} {k : Wave}
    (A : CellL2 →L[ℂ] CellL2) {m : ℝ} (hm : 0 < m)
    (hA : ∀ u, m * ‖u‖^2 ≤ (inner ℂ u (A u)).re)
    {N : ℕ} (hN : 0 < N) {α B ω : ℝ} (hα : 0 ≤ α)
    (hω : ω ∈ Set.Icc (α*(N : ℝ)) (B*(N : ℝ)))
    (hmode : ¬ NoCellMode a k A ((ω^2 : ℝ) : ℂ)) :
    ∃ H E : CellL2, ‖H‖ = 1 ∧ ‖E‖ ≤ B/Real.sqrt m ∧
      CellCurl a k H ((N : ℂ) • A E) ∧
      CellCurl a k E (((N : ℂ) * (((ω/(N : ℝ))^2 : ℝ) : ℂ)) • H) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let z := (ω / (N : ℝ))^2
  have hz : (N : ℂ)^2 * (z : ℂ) = ((ω^2 : ℝ) : ℂ) := by
    have hr : (N : ℝ)^2 * z = ω^2 := by dsimp [z]; field_simp [hNr.ne']
    exact_mod_cast hr
  have hmode' : ¬ NoCellMode a k A (((N : ℂ)^2) * (z : ℂ)) := by
    rw [hz]
    exact hmode
  obtain ⟨H, E, hHn, hH, hE⟩ := exists_normalized_cellMode_of_not_noCellMode A hm hA hN hmode'
  have hω₀ : 0 ≤ ω := (mul_nonneg hα hNr.le).trans hω.1
  have hx : 0 ≤ ω/(N : ℝ) := div_nonneg hω₀ hNr.le
  have hB : ω/(N : ℝ) ≤ B := (div_le_iff₀ hNr).mpr hω.2
  have hEn := norm_electric_le_div_sqrt_of_scaled_cellMode A hm hA hN (hx.trans hB)
    (pow_le_pow_left₀ hx hB 2) hHn hH hE
  exact ⟨H, E, hHn, hEn, hH, hE⟩

end Maxwell.Fiber
