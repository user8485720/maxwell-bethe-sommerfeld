import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Positive spectrum near zero for an injective noninvertible operator -/

noncomputable section

namespace Maxwell

/-- Zero is approached from above by real spectral points of every positive,
injective, noninvertible bounded operator on a complex Hilbert space. -/
theorem exists_pos_lt_mem_spectrum_of_injective_of_not_isUnit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (hR : R.IsPositive) (hinj : Function.Injective R)
    (hunit : ¬ IsUnit R) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s ∈ spectrum ℝ R, 0 < s ∧ s < δ := by
  classical
  by_contra hgap
  have hzero : (0 : ℝ) ∈ spectrum ℝ R := spectrum.zero_mem ℝ hunit
  have hRnonneg : 0 ≤ R := (ContinuousLinearMap.nonneg_iff_isPositive R).mpr hR
  have hRsa : IsSelfAdjoint R := hR.isSelfAdjoint
  let bump : ℝ → ℝ := fun s => max 0 (1 - s / δ)
  have hcont : Continuous bump := by
    dsimp [bump]
    fun_prop
  have hann : R * cfc bump R = 0 := by
    calc
      R * cfc bump R = cfc id R * cfc bump R := by rw [cfc_id ℝ R (ha := hRsa)]
      _ = cfc (fun s => s * bump s) R :=
        (cfc_mul id bump R continuous_id.continuousOn hcont.continuousOn).symm
      _ = cfc (0 : ℝ → ℝ) R := by
        apply cfc_congr
        intro s hs
        by_cases hsz : s = 0
        · simp [hsz]
        have hspos : 0 < s := lt_of_le_of_ne (spectrum_nonneg_of_nonneg hRnonneg hs) (Ne.symm hsz)
        have hsδ : δ ≤ s := le_of_not_gt (fun hlt => hgap ⟨s, hs, hspos, hlt⟩)
        have hbump : bump s = 0 := max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hδ).mpr (by simpa)))
        simp [hbump]
      _ = 0 := cfc_zero ℝ R
  have hvanish : cfc bump R = 0 := by
    ext x
    apply hinj
    simpa using congrArg (fun T : H →L[ℂ] H => T x) hann
  have heq : (spectrum ℝ R).EqOn bump (0 : ℝ → ℝ) :=
    eqOn_of_cfc_eq_cfc (hvanish.trans (cfc_zero ℝ R).symm)
      hcont.continuousOn continuous_zero.continuousOn hRsa
  have hbad := heq hzero
  simp [bump] at hbad

end Maxwell
