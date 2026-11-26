import Maxwell.HillBandsPhysical
import Maxwell.HillPeriodComparison

/-! # Perturbation and signed scaling of ordered Hill levels -/

noncomputable section
namespace Maxwell.Hill

open scoped BoundedContinuousFunction ENNReal InnerProductSpace

/-- All finite trial-plane dimensions occur on the actual maximal Fourier domain. -/
theorem nonempty_plane_shiftedDomain {a k s : ℝ} {W R : FourierL2 →L[ℂ] FourierL2}
    (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u) (j : ℕ) :
    Nonempty (MinMax.Plane (ShiftedDomain R) j) := by
  classical
  let J : ShiftedDomain R →ₗ[ℂ] MinMax.OrderedCoefficients :=
    { toFun := fun u => ⟨fun n => u.val (n : ℤ), by
        apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
        have h : Summable fun n : ℤ => ‖u.val n‖ ^ (2 : ENNReal).toReal :=
          (memℓp_gen_iff (by norm_num)).1 u.val.property
        exact h.comp_injective (fun x y he => by exact_mod_cast he)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e (i : ℕ) : ShiftedDomain R := by
    let u : FourierL2 := lp.single 2 (i : ℤ) 1
    let f := ((s + modeEnergy a k (i : ℤ) : ℝ) : ℂ) • u + W u
    refine ⟨u, ⟨f, (hR u f).mp fun n => ?_⟩⟩
    change ((s + modeEnergy a k n : ℝ) : ℂ) * u n + W u n =
      ((s + modeEnergy a k (i : ℤ) : ℝ) : ℂ) * u n + W u n
    by_cases hn : n = (i : ℤ)
    · simp only [hn]
    · have hu : u n = 0 := lp.single_apply_ne _ _ _ hn
      rw [hu, mul_zero, mul_zero]
  apply MinMax.nonempty_plane_of_single_coordinates J e _ j
  intro i
  apply lp.ext
  funext n
  change (lp.single 2 (i : ℤ) (1 : ℂ) : FourierL2) (n : ℤ) =
    (lp.single 2 i (1 : ℂ) : MinMax.OrderedCoefficients) n
  by_cases hn : n = i
  · subst n
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ (by exact_mod_cast hn), lp.single_apply_ne _ _ _ hn]

/-- The maximal Fourier domain depends on the kinetic multiplier. A bounded
potential or a constant shift can vary without changing that domain. -/
theorem shiftedDomain_eq_of_potential_shift {a k s t : ℝ}
    {A B R S : FourierL2 →L[ℂ] FourierL2}
    (hR : ∀ u f, ShiftedSchrodinger a k s A u f ↔ R f = u)
    (hS : ∀ u f, ShiftedSchrodinger a k t B u f ↔ S f = u) :
    ShiftedDomain R = ShiftedDomain S := by
  ext u
  rw [mem_shiftedDomain_iff_kinetic hR, mem_shiftedDomain_iff_kinetic hS]

private theorem rayleigh_same_kinetic {a k s t : ℝ} {A B R S : FourierL2 →L[ℂ] FourierL2}
    (hi : Function.Injective R) (hj : Function.Injective S)
    (hR : ∀ u f, ShiftedSchrodinger a k s A u f ↔ R f = u)
    (hS : ∀ u f, ShiftedSchrodinger a k t B u f ↔ S f = u)
    (u : ShiftedDomain R) (v : ShiftedDomain S) (he : v.val = u.val) :
    fourierRayleigh R hi s u - (inner ℂ u.val (A u.val)).re =
      fourierRayleigh S hj t v - (inner ℂ u.val (B u.val)).re := by
  have hs := kineticRayleigh_hasSum hj hS v
  rw [he] at hs
  exact (kineticRayleigh_hasSum hi hR u).unique hs

/-- At fixed momentum, the distance between corresponding ordered levels
is bounded by the potential operator norm difference. -/
theorem level_fourierRayleigh_abs_sub_le_of_potential {a k s t : ℝ}
    {A B R S : FourierL2 →L[ℂ] FourierL2}
    (hi : Function.Injective R) (hj : Function.Injective S)
    (hR : ∀ u f, ShiftedSchrodinger a k s A u f ↔ R f = u)
    (hS : ∀ u f, ShiftedSchrodinger a k t B u f ↔ S f = u)
    (j : ℕ) {δ : ℝ} (hδ : ‖B - A‖ ≤ δ) :
    |MinMax.level j (fourierRayleigh S hj t) - MinMax.level j (fourierRayleigh R hi s)| ≤ δ := by
  letI := nonempty_plane_shiftedDomain hR j
  let D := ShiftedDomain R
  let F := ShiftedDomain S
  have hDF : D = F := shiftedDomain_eq_of_potential_shift hR hS
  let transport (u : D) : F := ⟨u.val, hDF ▸ u.property⟩
  let q := fourierRayleigh R hi s
  let p (u : D) := fourierRayleigh S hj t (transport u)
  have hquot : MinMax.level j p = MinMax.level j (fourierRayleigh S hj t) :=
    level_transport_submodule D F hDF j _
  have hq : MinMax.Admissible j q := fourierRayleigh_admissible hi hR j
  rw [← hquot]
  apply MinMax.level_perturbation hq
  intro u hu
  have he : p u - q u = (inner ℂ u.val ((B - A) u.val)).re := by
    have heq := rayleigh_same_kinetic hi hj hR hS u (transport u) rfl
    change q u - (inner ℂ u.val (A u.val)).re = p u - (inner ℂ u.val (B u.val)).re at heq
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
    linarith
  have hn : ‖u.val‖ = 1 := hu
  rw [he]
  calc
    _ ≤ ‖inner ℂ u.val ((B - A) u.val)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u.val‖ * ‖(B - A) u.val‖ := norm_inner_le_norm _ _
    _ ≤ ‖u.val‖ * (‖B - A‖ * ‖u.val‖) :=
      mul_le_mul_of_nonneg_left ((B - A).le_opNorm _) (norm_nonneg _)
    _ ≤ δ := by simpa only [hn, mul_one, one_mul] using hδ

/-- For coefficients d of the same sign, the ordered level divided by d
decreases with d. Comparing the levels before division uses positive
scaling even when both coefficients are negative. -/
theorem level_fourierRayleigh_scaled_ratio_antitone {a k s t d₁ d₂ : ℝ}
    (V : FourierL2 →L[ℂ] FourierL2) {R S : FourierL2 →L[ℂ] FourierL2}
    (hi : Function.Injective R) (hj : Function.Injective S)
    (hR : ∀ u f, ShiftedSchrodinger a k s ((d₁ : ℂ) • V) u f ↔ R f = u)
    (hS : ∀ u f, ShiftedSchrodinger a k t ((d₂ : ℂ) • V) u f ↔ S f = u)
    (j : ℕ) (hd : d₁ ≤ d₂) (hsign : 0 < d₁ ∨ d₂ < 0) :
    MinMax.level j (fourierRayleigh S hj t) / d₂ ≤ MinMax.level j (fourierRayleigh R hi s) / d₁ := by
  letI := nonempty_plane_shiftedDomain hR j
  let D := ShiftedDomain R
  let F := ShiftedDomain S
  have hDF : D = F := shiftedDomain_eq_of_potential_shift hR hS
  let transport (u : D) : F := ⟨u.val, hDF ▸ u.property⟩
  let q := fourierRayleigh R hi s
  let p (u : D) := fourierRayleigh S hj t (transport u)
  have hquot : MinMax.level j p = MinMax.level j (fourierRayleigh S hj t) :=
    level_transport_submodule D F hDF j _
  have hq : MinMax.Admissible j q := fourierRayleigh_admissible hi hR j
  have hp : MinMax.Admissible j p :=
    admissible_transport_submodule D F hDF j _ (fourierRayleigh_admissible hj hS j)
  let c := d₂ / d₁
  have hd₁ : d₁ ≠ 0 := hsign.elim (fun h => h.ne') (fun h => (hd.trans_lt h).ne)
  have hd₂ : d₂ ≠ 0 := hsign.elim (fun h => (h.trans_le hd).ne') (fun h => h.ne)
  have hc : 0 < c := hsign.elim (fun h => div_pos (h.trans_le hd) h)
    (fun h => div_pos_of_neg_of_neg h (hd.trans_lt h))
  have hm : c * d₁ = d₂ := div_mul_cancel₀ _ hd₁
  have hdiv (x : ℝ) : (c * x) / d₂ = x / d₁ := by
    dsimp only [c]
    field_simp
  have hscaled (u : D) : ∃ K : ℝ, 0 ≤ K ∧ p u - c * q u = (1-c) * K := by
    let K := q u - d₁ * (inner ℂ u.val (V u.val)).re
    have hsum := kineticRayleigh_hasSum hi hR u
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul] at hsum
    have hK : 0 ≤ K := by
      apply hasSum_le (f := fun _ : ℤ => (0 : ℝ)) _ (hasSum_zero) hsum
      exact fun n => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsame := rayleigh_same_kinetic hi hj hR hS u (transport u) rfl
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul,
      ContinuousLinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul] at hsame
    change K = p u - d₂ * (inner ℂ u.val (V u.val)).re at hsame
    have hP : p u = K + d₂ * (inner ℂ u.val (V u.val)).re := by linarith
    have hQ : q u = K + d₁ * (inner ℂ u.val (V u.val)).re := by dsimp only [K]; ring
    refine ⟨K, hK, ?_⟩
    rw [hP, hQ, ← hm]
    ring
  have hq' : MinMax.Admissible j (fun u => c * q u) := by
    simpa only [add_zero] using hq.affine hc.le 0
  rw [← hquot, ← hdiv (MinMax.level j q)]
  rcases hsign with hpos | hneg
  · have hc₁ : 1 ≤ c := (le_div_iff₀ hpos).mpr (by simpa only [one_mul] using hd)
    have hle : MinMax.level j p ≤ c * MinMax.level j q := by
      rw [← MinMax.level_smul hq hc]
      apply MinMax.level_mono hp hq'
      intro u _
      obtain ⟨K, hK, h⟩ := hscaled u
      exact sub_nonpos.mp (h.trans_le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc₁) hK))
    exact div_le_div_of_nonneg_right hle ((hpos.trans_le hd).le)
  · have hc₁ : c ≤ 1 := (div_le_one_of_neg (hd.trans_lt hneg)).mpr hd
    have hle : c * MinMax.level j q ≤ MinMax.level j p := by
      rw [← MinMax.level_smul hq hc]
      apply MinMax.level_mono hq' hp
      intro u _
      obtain ⟨K, hK, h⟩ := hscaled u
      exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hc₁) hK).trans_eq h.symm)
    apply (div_le_iff_of_neg hneg).mpr
    rw [div_mul_cancel₀ _ hd₂]
    exact hle


section Physical

open MeasureTheory

variable {P : ℝ} [Fact (0 < P)]

omit [Fact (0 < P)] in
/-- Rescaling the potential preserves its physical period. -/
theorem scaledPotential_periodic (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (d : ℝ) :
    Function.Periodic (d • V : ℝ →ᵇ ℝ) P := by
  intro x
  change d * V (x + P) = d * V x
  rw [hV x]

/-- Multiplying the physical potential by a real number rescales its Fourier operator. -/
theorem fourierPotential_descend_smul (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (d : ℝ) :
    fourierPotential (descendPotential (d • V) (scaledPotential_periodic V hV d)) =
      (d : ℂ) • fourierPotential (descendPotential V hV) := by
  ext u : 1
  apply (circleFourier P).injective
  rw [ContinuousLinearMap.smul_apply, map_smul, circleFourier_fourierPotential, circleFourier_fourierPotential]
  apply Lp.ext
  let U := circleFourier P u
  let V₁ := descendPotential (d • V) (scaledPotential_periodic V hV d)
  let V₀ := descendPotential V hV
  filter_upwards [circlePotential_ae V₁ U, circlePotential_ae V₀ U,
    Lp.coeFn_smul (d : ℂ) (circlePotential V₀ U)] with q h₁ h₀ hsmul
  change circlePotential V₁ U q = ((d : ℂ) • circlePotential V₀ U) q
  rw [h₁, hsmul, Pi.smul_apply, h₀, smul_eq_mul]
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  change ((descendPotential (d • V) (scaledPotential_periodic V hV d) (x : AddCircle P) : ℝ) : ℂ) *
      U (x : AddCircle P) =
    (d : ℂ) * ((descendPotential V hV (x : AddCircle P) : ℂ) * U (x : AddCircle P))
  rw [descendPotential_coe, descendPotential_coe]
  change ((d * V x : ℝ) : ℂ) * U (x : AddCircle P) =
    (d : ℂ) * ((V x : ℂ) * U (x : AddCircle P))
  rw [Complex.ofReal_mul, mul_assoc]

/-- A uniform physical potential error bounds the variation of each ordered
band at the same Bloch momentum and period. -/
theorem physicalBandLevel_abs_sub_le_of_bound (j : ℕ) (V W : ℝ →ᵇ ℝ)
    (hV : Function.Periodic V P) (hW : Function.Periodic W P) (k : ℝ)
    {δ : ℝ} (hδ : ∀ x, |V x - W x| ≤ δ) :
    |physicalBandLevel j V hV k - physicalBandLevel j W hW k| ≤ δ := by
  let R := physicalOrderedSpectrum W hW k
  let S := physicalOrderedSpectrum V hV k
  change |S.levels j - R.levels j| ≤ δ
  rw [← S.variational j, ← R.variational j]
  exact level_fourierRayleigh_abs_sub_le_of_potential R.injective S.injective
    R.graph S.graph j (norm_fourierPotential_sub_le_of_bound V W hV hW hδ)

/-- A bound on the base potential controls the change of a band under a real scale change. -/
theorem physicalBandLevel_scaled_abs_sub_le (j : ℕ) (V : ℝ →ᵇ ℝ)
    (hV : Function.Periodic V P) (k d₁ d₂ : ℝ) {C : ℝ} (hC : ∀ x, |V x| ≤ C) :
    |physicalBandLevel j (d₂ • V) (scaledPotential_periodic V hV d₂) k -
      physicalBandLevel j (d₁ • V) (scaledPotential_periodic V hV d₁) k| ≤ |d₂-d₁| * C := by
  apply physicalBandLevel_abs_sub_le_of_bound
  intro x
  change |d₂ * V x - d₁ * V x| ≤ _
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

/-- The quotient of the ordered physical band by its potential scale is
antitone on each of the two open half-lines of scales. -/
theorem physicalBandLevel_scaled_ratio_antitone (j : ℕ) (V : ℝ →ᵇ ℝ)
    (hV : Function.Periodic V P) (k : ℝ) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂)
    (hsign : 0 < d₁ ∨ d₂ < 0) :
    physicalBandLevel j (d₂ • V) (scaledPotential_periodic V hV d₂) k / d₂ ≤
      physicalBandLevel j (d₁ • V) (scaledPotential_periodic V hV d₁) k / d₁ := by
  let V₁ : ℝ →ᵇ ℝ := d₁ • V
  let V₂ : ℝ →ᵇ ℝ := d₂ • V
  let h₁ : Function.Periodic V₁ P := scaledPotential_periodic V hV d₁
  let h₂ : Function.Periodic V₂ P := scaledPotential_periodic V hV d₂
  let R := physicalOrderedSpectrum V₁ h₁ k
  let S := physicalOrderedSpectrum V₂ h₂ k
  let A := fourierPotential (descendPotential V hV)
  have hR : ∀ u f, ShiftedSchrodinger (2 * Real.pi / P) k (physicalBandShift V₁ h₁)
      ((d₁ : ℂ) • A) u f ↔ R.inverse f = u := by
    rw [show (d₁ : ℂ) • A = fourierPotential (descendPotential V₁ h₁) from
      (fourierPotential_descend_smul V hV d₁).symm]
    exact R.graph
  have hS : ∀ u f, ShiftedSchrodinger (2 * Real.pi / P) k (physicalBandShift V₂ h₂)
      ((d₂ : ℂ) • A) u f ↔ S.inverse f = u := by
    rw [show (d₂ : ℂ) • A = fourierPotential (descendPotential V₂ h₂) from
      (fourierPotential_descend_smul V hV d₂).symm]
    exact S.graph
  change S.levels j / d₂ ≤ R.levels j / d₁
  rw [← S.variational j, ← R.variational j]
  exact level_fourierRayleigh_scaled_ratio_antitone A R.injective S.injective hR hS j hd hsign

end Physical

end Maxwell.Hill
