import Maxwell.HillOrdering
import Maxwell.HillODEFiber
import Maxwell.HillResonance
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-! # Hill spectra under period multiplication and perturbation -/

noncomputable section
namespace Maxwell.Hill

open Matrix MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

private theorem multiplier_iff_mem_spectrum (A : Mat) (z : ℂ) :
    IsMultiplier A z ↔ z ∈ spectrum ℂ (complexify A) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  simp [IsMultiplier, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
    sub_eq_zero, eq_comm]

private theorem complexify_pow (A : Mat) (n : ℕ) :
    complexify (A ^ n) = complexify A ^ n :=
  Matrix.map_pow A Complex.ofRealHom n

/-- Repeating a positive number of native cells preserves existence of a unit
Floquet multiplier, including the two parabolic band-edge multipliers. -/
theorem abs_trace_pow_le_two_iff (A : Mat) (hA : A.det = 1) {n : ℕ} (hn : 0 < n) :
    |(A ^ n).trace| ≤ 2 ↔ |A.trace| ≤ 2 := by
  have hpow : (A ^ n).det = 1 := by rw [Matrix.det_pow, hA, one_pow]
  simp only [discriminant_iff_unit_multiplier _ hpow, discriminant_iff_unit_multiplier _ hA,
    multiplier_iff_mem_spectrum, complexify_pow, spectrum.map_pow_of_pos (complexify A) hn]
  constructor
  · rintro ⟨_, hz, w, hw, rfl⟩
    refine ⟨w, ?_, hw⟩
    rw [norm_pow, ← one_pow n] at hz
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp hz
  · rintro ⟨w, hw, hm⟩
    exact ⟨w ^ n, by rw [norm_pow, hw, one_pow], w, hm, rfl⟩

/-- The union of all real-phase Hill fibers is unchanged upon repeating the
same coefficient over an integer number of native periods. -/
theorem discriminant_nat_period_iff {q : ℝ → ℝ} (hq : Continuous q) {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic q T) (n : ℕ) (hn : 0 < n) :
    |discriminant hq (T := (n : ℝ) * T) (mul_pos (Nat.cast_pos.mpr hn) hT)
      (by simpa only [nsmul_eq_mul] using hp.nsmul n)| ≤ 2 ↔
      |discriminant hq hT hp| ≤ 2 := by
  obtain ⟨s, hs⟩ := exists_normalized_pair hq hT hp
  rw [discriminant_eq_trace _ _ _ s hs, discriminant_eq_trace _ _ _ s hs]
  have h := fundamental_nat_period s hs T hp 0 n
  rw [zero_add, hs, one_mul] at h
  rw [h]
  exact abs_trace_pow_le_two_iff _ (s.det_state_one hs T) hn

theorem abs_le_two_iff_exists_cos (d : ℝ) : |d| ≤ 2 ↔ ∃ θ : ℝ, d = 2 * Real.cos θ := by
  constructor
  · intro hd
    obtain ⟨hl, hu⟩ := abs_le.mp hd
    refine ⟨Real.arccos (d / 2), ?_⟩
    rw [Real.cos_arccos (by linarith) (by linarith)]
    ring
  · rintro ⟨θ, rfl⟩
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hc := Real.abs_cos_le_one θ
    linarith

/-- A superperiod has a phase root at exactly the energies with a native
phase root. The native and superperiod phases need not be equal. -/
theorem exists_phase_discriminant_nat_period_iff {q : ℝ → ℝ} (hq : Continuous q) {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic q T) (n : ℕ) (hn : 0 < n) :
    (∃ θ : ℝ, discriminant hq (T := (n : ℝ) * T) (mul_pos (Nat.cast_pos.mpr hn) hT)
      (by simpa only [nsmul_eq_mul] using hp.nsmul n) = 2 * Real.cos θ) ↔
    (∃ θ : ℝ, discriminant hq hT hp = 2 * Real.cos θ) := by
  simp only [← abs_le_two_iff_exists_cos, discriminant_nat_period_iff hq hT hp n hn]

/-- The Fourier multiplication operators on the same physical period differ
in operator norm by at most the uniform difference of their potentials. -/
theorem norm_fourierPotential_sub_le_of_bound {P : ℝ} [Fact (0 < P)]
    (V W : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (hW : Function.Periodic W P)
    {δ : ℝ} (hδ : ∀ x, |V x - W x| ≤ δ) :
    ‖fourierPotential (descendPotential V hV) - fourierPotential (descendPotential W hW)‖ ≤ δ := by
  have hδ₀ := (abs_nonneg _).trans (hδ 0)
  apply ContinuousLinearMap.opNorm_le_bound _ hδ₀
  intro u
  rw [ContinuousLinearMap.sub_apply, ← (circleFourier P).norm_map, map_sub,
    circleFourier_fourierPotential, circleFourier_fourierPotential, ← (circleFourier P).norm_map u]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [circlePotential_ae (descendPotential V hV) (circleFourier P u),
    circlePotential_ae (descendPotential W hW) (circleFourier P u),
    Lp.coeFn_sub (circlePotential (descendPotential V hV) (circleFourier P u))
      (circlePotential (descendPotential W hW) (circleFourier P u))] with q h₁ h₂ h₃
  change ‖(circlePotential (descendPotential V hV) (circleFourier P u) -
    circlePotential (descendPotential W hW) (circleFourier P u)) q‖ ≤ _
  rw [h₃]
  change ‖circlePotential (descendPotential V hV) (circleFourier P u) q -
    circlePotential (descendPotential W hW) (circleFourier P u) q‖ ≤ _
  rw [h₁, h₂, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  simp only [descendPotential_coe]
  exact mul_le_mul_of_nonneg_right (hδ x) (norm_nonneg _)

private theorem shiftedGraph_of_fourierEigen {a k s E : ℝ}
    {A B : FourierL2 →L[ℂ] FourierL2} {u : FourierL2}
    (hu : FourierEigen a k B E u) :
    ShiftedSchrodinger a k s A u (((E + s : ℝ) : ℂ) • u + (A - B) u) := by
  intro n
  have h := hu n
  change ((0 + modeEnergy a k n : ℝ) : ℂ) * u n + B u n = ((E : ℂ) • u) n at h
  change ((s + modeEnergy a k n : ℝ) : ℂ) * u n + A u n =
    ((((E + s : ℝ) : ℂ) • u + (A - B) u) : FourierL2) n
  simp only [zero_add, Complex.ofReal_add, lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, ContinuousLinearMap.sub_apply] at *
  linear_combination h

private theorem fourierEigen_near_residual {a k s E δ : ℝ}
    {A R : FourierL2 →L[ℂ] FourierL2} (hSym : R.IsSymmetric)
    (hR : ∀ u f, ShiftedSchrodinger a k s A u f ↔ R f = u)
    (levels : ℕ → ℝ) (B : HilbertBasis ℕ ℂ FourierL2)
    (hEig : ∀ n, FourierEigen a k A (levels n) (B n))
    {u d : FourierL2} (hu : u ≠ 0) (hδ : 0 ≤ δ)
    (hEq : ShiftedSchrodinger a k s A u (((E + s : ℝ) : ℂ) • u + d))
    (hbound : ‖d‖ ≤ δ * ‖u‖) :
    ∃ n, |levels n - E| ≤ δ := by
  let f := (((E + s : ℝ) : ℂ) • u + d : FourierL2)
  have hRf : R f = u := (hR u f).mp hEq
  have hRB (n : ℕ) : R (((levels n + s : ℝ) : ℂ) • B n) = B n := by
    apply (hR _ _).mp
    simpa only [sub_self, ContinuousLinearMap.zero_apply, add_zero] using
      (shiftedGraph_of_fourierEigen (s := s) (A := A) (hEig n))
  have hd (n : ℕ) : B.repr d n = ((levels n - E : ℝ) : ℂ) * B.repr u n := by
    have h := hSym (((levels n + s : ℝ) : ℂ) • B n) f
    change inner ℂ (R (((levels n + s : ℝ) : ℂ) • B n)) f =
      inner ℂ (((levels n + s : ℝ) : ℂ) • B n) (R f) at h
    rw [hRB, hRf, inner_smul_left, Complex.conj_ofReal, ← B.repr_apply_apply,
      ← B.repr_apply_apply] at h
    simp only [f, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub] at h ⊢
    linear_combination h
  have hterm (n : ℕ) : ‖B.repr d n‖ ^ 2 = |levels n - E| ^ 2 * ‖B.repr u n‖ ^ 2 := by
    rw [hd, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  obtain ⟨j, hj⟩ : ∃ j, B.repr u j ≠ 0 := by
    by_contra! hz
    apply hu
    apply B.repr.injective
    rw [map_zero]
    apply lp.ext
    exact funext hz
  by_contra! hfar
  have hule (n : ℕ) : δ ^ 2 * ‖B.repr u n‖ ^ 2 ≤ ‖B.repr d n‖ ^ 2 := by
    rw [hterm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hδ (hfar n).le 2) (sq_nonneg _)
  have hult : δ ^ 2 * ‖B.repr u j‖ ^ 2 < ‖B.repr d j‖ ^ 2 := by
    rw [hterm]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hfar j) hδ (by decide)) (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hj))
  have hsu : HasSum (fun n => ‖B.repr u n‖ ^ 2) (‖u‖ ^ 2) := by
    simpa only [B.repr.norm_map, ENNReal.toReal_ofNat, Real.rpow_two] using (lp.hasSum_norm (p := 2) (by norm_num) (B.repr u))
  have hsd : HasSum (fun n => ‖B.repr d n‖ ^ 2) (‖d‖ ^ 2) := by
    simpa only [B.repr.norm_map, ENNReal.toReal_ofNat, Real.rpow_two] using (lp.hasSum_norm (p := 2) (by norm_num) (B.repr d))
  have hs := Summable.tsum_lt_tsum_of_nonneg
    (fun n => mul_nonneg (sq_nonneg δ) (sq_nonneg ‖B.repr u n‖)) hule hult hsd.summable
  rw [(hsu.mul_left (δ ^ 2)).tsum_eq, hsd.tsum_eq, ← mul_pow] at hs
  exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg d) hbound 2)) hs

/-- A nonzero perturbed Fourier eigenvector forces a real eigenvalue of the
original physical fiber within the sup-norm perturbation, with the same
quasimomentum and physical period. -/
theorem exists_fourierEigen_near_of_potential_bound {P : ℝ} [Fact (0 < P)] (k : ℝ)
    (V W : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (hW : Function.Periodic W P)
    {δ E : ℝ} (hδ : ∀ x, |V x - W x| ≤ δ) {u : FourierL2} (hu : u ≠ 0)
    (hE : FourierEigen (2 * Real.pi / P) k (fourierPotential (descendPotential W hW)) E u) :
    ∃ F : ℝ, |F - E| ≤ δ ∧ ∃ v : FourierL2, v ≠ 0 ∧
      FourierEigen (2 * Real.pi / P) k (fourierPotential (descendPotential V hV)) F v := by
  let A := fourierPotential (descendPotential V hV)
  let C := fourierPotential (descendPotential W hW)
  let s := ‖A‖ + 1
  obtain ⟨R, _, levels, B, _, hp, hR, _, hB⟩ :=
    exists_physical_ordered_levels k V hV (s := s) (lt_add_one ‖A‖)
  have hpert : ‖A - C‖ ≤ δ := norm_fourierPotential_sub_le_of_bound V W hV hW hδ
  have hbound : ‖(A - C) u‖ ≤ δ * ‖u‖ := ((A - C).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hpert (norm_nonneg u))
  have hδ₀ := (abs_nonneg _).trans (hδ 0)
  obtain ⟨n, hn⟩ := fourierEigen_near_residual hp.isSymmetric hR levels B
    (fun n => (hB n).2) hu hδ₀ (shiftedGraph_of_fourierEigen hE) hbound
  exact ⟨levels n, hn, B n, norm_ne_zero_iff.mp (by rw [B.orthonormal.norm_eq_one]; norm_num),
    (hB n).2⟩

/-- Folding the union of fibers preserves the closed Hill spectrum at each energy. -/
theorem energyDiscriminant_nat_period_iff {V : ℝ → ℝ} (hV : Continuous V) {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic V T) (n : ℕ) (hn : 0 < n) (E : ℝ) :
    |energyDiscriminant hV (T := (n : ℝ) * T) (mul_pos (Nat.cast_pos.mpr hn) hT)
      (by simpa only [nsmul_eq_mul] using hp.nsmul n) E| ≤ 2 ↔
      |energyDiscriminant hV hT hp E| ≤ 2 := by
  unfold energyDiscriminant
  exact discriminant_nat_period_iff (hV.sub continuous_const) hT
    (fun x => congrArg (fun y => y - E) (hp x)) n hn

/-- A closed-band energy for a perturbed superperiodic potential lies within
the uniform perturbation bound of a closed-band energy for the native potential. -/
theorem exists_native_discriminant_near_of_superperiod_bound {T P : ℝ}
    (hT : 0 < T) (hP : 0 < P) {n : ℕ} (hn : 0 < n) (hPT : P = (n : ℝ) * T)
    (V W : ℝ →ᵇ ℝ) (hV : Function.Periodic V T) (hW : Function.Periodic W P)
    {δ E : ℝ} (hδ : ∀ x, |V x - W x| ≤ δ)
    (hroot : |energyDiscriminant W.continuous hP hW E| ≤ 2) :
    ∃ F : ℝ, |F - E| ≤ δ ∧ |energyDiscriminant V.continuous hT hV F| ≤ 2 := by
  letI : Fact (0 < P) := ⟨hP⟩
  have hVsuper : Function.Periodic V P := by
    rw [hPT]
    simpa only [nsmul_eq_mul] using hV.nsmul n
  obtain ⟨θ, hθ⟩ := (abs_le_two_iff_exists_cos _).mp hroot
  let k := θ / P
  have hPk : P * k = θ := by dsimp [k]; field_simp
  have hEqW : energyDiscriminant W.continuous hP hW E = 2 * Real.cos (P * k) := by
    rwa [hPk]
  obtain ⟨u, hu, hEu⟩ := fourierEigen_of_discriminant k W hW E hEqW
  obtain ⟨F, hdist, v, hv, hFv⟩ := exists_fourierEigen_near_of_potential_bound k V W
    hVsuper hW hδ hu hEu
  have hEqV : energyDiscriminant V.continuous hP hVsuper F = 2 * Real.cos (P * k) :=
    discriminant_of_fourierEigen k V hVsuper F v hv hFv
  have hsuper := (abs_le_two_iff_exists_cos _).mpr ⟨P * k, hEqV⟩
  refine ⟨F, hdist, ?_⟩
  subst P
  exact (energyDiscriminant_nat_period_iff V.continuous hT hV n hn F).mp hsuper

end Maxwell.Hill
