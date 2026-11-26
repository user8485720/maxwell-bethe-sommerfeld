import MaxwellND.Coercive
import MaxwellND.Resolvent

/-! # Uniform material stability of the whole-space Maxwell spectrum -/

noncomputable section

namespace MaxwellND

open Set
open scoped BoundedContinuousFunction InnerProductSpace

variable {n : ℕ}

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

private theorem codifferential_bound (ε : Space n →ᵇ ℝ) {m M : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (hM : 0 < M) (hup : ∀ x, ε x ≤ M)
    {u f : ClosedTwoForm n} (h : ShiftedGraph ε (-1) u f)
    (c : OneForm n) (hc : WeakCodifferential u.val c) :
    ‖c‖ ≤ Real.sqrt M * ‖f‖ := by
  let T := fieldMultiplier (reciprocalCoefficient ε hm hε)
  have hT (c : OneForm n) : M⁻¹ * ‖c‖^2 ≤ (inner ℂ c (T c)).re := by
    have hsym : inner ℂ (T c) c = inner ℂ c (T c) :=
      (fieldMultiplier_isSelfAdjoint (reciprocalCoefficient ε hm hε)).isSymmetric c c
    rw [← hsym]
    exact (reciprocal_quadratic_bounds ε hm hε hup c).1
  have hpos (c : OneForm n) : 0 ≤ (inner ℂ c (T c)).re :=
    (mul_nonneg (inv_nonneg.mpr hM.le) (sq_nonneg _)).trans (hT c)
  obtain ⟨d, hd, hb⟩ := magneticGraph_quadratic_lower_bound_of_multiplier
    T (inversePermittivity_iff_reciprocal ε hm hε) hT h
  rw [← hc.unique hd] at hb
  have hu : ‖u‖ ≤ ‖f‖ := by
    simpa only [inv_one, one_mul] using shiftedGraph_neg_norm_le_of_multiplier
      T (inversePermittivity_iff_reciprocal ε hm hε) hpos zero_lt_one h
  have hmass : (inner ℂ u u).re = ‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, hmass] at hb
  have hquad : M⁻¹ * ‖c‖^2 ≤ ‖f‖^2 := by
    calc
      M⁻¹ * ‖c‖^2 ≤ (inner ℂ u f).re := by
        linarith only [hb, sq_nonneg ‖u‖, mul_nonneg (inv_nonneg.mpr hM.le) (sq_nonneg ‖c‖)]
      _ ≤ ‖u‖ * ‖f‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖f‖^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hu (norm_nonneg f)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rwa [mul_pow, Real.sq_sqrt hM.le, ← inv_mul_le_iff₀ hM]

/-- Uniform perturbations control the norm of the difference of the physical
magnetic inverses at `-1`. The factor two uses the ordered-pair two-form norm. -/
theorem resolvent_neg_one_dist_le (ε δ : Space n →ᵇ ℝ) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hε : ∀ x, m ≤ ε x) (hδ : ∀ x, m ≤ δ x)
    (hMε : ∀ x, ε x ≤ M) (hMδ : ∀ x, δ x ≤ M)
    (R S : ClosedTwoForm n →L[ℂ] ClosedTwoForm n) (hpos : R.IsPositive)
    (hR : ∀ u f, ShiftedGraph ε (-1) u f ↔ R f = u)
    (hS : ∀ u f, ShiftedGraph δ (-1) u f ↔ S f = u) :
    dist R S ≤ 2 * M * m⁻¹^2 * dist ε δ := by
  let A := fieldMultiplier (reciprocalCoefficient ε hm hε)
  let B := fieldMultiplier (reciprocalCoefficient δ hm hδ)
  have hAB : ‖B - A‖ ≤ m⁻¹^2 * dist ε δ := by
    rw [← dist_eq_norm, dist_comm B A]
    exact reciprocal_multiplier_dist_le ε δ hm hε hδ
  have hbilinear (f g : ClosedTwoForm n) :
      ‖inner ℂ g ((R - S) f)‖ ≤ (2*M*m⁻¹^2*dist ε δ) * ‖f‖ * ‖g‖ := by
    have hf : ShiftedGraph δ (-1) (S f) f := (hS _ _).2 rfl
    have hg : ShiftedGraph ε (-1) (R g) g := (hR _ _).2 rfl
    have hf' := hf
    have hg' := hg
    obtain ⟨c, q, hc, hq, ec⟩ := hf'
    obtain ⟨d, r, hd, hr, ed⟩ := hg'
    obtain rfl : q = B c := (inversePermittivity_iff_reciprocal δ hm hδ _ _).1 hq
    obtain rfl : r = A d := (inversePermittivity_iff_reciprocal ε hm hε _ _).1 hr
    have hc_bound := codifferential_bound δ hm hδ hM hMδ hf c hc
    have hd_bound := codifferential_bound ε hm hε hM hMε hg d hd
    have e₁ : 2 * inner ℂ d (B c) = inner ℂ (R g) (f - S f) := by
      have e := (weakExterior_green ec hd ((mem_closedTwoFormSpace_iff _).1 (R g).property).1).symm
      change 2 * inner ℂ d (B c) = inner ℂ (R g) (f + (((-1 : ℝ) : ℂ)) • S f) at e
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_eq_add_neg] using e
    have e₂ : 2 * inner ℂ c (A d) = inner ℂ (S f) (g - R g) := by
      have e := (weakExterior_green ed hc ((mem_closedTwoFormSpace_iff _).1 (S f).property).1).symm
      change 2 * inner ℂ c (A d) = inner ℂ (S f) (g + (((-1 : ℝ) : ℂ)) • R g) at e
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_eq_add_neg] using e
    have e₂' : 2 * inner ℂ d (A c) = inner ℂ (g - R g) (S f) := by
      have hsym : inner ℂ (A d) c = inner ℂ d (A c) :=
        (fieldMultiplier_isSelfAdjoint (reciprocalCoefficient ε hm hε)).isSymmetric d c
      rw [← hsym]
      simpa only [map_mul, map_ofNat, ← starRingEnd_apply, inner_conj_symm] using
        congrArg (starRingEnd ℂ) e₂
    have e : inner ℂ g ((R - S) f) = 2 * inner ℂ d ((B - A) c) := by
      simp only [ContinuousLinearMap.sub_apply, inner_sub_right, mul_sub, e₁, e₂', inner_sub_left]
      have hsym : inner ℂ (R g) f = inner ℂ g (R f) := hpos.isSymmetric g f
      rw [← hsym]
      abel
    rw [e, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hnonneg : 0 ≤ m⁻¹^2 * dist ε δ := mul_nonneg (sq_nonneg _) dist_nonneg
    calc
      _ ≤ 2 * (‖d‖ * ‖(B-A) c‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * ((Real.sqrt M * ‖g‖) * ((m⁻¹^2 * dist ε δ) * (Real.sqrt M * ‖f‖))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine mul_le_mul hd_bound ((ContinuousLinearMap.le_opNorm (B-A) c).trans ?_)
          (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        exact mul_le_mul hAB hc_bound (norm_nonneg _) hnonneg
      _ = _ := by
        rw [show 2 * ((Real.sqrt M * ‖g‖) * (m⁻¹^2 * dist ε δ * (Real.sqrt M * ‖f‖))) =
          2 * (Real.sqrt M)^2 * m⁻¹^2 * dist ε δ * ‖f‖ * ‖g‖ by ring, Real.sq_sqrt hM.le]
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  by_cases hf : (R-S) f = 0
  · rw [hf, norm_zero]
    positivity
  have h := hbilinear f ((R-S) f)
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hf)

/-- Uniformly positive bounded continuous dielectrics with the inherited
uniform topology. The lower bound may vary with the material. -/
abbrev UniformlyEllipticCoefficient (n : ℕ) :=
  {a : Space n →ᵇ ℝ // ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ a x}

private theorem continuous_neg_one_resolvent
    (R : UniformlyEllipticCoefficient n → ClosedTwoForm n →L[ℂ] ClosedTwoForm n)
    (hpos : ∀ a, (R a).IsPositive)
    (hR : ∀ a u f, ShiftedGraph a.val (-1) u f ↔ R a f = u) :
    Continuous R := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [Metric.continuousAt_iff]
  intro η hη
  obtain ⟨m, hm, ha⟩ := a.property
  let k := m/2
  let M := ‖a.val‖ + 1
  let C := 2*M*k⁻¹^2
  have hk : 0 < k := half_pos hm
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min (min k 1) (η/C), lt_min (lt_min hk zero_lt_one) (div_pos hη hC), fun b hb => ?_⟩
  rw [dist_comm b a] at hb
  obtain ⟨hnear, hηC⟩ := lt_min_iff.mp hb
  obtain ⟨hknear, honear⟩ := lt_min_iff.mp hnear
  have hpoint (x : Space n) : |a.val x - b.val x| ≤ dist a b := by
    simpa only [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := a.val) (g := b.val) x
  have hupper_a (x : Space n) : a.val x ≤ ‖a.val‖ :=
    (le_abs_self _).trans (a.val.norm_coe_le_norm x)
  have hlow_b (x : Space n) : k ≤ b.val x := by
    have e := (abs_lt.mp ((hpoint x).trans_lt hknear)).2
    dsimp [k] at e ⊢
    linarith [ha x]
  have hup_b (x : Space n) : b.val x ≤ M := by
    have e := (abs_lt.mp ((hpoint x).trans_lt honear)).1
    dsimp [M]
    linarith [hupper_a x]
  rw [dist_comm (R b) (R a)]
  apply (resolvent_neg_one_dist_le a.val b.val hk hM
    (fun x => (half_le_self hm.le).trans (ha x)) hlow_b
    (fun x => (hupper_a x).trans (by dsimp [M]; linarith)) hup_b
    (R a) (R b) (hpos a) (hR a) (hR b)).trans_lt
  change C * dist a b < η
  rw [mul_comm]
  exact (lt_div_iff₀ hC).mp hηC

/-- The graph of the physical real spectrum is closed jointly in the
dielectric's uniform norm topology and the real energy. -/
theorem isClosed_spectrum_graph_of_uniform_ellipticity :
    IsClosed {p : UniformlyEllipticCoefficient n × ℝ | p.2 ∈ RealSpectrum p.1.val} := by
  have hex (a : UniformlyEllipticCoefficient n) :
      ∃ R : ClosedTwoForm n →L[ℂ] ClosedTwoForm n, R.IsPositive ∧
        (∀ u f, ShiftedGraph a.val (-1) u f ↔ R f = u) := by
    obtain ⟨m, hm, ha⟩ := a.property
    exact exists_positive_resolvent_neg_one a.val hm ha
  let R (a : UniformlyEllipticCoefficient n) : ClosedTwoForm n →L[ℂ] ClosedTwoForm n :=
    Classical.choose (hex a)
  have hpos (a : UniformlyEllipticCoefficient n) : (R a).IsPositive :=
    (Classical.choose_spec (hex a)).1
  have hR (a : UniformlyEllipticCoefficient n) (u f : ClosedTwoForm n) :
      ShiftedGraph a.val (-1) u f ↔ R a f = u := (Classical.choose_spec (hex a)).2 u f
  have hc : Continuous R := continuous_neg_one_resolvent R hpos hR
  exact isClosed_spectral_graph_of_continuous_inverse (fun a : UniformlyEllipticCoefficient n => a.val)
    (-1) R hR hc

/-- A family continuous in the uniform material norm inherits the
closed spectrum graph, with a positive lower bound at each parameter. -/
theorem isClosed_spectrum_graph_of_continuous_material {X : Type*} [TopologicalSpace X]
    (a : X → Space n →ᵇ ℝ) (ha : Continuous a)
    (hell : ∀ y, ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ a y x) :
    IsClosed {p : X × ℝ | p.2 ∈ RealSpectrum (a p.1)} := by
  let A (x : X) : UniformlyEllipticCoefficient n := ⟨a x, hell x⟩
  have hA : Continuous A := ha.subtype_mk hell
  exact (isClosed_spectrum_graph_of_uniform_ellipticity (n := n)).preimage
    ((hA.comp continuous_fst).prodMk continuous_snd)

end MaxwellND
