import Maxwell.Coercive
import Maxwell.Limit
import Maxwell.Resolvent

/-! # Stability of the whole-space Maxwell resolvent

The distributional graph and Green's identity give a norm estimate on the
difference of the inverses at `-1`. This compares the actual whole-space
operators using their common curl graph and uniform material bounds.
-/

noncomputable section
namespace Maxwell

open Set
open scoped BoundedContinuousFunction InnerProductSpace

private theorem curl_norm_le_of_shiftedGraph_neg_one (ε : Space →ᵇ ℝ) {m M : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (hM : 0 < M) (hup : ∀ x, ε x ≤ M)
    {u f : Solenoidal} (h : ShiftedGraph ε (-1) u f) (c : Field) (hc : WeakCurl u.val c) :
    ‖c‖ ≤ Real.sqrt M * ‖f‖ := by
  obtain ⟨d, hd, hb⟩ := magneticGraph_quadratic_lower_bound ε hm hε hup h
  rw [← hc.unique hd] at hb
  have hu : ‖u‖ ≤ ‖f‖ := by
    simpa only [inv_one, one_mul] using shiftedGraph_neg_norm_le ε hm hε zero_lt_one h
  have hmass : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, inner_add_right,
    inner_neg_right, Complex.add_re, Complex.neg_re, hmass] at hb
  have hquad : M⁻¹ * ‖c‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    calc
      M⁻¹ * ‖c‖ ^ 2 ≤ (inner ℂ u f).re := hb.trans (by linarith [sq_nonneg ‖u‖])
      _ ≤ ‖u‖ * ‖f‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖f‖ ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hu (norm_nonneg f)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rwa [mul_pow, Real.sq_sqrt hM.le, ← inv_mul_le_iff₀ hM]

/-- Uniform ellipticity gives a quantitative difference bound on the genuine
bounded inverses at `-1`. -/
theorem resolvent_neg_one_dist_le (ε δ : Space →ᵇ ℝ) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hε : ∀ x, m ≤ ε x) (hδ : ∀ x, m ≤ δ x)
    (hMε : ∀ x, ε x ≤ M) (hMδ : ∀ x, δ x ≤ M)
    (R S : Solenoidal →L[ℂ] Solenoidal) (hpos : R.IsPositive)
    (hR : ∀ u f, ShiftedGraph ε (-1) u f ↔ R f = u)
    (hS : ∀ u f, ShiftedGraph δ (-1) u f ↔ S f = u) :
    dist R S ≤ M * m⁻¹ ^ 2 * dist ε δ := by
  let A := fieldMultiplier (reciprocalCoefficient ε hm hε)
  let B := fieldMultiplier (reciprocalCoefficient δ hm hδ)
  have hAB : ‖B - A‖ ≤ m⁻¹ ^ 2 * dist ε δ := by
    rw [← dist_eq_norm, dist_comm B A]
    exact reciprocal_multiplier_dist_le ε δ hm hε hδ
  have hbilinear (f g : Solenoidal) :
      ‖inner ℂ g ((R - S) f)‖ ≤ (M * m⁻¹ ^ 2 * dist ε δ) * ‖f‖ * ‖g‖ := by
    have hf : ShiftedGraph δ (-1) (S f) f := (hS _ _).2 rfl
    have hg : ShiftedGraph ε (-1) (R g) g := (hR _ _).2 rfl
    obtain ⟨c, q, hc, hq, ec⟩ := MagneticGraph.form_identity hf
    obtain ⟨d, r, hd, hr, ed⟩ := MagneticGraph.form_identity hg
    obtain rfl : q = B c := (inversePermittivity_iff_reciprocal δ hm hδ _ _).1 hq
    obtain rfl : r = A d := (inversePermittivity_iff_reciprocal ε hm hε _ _).1 hr
    have hc_bound := curl_norm_le_of_shiftedGraph_neg_one δ hm hδ hM hMδ hf c hc
    have hd_bound := curl_norm_le_of_shiftedGraph_neg_one ε hm hε hM hMε hg d hd
    have e₁ : inner ℂ d (B c) = inner ℂ (R g) (f - S f) := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_eq_add_neg] using
        ec (hcurlOfWeakCurl hd)
    have e₂ : inner ℂ c (A d) = inner ℂ (S f) (g - R g) := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_eq_add_neg] using
        ed (hcurlOfWeakCurl hc)
    have e₂' : inner ℂ d (A c) = inner ℂ (g - R g) (S f) := by
      calc
        inner ℂ d (A c) = inner ℂ (A d) c :=
          ((fieldMultiplier_isSelfAdjoint (reciprocalCoefficient ε hm hε)).isSymmetric d c).symm
        _ = _ := by
          simpa only [← starRingEnd_apply, inner_conj_symm] using congrArg star e₂
    have e : inner ℂ g ((R - S) f) = inner ℂ d ((B - A) c) := by
      simp only [ContinuousLinearMap.sub_apply, inner_sub_right, e₁, e₂', inner_sub_left]
      have hsym : inner ℂ (R g) f = inner ℂ g (R f) := hpos.isSymmetric g f
      rw [← hsym]
      abel
    rw [e]
    have hd₀ : 0 ≤ m⁻¹ ^ 2 * dist ε δ := mul_nonneg (sq_nonneg _) dist_nonneg
    calc
      ‖inner ℂ d ((B - A) c)‖ ≤ ‖d‖ * ‖(B - A) c‖ := norm_inner_le_norm _ _
      _ ≤ (Real.sqrt M * ‖g‖) * ((m⁻¹ ^ 2 * dist ε δ) * (Real.sqrt M * ‖f‖)) := by
        refine mul_le_mul hd_bound ((ContinuousLinearMap.le_opNorm (B - A) c).trans ?_)
          (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        exact mul_le_mul hAB hc_bound (norm_nonneg _) hd₀
      _ = (M * m⁻¹ ^ 2 * dist ε δ) * ‖f‖ * ‖g‖ := by
        rw [show (Real.sqrt M * ‖g‖) * (m⁻¹ ^ 2 * dist ε δ * (Real.sqrt M * ‖f‖)) =
          (Real.sqrt M) ^ 2 * m⁻¹ ^ 2 * dist ε δ * ‖f‖ * ‖g‖ by ring, Real.sq_sqrt hM.le]
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  by_cases hf : (R - S) f = 0
  · rw [hf, norm_zero]
    positivity
  have h := hbilinear f ((R - S) f)
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hf)

private theorem continuous_neg_one_resolvent {G : Type*} (shift : G → Space → Space)
    (elliptic : ∀ a : PositivePeriodicCoefficient shift, ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ a.val x)
    (R : PositivePeriodicCoefficient shift → Solenoidal →L[ℂ] Solenoidal)
    (hpos : ∀ a, (R a).IsPositive)
    (hR : ∀ a u f, ShiftedGraph a.val (-1) u f ↔ R a f = u) : Continuous R := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [Metric.continuousAt_iff]
  intro η hη
  obtain ⟨m, hm, ha⟩ := elliptic a
  let k := m / 2
  let M := ‖a.val‖ + 1
  let C := M * k⁻¹ ^ 2
  have hk : 0 < k := half_pos hm
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min (min k 1) (η / C), lt_min (lt_min hk zero_lt_one) (div_pos hη hC), fun b hb => ?_⟩
  rw [dist_comm b a] at hb
  obtain ⟨hnear, hηC⟩ := lt_min_iff.mp hb
  obtain ⟨hknear, honear⟩ := lt_min_iff.mp hnear
  have hpoint (x : Space) : |a.val x - b.val x| ≤ dist a b := by
    simpa only [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := a.val) (g := b.val) x
  have hupper_a (x : Space) : a.val x ≤ ‖a.val‖ :=
    (le_abs_self _).trans (a.val.norm_coe_le_norm x)
  have hlow_b (x : Space) : k ≤ b.val x := by
    have e := (abs_lt.mp ((hpoint x).trans_lt hknear)).2
    dsimp [k] at e ⊢
    linarith [ha x]
  have hup_b (x : Space) : b.val x ≤ M := by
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

/-- The actual real spectrum is jointly closed in the uniformly topologized
material and the energy, on any coefficient class with a positive lower bound
for each material. Combined with compactness, this supplies gap retention. -/
theorem isClosed_spectrum_graph_of_uniform_ellipticity {G : Type*} (shift : G → Space → Space)
    (elliptic : ∀ a : PositivePeriodicCoefficient shift, ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ a.val x) :
    IsClosed {p : PositivePeriodicCoefficient shift × ℝ | p.2 ∈ RealSpectrum p.1.val} := by
  have hex (a : PositivePeriodicCoefficient shift) :
      ∃ R : Solenoidal →L[ℂ] Solenoidal, R.IsPositive ∧
        (∀ u f, ShiftedGraph a.val (-1) u f ↔ R f = u) := by
    obtain ⟨m, hm, ha⟩ := elliptic a
    exact exists_positive_resolvent_neg_one a.val hm ha
  choose R hpos hR using hex
  have hRcont := continuous_neg_one_resolvent shift elliptic R hpos hR
  let F (p : PositivePeriodicCoefficient shift × ℝ) : Solenoidal →L[ℂ] Solenoidal :=
    1 - ((p.2 - (-1) : ℝ) : ℂ) • R p.1
  have hF : Continuous F := continuous_const.sub
    ((Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)).smul
      (hRcont.comp continuous_fst))
  have hset : {p : PositivePeriodicCoefficient shift × ℝ | p.2 ∈ RealSpectrum p.1.val} =
      (F ⁻¹' {A | IsUnit A})ᶜ := by
    ext p
    exact not_congr (realResolvent_iff_unit_shift p.1.val (-1) p.2 (R p.1) (hR p.1))
  rw [hset]
  exact (Units.isOpen.preimage hF).isClosed_compl

end Maxwell
