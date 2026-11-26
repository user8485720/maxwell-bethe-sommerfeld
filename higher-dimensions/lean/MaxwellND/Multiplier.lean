import MaxwellND.Operator
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Bounded multiplication on the whole-space Maxwell field

A real bounded continuous coefficient acts componentwise on the finitely many complex
Lebesgue L² classes. Its pointwise order bounds give the same quadratic-form
bounds on the field, and a uniformly positive permittivity gives the
multiplier appearing in the weak Maxwell graph. -/

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
namespace MaxwellND
variable {n : ℕ}

open MeasureTheory
open scoped BoundedContinuousFunction

private theorem mul_coeff_bound (a : Space n →ᵇ ℝ) (u : ScalarL2 n) (x : Space n) :
    ‖(a x : ℂ) * u x‖ ≤ ‖a‖ * ‖u x‖ := by
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)

private theorem mul_coeff_memLp (a : Space n →ᵇ ℝ) (u : ScalarL2 n) :
    MemLp (fun x => (a x : ℂ) * u x) 2 (volume : Measure (Space n)) :=
  (Lp.memLp u).of_le_mul
    ((Complex.continuous_ofReal.comp a.continuous).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)) (.of_forall (mul_coeff_bound a u))

private def mulScalar (a : Space n →ᵇ ℝ) (u : ScalarL2 n) : ScalarL2 n :=
  (mul_coeff_memLp a u).toLp _

private theorem mulScalar_ae (a : Space n →ᵇ ℝ) (u : ScalarL2 n) :
    ∀ᵐ x ∂(volume : Measure (Space n)), mulScalar a u x = (a x : ℂ) * u x :=
  (mul_coeff_memLp a u).coeFn_toLp

private def mulFieldLinear (a : Space n →ᵇ ℝ) : OneForm n →ₗ[ℂ] OneForm n where
  toFun u := WithLp.toLp 2 (fun i => mulScalar a (u i))
  map_add' u v := by
    apply PiLp.ext
    intro i
    apply Lp.ext
    change ∀ᵐ x ∂(volume : Measure (Space n)),
      mulScalar a (u i + v i) x = (mulScalar a (u i) + mulScalar a (v i)) x
    filter_upwards [mulScalar_ae a (u i + v i), Lp.coeFn_add (u i) (v i),
      Lp.coeFn_add (mulScalar a (u i)) (mulScalar a (v i)),
      mulScalar_ae a (u i), mulScalar_ae a (v i)] with x h hs ht hu hv
    simp only [h, hs, ht, Pi.add_apply, hu, hv, mul_add]
  map_smul' c u := by
    apply PiLp.ext
    intro i
    apply Lp.ext
    change ∀ᵐ x ∂(volume : Measure (Space n)),
      mulScalar a (c • u i) x = (c • mulScalar a (u i)) x
    filter_upwards [mulScalar_ae a (c • u i), Lp.coeFn_smul c (u i),
      Lp.coeFn_smul c (mulScalar a (u i)), mulScalar_ae a (u i)] with x h hs ht hu
    simp only [h, hs, ht, Pi.smul_apply, smul_eq_mul, hu]
    ring

private theorem mulFieldLinear_bound (a : Space n →ᵇ ℝ) (u : OneForm n) :
    ‖mulFieldLinear a u‖ ≤ ‖a‖ * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulScalar_ae a (u i)] with x hx
  change ‖mulScalar a (u i) x‖ ≤ _
  rw [hx]
  exact mul_coeff_bound a (u i) x

/-- The bounded complex-linear operator induced by a real scalar coefficient. -/
def fieldMultiplier (a : Space n →ᵇ ℝ) : OneForm n →L[ℂ] OneForm n :=
  (mulFieldLinear a).mkContinuous ‖a‖ (mulFieldLinear_bound a)

/-- Pointwise description for almost every representative value. -/
theorem fieldMultiplier_ae (a : Space n →ᵇ ℝ) (u : OneForm n) (i : Fin n) :
    ∀ᵐ x ∂(volume : Measure (Space n)), fieldMultiplier a u i x = (a x : ℂ) * u i x :=
  mulScalar_ae a (u i)

theorem fieldMultiplier_norm_le (a : Space n →ᵇ ℝ) : ‖fieldMultiplier a‖ ≤ ‖a‖ :=
  (fieldMultiplier a).opNorm_le_bound (norm_nonneg _) (mulFieldLinear_bound a)

/-- Real coefficient multiplication is self-adjoint in the complex Hilbert space. -/
theorem fieldMultiplier_isSelfAdjoint (a : Space n →ᵇ ℝ) : IsSelfAdjoint (fieldMultiplier a) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldMultiplier_ae a u i, fieldMultiplier_ae a v i] with x hu hv
  change inner ℂ (fieldMultiplier a u i x) (v i x) = inner ℂ (u i x) (fieldMultiplier a v i x)
  rw [hu, hv]
  simp [RCLike.inner_apply, mul_comm, mul_left_comm]

private theorem mulScalar_nonneg (a : Space n →ᵇ ℝ) (ha : ∀ x, 0 ≤ a x) (u : ScalarL2 n) :
    0 ≤ (inner ℂ (mulScalar a u) u).re := by
  rw [L2.inner_def]
  change 0 ≤ RCLike.re (∫ x, inner ℂ (mulScalar a u x) (u x))
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) (mulScalar a u) u)]
  apply integral_nonneg_of_ae
  filter_upwards [mulScalar_ae a u] with x hx
  rw [hx, ← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K]
  simpa [← Complex.ofReal_pow] using mul_nonneg (ha x) (sq_nonneg ‖u x‖)

/-- A nonnegative scalar coefficient defines a positive operator. -/
theorem fieldMultiplier_isPositive (a : Space n →ᵇ ℝ) (ha : ∀ x, 0 ≤ a x) :
    (fieldMultiplier a).IsPositive := by
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨fieldMultiplier_isSelfAdjoint a, fun u => ?_⟩
  change 0 ≤ (inner ℂ (fieldMultiplier a u) u).re
  rw [PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => mulScalar_nonneg a ha (u i)

theorem fieldMultiplier_sub (a b : Space n →ᵇ ℝ) :
    fieldMultiplier (a - b) = fieldMultiplier a - fieldMultiplier b := by
  ext u i : 2
  apply Lp.ext
  change ∀ᵐ x ∂(volume : Measure (Space n)), fieldMultiplier (a - b) u i x =
    (fieldMultiplier a u i - fieldMultiplier b u i) x
  filter_upwards [fieldMultiplier_ae (a - b) u i, fieldMultiplier_ae a u i,
    fieldMultiplier_ae b u i, Lp.coeFn_sub (fieldMultiplier a u i) (fieldMultiplier b u i)]
    with x hab ha hb hsub
  rw [hab, hsub, Pi.sub_apply, ha, hb, BoundedContinuousFunction.sub_apply, Complex.ofReal_sub, sub_mul]

theorem fieldMultiplier_const (m : ℝ) :
    fieldMultiplier (BoundedContinuousFunction.const (Space n) m) =
      (m : ℂ) • ContinuousLinearMap.id ℂ (OneForm n) := by
  ext u i : 2
  apply Lp.ext
  change ∀ᵐ x ∂(volume : Measure (Space n)), fieldMultiplier (.const (Space n) m) u i x =
    ((m : ℂ) • u i) x
  filter_upwards [fieldMultiplier_ae (.const (Space n) m) u i, Lp.coeFn_smul (m : ℂ) (u i)]
    with x hm hs
  rw [hm, hs]
  rfl

/-- Uniform coefficient variation controls the change in operator norm. -/
theorem fieldMultiplier_dist_le (a b : Space n →ᵇ ℝ) :
    dist (fieldMultiplier a) (fieldMultiplier b) ≤ dist a b := by
  simpa only [dist_eq_norm, ← fieldMultiplier_sub] using fieldMultiplier_norm_le (a - b)

private theorem quadraticBounds_of_positive_sub {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (A : V →L[ℂ] V) (u : V) (m M : ℝ)
    (hl : (A - (m : ℂ) • ContinuousLinearMap.id ℂ V).IsPositive)
    (hr : ((M : ℂ) • ContinuousLinearMap.id ℂ V - A).IsPositive) :
    m * ‖u‖ ^ 2 ≤ (inner ℂ (A u) u).re ∧ (inner ℂ (A u) u).re ≤ M * ‖u‖ ^ 2 := by
  have lower := (ContinuousLinearMap.isPositive_def'.mp hl).2 u
  have upper := (ContinuousLinearMap.isPositive_def'.mp hr).2 u
  change 0 ≤ (inner ℂ ((A - (m : ℂ) • ContinuousLinearMap.id ℂ V) u) u).re at lower
  change 0 ≤ (inner ℂ (((M : ℂ) • ContinuousLinearMap.id ℂ V - A) u) u).re at upper
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, inner_sub_left, inner_smul_left, Complex.conj_ofReal,
    Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at lower upper
  have hu : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [hu] at lower upper
  exact ⟨lower, upper⟩

/-- Lower and upper ellipticity bounds on the unweighted whole-space field. -/
theorem fieldMultiplier_quadratic_bounds (a : Space n →ᵇ ℝ) {m M : ℝ}
    (hlo : ∀ x, m ≤ a x) (hhi : ∀ x, a x ≤ M) (u : OneForm n) :
    m * ‖u‖ ^ 2 ≤ (inner ℂ (fieldMultiplier a u) u).re ∧
      (inner ℂ (fieldMultiplier a u) u).re ≤ M * ‖u‖ ^ 2 := by
  apply quadraticBounds_of_positive_sub (fieldMultiplier a) u m M
  · rw [← fieldMultiplier_const m, ← fieldMultiplier_sub]
    exact fieldMultiplier_isPositive _ fun x => sub_nonneg.mpr (hlo x)
  · rw [← fieldMultiplier_const M, ← fieldMultiplier_sub]
    exact fieldMultiplier_isPositive _ fun x => sub_nonneg.mpr (hhi x)

/-- The uniformly positive continuous medium has a bounded continuous reciprocal. -/
def reciprocalCoefficient (ε : Space n →ᵇ ℝ) {m : ℝ} (hm : 0 < m) (hε : ∀ x, m ≤ ε x) :
    Space n →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (ε x)⁻¹, ε.continuous.inv₀ (fun x => (hm.trans_le (hε x)).ne')⟩
    (2 * m⁻¹) (by
      intro x y
      refine BoundedContinuousFunction.dist_le_two_norm' (f := fun z => (ε z)⁻¹) ?_ x y
      intro z
      change |(ε z)⁻¹| ≤ m⁻¹
      rw [abs_of_pos (inv_pos.mpr (hm.trans_le (hε z)))]
      exact inv_anti₀ hm (hε z))

@[simp] theorem reciprocalCoefficient_apply (ε : Space n →ᵇ ℝ) {m : ℝ} (hm : 0 < m)
    (hε : ∀ x, m ≤ ε x) (x : Space n) : reciprocalCoefficient ε hm hε x = (ε x)⁻¹ := rfl

/-- The graph's almost-everywhere multiplication relation singles out the bounded operator. -/
theorem inversePermittivity_iff_fieldMultiplier (ε : Space n → ℝ) (a : Space n →ᵇ ℝ)
    (ha : ∀ x, a x = (ε x)⁻¹) (u q : OneForm n) :
    InversePermittivity ε u q ↔ q = fieldMultiplier a u := by
  have h : InversePermittivity ε u (fieldMultiplier a u) := by
    intro i
    filter_upwards [fieldMultiplier_ae a u i] with x hx
    simpa [ha x] using hx
  exact ⟨fun hq => hq.unique h, fun e => e ▸ h⟩

theorem inversePermittivity_iff_reciprocal (ε : Space n →ᵇ ℝ) {m : ℝ} (hm : 0 < m)
    (hε : ∀ x, m ≤ ε x) (u q : OneForm n) :
    InversePermittivity ε u q ↔ q = fieldMultiplier (reciprocalCoefficient ε hm hε) u :=
  inversePermittivity_iff_fieldMultiplier ε _ (fun _ => rfl) u q

private theorem inv_material_norm_le {ε : Space n → ℝ} {m : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (x : Space n) : ‖((ε x : ℂ))⁻¹‖ ≤ m⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hm.trans_le (hε x))]
  exact inv_anti₀ hm (hε x)

/-- A measurable, uniformly positive material defines a multiplier on every `L²` field. -/
theorem exists_inversePermittivity {ε : Space n → ℝ} {m : ℝ}
    (hε : Measurable ε) (hm : 0 < m) (hmε : ∀ x, m ≤ ε x) (c : OneForm n) :
    ∃! q : OneForm n, InversePermittivity ε c q := by
  let g (i : Fin n) (x : Space n) : ℂ := ((ε x : ℂ))⁻¹ * c i x
  have hmem (i : Fin n) : MemLp (g i) 2 volume := by
    refine (Lp.memLp (c i)).of_le_mul (c := m⁻¹) ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp hε).inv.aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (c i))
    · apply Filter.Eventually.of_forall
      intro x
      simpa only [g, norm_mul] using mul_le_mul_of_nonneg_right (inv_material_norm_le hm hmε x) (norm_nonneg (c i x))
  let q : OneForm n := WithLp.toLp 2 (fun i => (hmem i).toLp (g i))
  have hq : InversePermittivity ε c q := fun i => (hmem i).coeFn_toLp
  exact ⟨q, hq, fun r hr => hr.unique hq⟩

/-- The reciprocal-permittivity multiplier has Hilbert-space norm at most `1/m`. -/
theorem InversePermittivity.norm_le {ε : Space n → ℝ} {m : ℝ} {c q : OneForm n}
    (h : InversePermittivity ε c q) (hm : 0 < m) (hmε : ∀ x, m ≤ ε x) : ‖q‖ ≤ m⁻¹ * ‖c‖ := by
  have hb (i : Fin n) : ‖q i‖ ≤ m⁻¹ * ‖c i‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [h i] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (inv_material_norm_le hm hmε x) (norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hb i)

/-- With two-sided material bounds, reciprocal multiplication is coercive with
constant `M⁻¹` and bounded above in the quadratic form by `m⁻¹`. -/
theorem reciprocal_quadratic_bounds (ε : Space n →ᵇ ℝ) {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ x, m ≤ ε x) (hhi : ∀ x, ε x ≤ M) (u : OneForm n) :
    M⁻¹ * ‖u‖ ^ 2 ≤ (inner ℂ (fieldMultiplier (reciprocalCoefficient ε hm hlo) u) u).re ∧
      (inner ℂ (fieldMultiplier (reciprocalCoefficient ε hm hlo) u) u).re ≤ m⁻¹ * ‖u‖ ^ 2 :=
  fieldMultiplier_quadratic_bounds _ (fun x => inv_anti₀ (hm.trans_le (hlo x)) (hhi x))
    (fun x => inv_anti₀ hm (hlo x)) u

/-- The inverse-permittivity operator has norm at most the reciprocal lower bound. -/
theorem reciprocal_multiplier_norm_le (ε : Space n →ᵇ ℝ) {m : ℝ} (hm : 0 < m)
    (hε : ∀ x, m ≤ ε x) : ‖fieldMultiplier (reciprocalCoefficient ε hm hε)‖ ≤ m⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le)
  intro u
  exact ((inversePermittivity_iff_reciprocal ε hm hε u _).mpr rfl).norm_le hm hε

/-- Uniform change in permittivity gives an explicit perturbation bound in
the operator norm on whole-space fields. -/
theorem reciprocal_multiplier_dist_le (ε δ : Space n →ᵇ ℝ) {m : ℝ} (hm : 0 < m)
    (hε : ∀ x, m ≤ ε x) (hδ : ∀ x, m ≤ δ x) :
    dist (fieldMultiplier (reciprocalCoefficient ε hm hε))
      (fieldMultiplier (reciprocalCoefficient δ hm hδ)) ≤ m⁻¹ ^ 2 * dist ε δ := by
  refine (fieldMultiplier_dist_le _ _).trans (BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr ?_)
  intro x
  have hp := hm.trans_le (hε x)
  have hq := hm.trans_le (hδ x)
  rw [reciprocalCoefficient_apply, reciprocalCoefficient_apply, Real.dist_eq, inv_sub_inv' hp.ne' hq.ne',
    abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hp), abs_of_pos (inv_pos.mpr hq)]
  have hd : |δ x - ε x| ≤ dist ε δ := by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist x
  calc
    (ε x)⁻¹ * |δ x - ε x| * (δ x)⁻¹ ≤ (m⁻¹ * dist ε δ) * m⁻¹ :=
      mul_le_mul (mul_le_mul (inv_anti₀ hm (hε x)) hd (abs_nonneg _) (inv_nonneg.mpr hm.le))
        (inv_anti₀ hm (hδ x)) (inv_nonneg.mpr hq.le) (mul_nonneg (inv_nonneg.mpr hm.le) dist_nonneg)
    _ = m⁻¹ ^ 2 * dist ε δ := by ring

end MaxwellND
