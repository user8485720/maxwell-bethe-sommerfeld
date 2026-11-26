import Maxwell.Fiber
import Maxwell.HillExistence
import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The shifted Fourier inverse of a one-dimensional Schrödinger fiber -/

noncomputable section
namespace Maxwell.Hill

open Set MeasureTheory
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

abbrev FourierL2 := lp (fun _ : ℤ => ℂ) 2

private theorem fourier_norm_sq_sum (u : FourierL2) :
    HasSum (fun n => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

private theorem fourier_norm_le_of_modes {u v : FourierL2} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ‖u n‖ ≤ C * ‖v n‖) : ‖u‖ ≤ C * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow]
  apply hasSum_le _ (fourier_norm_sq_sum u) ((fourier_norm_sq_sum v).mul_left (C ^ 2))
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h n) 2

private def diagonalFourier (w : ℤ → ℝ) {C : ℝ} (hw : ∀ n, |w n| ≤ C) :
    FourierL2 →L[ℂ] FourierL2 := by
  let D : FourierL2 →ₗ[ℂ] FourierL2 :=
    { toFun := fun u => ⟨fun n => (w n : ℂ) • u n, by
        apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _
          ((fourier_norm_sq_sum u).summable.mul_left (C ^ 2))
        intro n
        rw [← mul_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs] using
          mul_le_mul_of_nonneg_right (hw n) (norm_nonneg (u n))⟩
      map_add' := fun _ _ => lp.ext (funext fun _ => smul_add _ _ _)
      map_smul' := fun c u => lp.ext (funext fun n => smul_comm (w n : ℂ) c (u n)) }
  apply D.mkContinuous C
  intro u
  apply fourier_norm_le_of_modes ((abs_nonneg _).trans (hw 0))
  intro n
  change ‖(w n : ℂ) • u n‖ ≤ C * ‖u n‖
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right (hw n) (norm_nonneg (u n))

@[simp] private theorem diagonalFourier_apply (w : ℤ → ℝ) {C : ℝ} (hw : ∀ n, |w n| ≤ C)
    (u : FourierL2) (n : ℤ) :
    diagonalFourier w hw u n = (w n : ℂ) * u n := rfl

private theorem norm_diagonalFourier_le (w : ℤ → ℝ) {C : ℝ} (hw : ∀ n, |w n| ≤ C) :
    ‖diagonalFourier w hw‖ ≤ C :=
  (diagonalFourier w hw).opNorm_le_bound ((abs_nonneg _).trans (hw 0)) (fun u =>
    fourier_norm_le_of_modes ((abs_nonneg _).trans (hw 0)) fun n => by
      rw [diagonalFourier_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _))

private def evaluateFourier (n : ℤ) : FourierL2 →L[ℂ] ℂ :=
  ({ toFun := fun u => u n
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : FourierL2 →ₗ[ℂ] ℂ).mkContinuous 1
    (fun u => by simpa using lp.norm_apply_le_norm (by norm_num) u n)

private def truncateFourier (s : Finset ℤ) : FourierL2 →L[ℂ] FourierL2 :=
  ∑ n ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 n).comp (evaluateFourier n)

private theorem truncateFourier_apply (s : Finset ℤ) (u : FourierL2) (n : ℤ) :
    truncateFourier s u n = if n ∈ s then u n else 0 := by
  classical
  simp only [truncateFourier, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, lp.coeFn_sum, Finset.sum_apply, lp.single_apply]
  change (∑ i ∈ s, Pi.single i (u i) n) = _
  by_cases hn : n ∈ s
  · rw [if_pos hn, Finset.sum_eq_single_of_mem n hn]
    · simp
    · intro i _ hi
      exact Pi.single_eq_of_ne (Ne.symm hi) _
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro i hi
    exact Pi.single_eq_of_ne (show n ≠ i from fun h => hn (h.symm ▸ hi)) _

private theorem compact_truncateFourier (s : Finset ℤ) : IsCompactOperator (truncateFourier s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [truncateFourier] using (isCompactOperator_zero (M₁ := FourierL2) (M₂ := FourierL2))
  | insert n s hn ih =>
    let J := lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 n
    have hJ : IsCompactOperator J :=
      (isCompactOperator_iff_image_closedBall_subset_compact J.toLinearMap zero_lt_one).2
        ⟨_, (isCompact_closedBall (0 : ℂ) 1).image J.continuous, Subset.rfl⟩
    unfold truncateFourier
    rw [Finset.sum_insert hn]
    exact (hJ.comp_clm _).add ih

private theorem compact_diagonalFourier (w : ℤ → ℝ) {C : ℝ} (hw : ∀ n, |w n| ≤ C)
    (hdecay : ∀ δ > 0, ∃ s : Finset ℤ, ∀ n ∉ s, |w n| ≤ δ) :
    IsCompactOperator (diagonalFourier w hw) := by
  apply (isClosed_setOf_isCompactOperator (σ₁₂ := RingHom.id ℂ)).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s, hs⟩ := hdecay (ε / 2) (by positivity)
  refine ⟨(truncateFourier s).comp (diagonalFourier w hw), (compact_truncateFourier s).comp_clm _, ?_⟩
  rw [dist_eq_norm]
  have hb : ‖diagonalFourier w hw - (truncateFourier s).comp (diagonalFourier w hw)‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply fourier_norm_le_of_modes (by positivity)
    intro n
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      lp.coeFn_sub, Pi.sub_apply, truncateFourier_apply, diagonalFourier_apply]
    by_cases hn : n ∈ s
    · simp [hn, mul_nonneg (by positivity : 0 ≤ ε / 2) (norm_nonneg _)]
    · simp only [if_neg hn, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hs n hn) (norm_nonneg _)
  exact hb.trans_lt (by linarith)

/-- Kinetic energy of a mode with reciprocal spacing a and momentum shift k. -/
def modeEnergy (a k : ℝ) (n : ℤ) : ℝ := (a * (n : ℝ) + k) ^ 2

private theorem finite_modeEnergy_sublevel {a : ℝ} (ha : 0 < a) (k R : ℝ) :
    {n | modeEnergy a k n ≤ R}.Finite := by
  let j (n : ℤ) : Fiber.Lattice := Pi.single 0 n
  let K : Fiber.Wave := Pi.single 0 k
  have hj : Function.Injective j := fun x y h => by
    simpa only [j, Pi.single_eq_same] using congrFun h 0
  have he (n : ℤ) : Fiber.energy (Fiber.wave a K (j n)) = modeEnergy a k n := by
    simp [Fiber.energy, Fiber.wave, j, K, modeEnergy, Fin.sum_univ_three, Pi.single_apply]
  have hf := (Fiber.finite_energy_sublevel ha K R).preimage hj.injOn
  simpa only [Set.preimage_setOf_eq, he] using hf

private def freeWeight (a k s : ℝ) (n : ℤ) : ℝ := (s + modeEnergy a k n)⁻¹

private theorem freeWeight_le (a k : ℝ) {s : ℝ} (hs : 0 < s) (n : ℤ) :
    |freeWeight a k s n| ≤ s⁻¹ := by
  have he : s ≤ s + modeEnergy a k n := le_add_of_nonneg_right (sq_nonneg _)
  rw [freeWeight, abs_of_pos (inv_pos.mpr (hs.trans_le he))]
  exact inv_anti₀ hs he

private def freeInverse (a k : ℝ) {s : ℝ} (hs : 0 < s) : FourierL2 →L[ℂ] FourierL2 :=
  diagonalFourier (freeWeight a k s) (freeWeight_le a k hs)

private theorem compact_freeInverse {a : ℝ} (ha : 0 < a) (k : ℝ) {s : ℝ} (hs : 0 < s) :
    IsCompactOperator (freeInverse a k hs) := by
  apply compact_diagonalFourier
  intro δ hδ
  let S := finite_modeEnergy_sublevel ha k δ⁻¹
  refine ⟨S.toFinset, fun n hn => ?_⟩
  have hlt : δ⁻¹ < modeEnergy a k n :=
    lt_of_not_ge (fun h => hn (Set.Finite.mem_toFinset S |>.mpr h))
  have hd : δ⁻¹ ≤ s + modeEnergy a k n := by linarith
  rw [freeWeight, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (inv_pos.mpr hδ) hd))]
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ) hd

/-- Fourier graph of the shifted Schrödinger operator. The right-hand side
is square summable, which enforces the maximal kinetic operator domain. -/
def ShiftedSchrodinger (a k s : ℝ) (W : FourierL2 →L[ℂ] FourierL2)
    (u f : FourierL2) : Prop :=
  ∀ n, ((s + modeEnergy a k n : ℝ) : ℂ) * u n + W u n = f n

private theorem shiftedSchrodinger_iff_freeInverse (a k : ℝ) {s : ℝ} (hs : 0 < s)
    (W : FourierL2 →L[ℂ] FourierL2) (u f : FourierL2) :
    ShiftedSchrodinger a k s W u f ↔ (1 + freeInverse a k hs * W) u = freeInverse a k hs f := by
  let B := freeInverse a k hs
  have hB (v : FourierL2) (n : ℤ) :
      B v n = (((s + modeEnergy a k n : ℝ) : ℂ))⁻¹ * v n := by
    simp [B, freeInverse, freeWeight]
  constructor
  · intro h
    apply lp.ext
    funext n
    change (u + B (W u)) n = B f n
    have hd : ((s + modeEnergy a k n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show 0 < s + modeEnergy a k n from add_pos_of_pos_of_nonneg hs (sq_nonneg _)).ne'
    rw [lp.coeFn_add, Pi.add_apply, hB, hB, ← h n, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hd, one_mul]
  · intro h n
    have he := congrArg (fun v : FourierL2 => v n) h
    change (u + B (W u)) n = B f n at he
    rw [lp.coeFn_add, Pi.add_apply, hB, hB] at he
    have hd : ((s + modeEnergy a k n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show 0 < s + modeEnergy a k n from add_pos_of_pos_of_nonneg hs (sq_nonneg _)).ne'
    have he' := congrArg (fun v : ℂ => ((s + modeEnergy a k n : ℝ) : ℂ) * v) he
    simpa only [mul_add, ← mul_assoc, mul_inv_cancel₀ hd, one_mul] using he'

/-- For every shift strictly larger than the potential operator norm, the
maximal Fourier graph has a compact bounded inverse, via the free diagonal
inverse and a convergent Neumann series. -/
theorem exists_compact_shiftedSchrodinger_inverse {a : ℝ} (ha : 0 < a) (k : ℝ)
    (W : FourierL2 →L[ℂ] FourierL2) {s : ℝ} (hs : ‖W‖ < s) :
    ∃ R : FourierL2 →L[ℂ] FourierL2, IsCompactOperator R ∧
      ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u := by
  have hs₀ : 0 < s := (norm_nonneg W).trans_lt hs
  let B := freeInverse a k hs₀
  have hB : ‖B‖ ≤ s⁻¹ := norm_diagonalFourier_le _ _
  have hBW : ‖-(B * W)‖ < 1 := by
    rw [norm_neg]
    calc
      _ ≤ ‖B‖ * ‖W‖ := norm_mul_le _ _
      _ ≤ s⁻¹ * ‖W‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
      _ < s⁻¹ * s := mul_lt_mul_of_pos_left hs (inv_pos.mpr hs₀)
      _ = 1 := inv_mul_cancel₀ hs₀.ne'
  obtain ⟨U, hU⟩ : IsUnit (1 + B * W) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hBW
  let R : FourierL2 →L[ℂ] FourierL2 := (↑U⁻¹ : FourierL2 →L[ℂ] FourierL2) * B
  refine ⟨R, (compact_freeInverse ha k hs₀).clm_comp _, fun u f => ?_⟩
  rw [shiftedSchrodinger_iff_freeInverse a k hs₀, ← hU]
  change (U : FourierL2 →L[ℂ] FourierL2) u = B f ↔ (↑U⁻¹ : FourierL2 →L[ℂ] FourierL2) (B f) = u
  constructor
  · intro h
    rw [← h]
    change (((↑U⁻¹ : FourierL2 →L[ℂ] FourierL2) * U) u) = u
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rfl
  · intro h
    rw [← h]
    change (((↑U : FourierL2 →L[ℂ] FourierL2) * ↑U⁻¹) (B f)) = B f
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rfl

private theorem shifted_mode_sub {a k s : ℝ} {W : FourierL2 →L[ℂ] FourierL2}
    {u f : FourierL2} (h : ShiftedSchrodinger a k s W u f) (n : ℤ) :
    (f - W u) n = ((s + modeEnergy a k n : ℝ) : ℂ) • u n := by
  change f n - W u n = _
  rw [← h n, add_sub_cancel_right, smul_eq_mul]

theorem shiftedSchrodinger_green {a k s : ℝ} {W : FourierL2 →L[ℂ] FourierL2}
    (hW : W.IsSymmetric) {u v f g : FourierL2}
    (hu : ShiftedSchrodinger a k s W u f) (hv : ShiftedSchrodinger a k s W v g) :
    inner ℂ f v = inner ℂ u g := by
  have hfree : inner ℂ (f - W u) v = inner ℂ u (g - W v) := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro n
    rw [shifted_mode_sub hu, shifted_mode_sub hv, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
  have hw : inner ℂ (W u) v = inner ℂ u (W v) := hW u v
  rw [inner_sub_left, inner_sub_right, hw] at hfree
  linear_combination hfree

/-- Every Maxwell-independent scalar fiber shifted above the potential norm
obeys a coercive bound on its maximal Fourier graph. -/
theorem shiftedSchrodinger_coercive {a k s : ℝ} {W : FourierL2 →L[ℂ] FourierL2}
    {u f : FourierL2} (h : ShiftedSchrodinger a k s W u f) :
    (s - ‖W‖) * ‖u‖ ^ 2 ≤ (inner ℂ u f).re := by
  let v := f - W u
  have hs : HasSum (fun n : ℤ => (inner ℂ (u n) (v n)).re) (inner ℂ u v).re :=
    Complex.reCLM.hasSum (lp.hasSum_inner u v)
  have hfree : s * ‖u‖ ^ 2 ≤ (inner ℂ u v).re := by
    apply hasSum_le _ ((fourier_norm_sq_sum u).mul_left s) hs
    intro n
    change s * ‖u n‖ ^ 2 ≤ (inner ℂ (u n) ((f - W u) n)).re
    rw [shifted_mode_sub h, inner_smul_right, Complex.re_ofReal_mul,
      show (inner ℂ (u n) (u n)).re = ‖u n‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) (u n)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hW : -(inner ℂ u (W u)).re ≤ ‖W‖ * ‖u‖ ^ 2 := by
    calc
      _ ≤ ‖inner ℂ u (W u)‖ := by
        simpa only [Complex.neg_re, norm_neg] using Complex.re_le_norm (-(inner ℂ u (W u)))
      _ ≤ ‖u‖ * ‖W u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖W‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (W.le_opNorm u) (norm_nonneg _)
      _ = _ := by ring
  change s * ‖u‖ ^ 2 ≤ (inner ℂ u (f - W u)).re at hfree
  rw [inner_sub_right, Complex.sub_re] at hfree
  rw [sub_mul]
  linarith

private theorem shiftedSchrodinger_zero {a k s : ℝ} {W : FourierL2 →L[ℂ] FourierL2}
    {f : FourierL2} (h : ShiftedSchrodinger a k s W 0 f) : f = 0 := by
  apply lp.ext
  funext n
  have hn := (h n).symm
  change f n = ((s + modeEnergy a k n : ℝ) : ℂ) * 0 + (W 0) n at hn
  simpa using hn

/-- A real symmetric potential gives a compact positive self-adjoint inverse
of the shifted maximal Fourier graph, and its kernel is trivial. -/
theorem exists_positive_compact_shifted_inverse {a : ℝ} (ha : 0 < a) (k : ℝ)
    (W : FourierL2 →L[ℂ] FourierL2) (hW : W.IsSymmetric) {s : ℝ} (hs : ‖W‖ < s) :
    ∃ R : FourierL2 →L[ℂ] FourierL2, IsCompactOperator R ∧ R.IsPositive ∧ Function.Injective R ∧
      ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u := by
  obtain ⟨R, hc, hR⟩ := exists_compact_shiftedSchrodinger_inverse ha k W hs
  have hsolve (f : FourierL2) := (hR (R f) f).mpr rfl
  have hsym : R.IsSymmetric := fun f g =>
    (shiftedSchrodinger_green hW (hsolve f) (hsolve g)).symm
  have hpos : R.IsPositive :=
    ⟨hsym, fun f => (mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg ‖R f‖)).trans
      (shiftedSchrodinger_coercive (hsolve f))⟩
  have hinj : Function.Injective R := by
    change Function.Injective R.toLinearMap
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    exact shiftedSchrodinger_zero ((hR 0 f).mpr hf)
  exact ⟨R, hc, hpos, hinj, hR⟩

/-- The unshifted Fourier Schrödinger equation at a real energy. -/
def FourierEigen (a k : ℝ) (W : FourierL2 →L[ℂ] FourierL2) (E : ℝ) (u : FourierL2) : Prop :=
  ShiftedSchrodinger a k 0 W u ((E : ℂ) • u)

theorem fourierEigen_iff_inverse_eigen {a k s E : ℝ}
    {W R : FourierL2 →L[ℂ] FourierL2} (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u)
    (hEs : E + s ≠ 0) (u : FourierL2) :
    FourierEigen a k W E u ↔ R u = ((((E + s : ℝ) : ℂ))⁻¹) • u := by
  have hs : FourierEigen a k W E u ↔ ShiftedSchrodinger a k s W u (((E + s : ℝ) : ℂ) • u) := by
    constructor
    · intro h n
      have hn := h n
      change ((0 + modeEnergy a k n : ℝ) : ℂ) * u n + W u n = (E : ℂ) * u n at hn
      change ((s + modeEnergy a k n : ℝ) : ℂ) * u n + W u n = ((E + s : ℝ) : ℂ) * u n
      simp only [zero_add] at hn
      push_cast
      linear_combination hn
    · intro h n
      have hn := h n
      change ((s + modeEnergy a k n : ℝ) : ℂ) * u n + W u n = ((E + s : ℝ) : ℂ) * u n at hn
      change ((0 + modeEnergy a k n : ℝ) : ℂ) * u n + W u n = (E : ℂ) * u n
      simp only [zero_add]
      push_cast at hn
      linear_combination hn
  have hEsC : ((E + s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hEs
  rw [hs, hR, map_smul]
  constructor
  · intro h
    have hh := congrArg (fun v : FourierL2 => (((E + s : ℝ) : ℂ))⁻¹ • v) h
    simpa only [inv_smul_smul₀ hEsC] using hh
  · intro h
    rw [h, smul_inv_smul₀ hEsC]

section PhysicalPotential

variable {P : ℝ} [Fact (0 < P)]

/-- The physical-period Haar Hilbert space for the scalar fiber. -/
abbrev CircleL2 (P : ℝ) [Fact (0 < P)] := Lp ℂ 2 (AddCircle.haarAddCircle (T := P))

/-- Fourier synthesis on the physical period circle. -/
def circleFourier (P : ℝ) [Fact (0 < P)] : FourierL2 ≃ₗᵢ[ℂ] CircleL2 P :=
  (fourierBasis (T := P)).repr.symm

private theorem circleProduct_memLp (V : AddCircle P →ᵇ ℝ) (u : CircleL2 P) :
    MemLp (fun x => (V x : ℂ) * u x) 2 (AddCircle.haarAddCircle (T := P)) :=
  (Lp.memLp u).of_le_mul
    ((Complex.continuous_ofReal.comp V.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (.of_forall fun x => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (V.norm_coe_le_norm x) (norm_nonneg _))

private def circlePotentialLinear (V : AddCircle P →ᵇ ℝ) : CircleL2 P →ₗ[ℂ] CircleL2 P where
  toFun u := (circleProduct_memLp V u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u v, (circleProduct_memLp V (u + v)).coeFn_toLp,
      (circleProduct_memLp V u).coeFn_toLp, (circleProduct_memLp V v).coeFn_toLp,
      Lp.coeFn_add ((circleProduct_memLp V u).toLp _) ((circleProduct_memLp V v).toLp _)]
      with x huv hsum hu hv hadd
    simp only [hsum, hadd, huv, Pi.add_apply, hu, hv, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c u, (circleProduct_memLp V (c • u)).coeFn_toLp,
      (circleProduct_memLp V u).coeFn_toLp, Lp.coeFn_smul c ((circleProduct_memLp V u).toLp _)]
      with x hcu hprod hu hsmul
    simp only [RingHom.id_apply, hprod, hsmul, hcu, Pi.smul_apply, hu, smul_eq_mul]
    ring

/-- Multiplication by the physical circle potential as a bounded map on Haar L². -/
def circlePotential (V : AddCircle P →ᵇ ℝ) : CircleL2 P →L[ℂ] CircleL2 P :=
  (circlePotentialLinear V).mkContinuous ‖V‖ fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(circleProduct_memLp V u).coeFn_toLp] with x hx
    change ‖(circleProduct_memLp V u).toLp _ x‖ ≤ ‖V‖ * ‖u x‖
    rw [hx, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (V.norm_coe_le_norm x) (norm_nonneg _)

theorem circlePotential_ae (V : AddCircle P →ᵇ ℝ) (u : CircleL2 P) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle (T := P)), circlePotential V u x = (V x : ℂ) * u x :=
  (circleProduct_memLp V u).coeFn_toLp

private theorem circlePotential_norm_le (V : AddCircle P →ᵇ ℝ) :
    ‖circlePotential V‖ ≤ ‖V‖ := by
  apply (circlePotential V).opNorm_le_bound (norm_nonneg V)
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [circlePotential_ae V u] with x hx
  rw [hx, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (V.norm_coe_le_norm x) (norm_nonneg _)

private theorem circlePotential_symmetric (V : AddCircle P →ᵇ ℝ) :
    (circlePotential V).IsSymmetric := by
  intro u v
  change inner ℂ (circlePotential V u) v = inner ℂ u (circlePotential V v)
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [circlePotential_ae V u, circlePotential_ae V v] with x hu hv
  rw [hu, hv, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

/-- The Fourier matrix of multiplication by the potential, with its exact
physical circle action. -/
def fourierPotential (V : AddCircle P →ᵇ ℝ) : FourierL2 →L[ℂ] FourierL2 :=
  (circleFourier P).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((circlePotential V).comp (circleFourier P).toLinearIsometry.toContinuousLinearMap)

@[simp] theorem circleFourier_fourierPotential (V : AddCircle P →ᵇ ℝ) (u : FourierL2) :
    circleFourier P (fourierPotential V u) = circlePotential V (circleFourier P u) :=
  (circleFourier P).apply_symm_apply _

theorem fourierPotential_symmetric (V : AddCircle P →ᵇ ℝ) :
    (fourierPotential V).IsSymmetric := by
  intro u v
  change inner ℂ (fourierPotential V u) v = inner ℂ u (fourierPotential V v)
  rw [← (circleFourier P).inner_map_map (fourierPotential V u) v,
    ← (circleFourier P).inner_map_map u (fourierPotential V v),
    circleFourier_fourierPotential, circleFourier_fourierPotential]
  exact circlePotential_symmetric V _ _

theorem fourierPotential_norm_le (V : AddCircle P →ᵇ ℝ) : ‖fourierPotential V‖ ≤ ‖V‖ := by
  apply (fourierPotential V).opNorm_le_bound (norm_nonneg V)
  intro u
  rw [← (circleFourier P).norm_map (fourierPotential V u), circleFourier_fourierPotential,
    ← (circleFourier P).norm_map u]
  exact ((circlePotential V).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (circlePotential_norm_le V) (norm_nonneg _))

theorem liftIco_periodic_coe {β : Type*} {f : ℝ → β} (hp : Function.Periodic f P)
    (x : ℝ) : AddCircle.liftIco P 0 f (x : AddCircle P) = f x := by
  let y := ((AddCircle.equivIco P (0 : ℝ)) (x : AddCircle P)).val
  have hy : (y : AddCircle P) = (x : AddCircle P) := by
    simpa only [y, AddCircle.equivIco, QuotientAddGroup.equivIcoMod_symm_apply] using
      (AddCircle.equivIco P (0 : ℝ)).symm_apply_apply (x : AddCircle P)
  have hz : ((x - y : ℝ) : AddCircle P) = 0 := by rw [AddCircle.coe_sub, hy, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := P)).mp hz
  have hx : x = y + n • P := by linarith
  change f y = f x
  conv_rhs => rw [hx]
  exact ((hp.zsmul n) y).symm

/-- Descend a bounded continuous periodic potential from the physical line
to its circle, without a rescaling of the coordinate or the period. -/
def descendPotential (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) : AddCircle P →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨AddCircle.liftIco P 0 V,
      AddCircle.liftIco_zero_continuous (by simpa using (hV 0).symm) V.continuous.continuousOn⟩
    (2 * ‖V‖) (BoundedContinuousFunction.dist_le_two_norm' fun _ => V.norm_coe_le_norm _)

@[simp] theorem descendPotential_coe (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (x : ℝ) :
    descendPotential V hV (x : AddCircle P) = V x :=
  liftIco_periodic_coe hV x

/-- Compact positive shifted inverse for the concrete physical periodic-gauge
Schrödinger fiber on the line, represented in its circle Fourier basis. -/
theorem exists_physical_shifted_inverse (k : ℝ)
    (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) {s : ℝ}
    (hs : ‖fourierPotential (descendPotential V hV)‖ < s) :
    ∃ R : FourierL2 →L[ℂ] FourierL2, IsCompactOperator R ∧ R.IsPositive ∧ Function.Injective R ∧
      ∀ u f, ShiftedSchrodinger (2 * Real.pi / P) k s (fourierPotential (descendPotential V hV)) u f ↔
        R f = u :=
  exists_positive_compact_shifted_inverse (by positivity [Fact.out (p := 0 < P)]) k _
    (fourierPotential_symmetric _) hs

end PhysicalPotential

/-- The maximal Fourier operator domain, carrying the physical L² norm. -/
def ShiftedDomain (R : FourierL2 →L[ℂ] FourierL2) : Submodule ℂ FourierL2 :=
  R.toLinearMap.range

/-- Apply the shifted operator by inverting the injective resolvent on its range. -/
def shiftedOperator (R : FourierL2 →L[ℂ] FourierL2) (hi : Function.Injective R) :
    ShiftedDomain R →ₗ[ℂ] FourierL2 :=
  (LinearEquiv.ofInjective R.toLinearMap hi).symm.toLinearMap

@[simp] theorem apply_shiftedOperator (R : FourierL2 →L[ℂ] FourierL2) (hi : Function.Injective R)
    (u : ShiftedDomain R) : R (shiftedOperator R hi u) = u.val := by
  exact congrArg Subtype.val ((LinearEquiv.ofInjective R.toLinearMap hi).apply_symm_apply u)

/-- The unshifted operator on the maximal Fourier domain. -/
def schrodingerOperator (R : FourierL2 →L[ℂ] FourierL2) (hi : Function.Injective R) (s : ℝ) :
    ShiftedDomain R →ₗ[ℂ] FourierL2 :=
  shiftedOperator R hi - (s : ℂ) • (ShiftedDomain R).subtype

/-- The physical unshifted Rayleigh form on the maximal Fourier domain. -/
def fourierRayleigh (R : FourierL2 →L[ℂ] FourierL2) (hi : Function.Injective R) (s : ℝ)
    (u : ShiftedDomain R) : ℝ :=
  (inner ℂ u.val (schrodingerOperator R hi s u)).re

theorem fourierRayleigh_lower {a k s : ℝ} {W R : FourierL2 →L[ℂ] FourierL2}
    (hi : Function.Injective R)
    (hR : ∀ u f, ShiftedSchrodinger a k s W u f ↔ R f = u) (u : ShiftedDomain R) :
    -‖W‖ * ‖u‖ ^ 2 ≤ fourierRayleigh R hi s u := by
  have hx := shiftedSchrodinger_coercive
    ((hR u.val (shiftedOperator R hi u)).mpr (apply_shiftedOperator R hi u))
  unfold fourierRayleigh schrodingerOperator
  change -‖W‖ * ‖u.val‖ ^ 2 ≤
    (inner ℂ u.val (shiftedOperator R hi u - (s : ℂ) • u.val)).re
  rw [inner_sub_right, Complex.sub_re, inner_smul_right, Complex.re_ofReal_mul,
    show (inner ℂ u.val u.val).re = ‖u.val‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) u.val]
  linarith only [hx]

/-- The physical Bloch phase along the line. -/
def linePhase (k x : ℝ) : ℂ := Complex.exp ((x : ℂ) * ((k : ℂ) * Complex.I))

theorem hasDerivAt_linePhase (k x : ℝ) :
    HasDerivAt (linePhase k) (linePhase k x * ((k : ℂ) * Complex.I)) x := by
  simpa only [linePhase, one_mul] using
    (((hasDerivAt_id (x : ℂ)).mul_const ((k : ℂ) * Complex.I)).cexp).comp_ofReal (z := x)

theorem linePhase_add (k x y : ℝ) : linePhase k (x + y) = linePhase k x * linePhase k y := by
  simp only [linePhase, Complex.ofReal_add, add_mul, Complex.exp_add]


section ClassicalFiber

variable {P : ℝ} [Fact (0 < P)]
open scoped Interval

def periodicCircle {g : ℝ → ℂ} (hg : Continuous g) (hp : Function.Periodic g P) :
    C(AddCircle P, ℂ) :=
  ⟨AddCircle.liftIco P 0 g, AddCircle.liftIco_zero_continuous (by simpa using (hp 0).symm)
    hg.continuousOn⟩

/-- Fourier coefficients of a continuous periodic function in physical coordinates. -/
def periodicFourier {g : ℝ → ℂ} (hg : Continuous g) (hp : Function.Periodic g P) : FourierL2 :=
  (circleFourier P).symm (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (periodicCircle hg hp))

theorem periodicFourier_apply {g : ℝ → ℂ} (hg : Continuous g) (hp : Function.Periodic g P)
    (n : ℤ) :
    periodicFourier hg hp n = (1 / P) • ∫ x in 0..P, fourier (-n) (x : AddCircle P) * g x := by
  change (fourierBasis (T := P)).repr _ n = _
  rw [fourierBasis_repr, fourierCoeff_toLp, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  simp only [smul_eq_mul, periodicCircle, ContinuousMap.coe_mk, liftIco_periodic_coe hp]

theorem periodicFourier_ne_zero {g : ℝ → ℂ} (hg : Continuous g)
    (hp : Function.Periodic g P) (hn : g ≠ 0) : periodicFourier hg hp ≠ 0 := by
  intro h
  let c := periodicCircle hg hp
  have hc : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ c = 0 :=
    (circleFourier P).symm.injective (by simpa only [map_zero] using h)
  haveI : (AddCircle.haarAddCircle (T := P)).IsOpenPosMeasure := inferInstance
  have hh : c = 0 := (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle)
    (by simpa only [map_zero] using hc)
  apply hn
  funext x
  have hx := congrArg (fun c : C(AddCircle P, ℂ) => c (x : AddCircle P)) hh
  simpa only [c, periodicCircle, ContinuousMap.coe_mk, liftIco_periodic_coe hp,
    ContinuousMap.zero_apply] using hx

theorem periodicFourier_shiftedDerivative (k : ℝ) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfp : Function.Periodic f P) (hgp : Function.Periodic g P)
    (hd : ∀ x, HasDerivAt f (g x - (Complex.I * (k : ℂ)) * f x) x) (n : ℤ) :
    periodicFourier hg hgp n =
      (Complex.I * (((2 * Real.pi / P) * (n : ℝ) + k : ℝ) : ℂ)) * periodicFourier hf hfp n := by
  let e (x : ℝ) := fourier (-n) (x : AddCircle P)
  let l : ℂ := Complex.I * (((2 * Real.pi / P) * (n : ℝ) + k : ℝ) : ℂ)
  have he : Continuous e := (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' P)
  have hdiff (x : ℝ) : HasDerivAt (fun y => e y * f y) (e x * g x - l * (e x * f x)) x := by
    have hh := (hasDerivAt_fourier_neg P n x).mul (hd x)
    convert hh using 1
    change e x * g x - l * (e x * f x) =
      (-2 * Real.pi * Complex.I * (n : ℂ) / (P : ℂ) * e x) * f x +
        e x * (g x - (Complex.I * (k : ℂ)) * f x)
    simp only [l, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_intCast, Complex.ofReal_ofNat]
    ring
  have hfg : Continuous (fun x => e x * g x) := he.mul hg
  have hff : Continuous (fun x => e x * f x) := he.mul hf
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdiff x)
    ((hfg.sub (continuous_const.mul hff)).intervalIntegrable 0 P)
  have hend : e P * f P = e 0 * f 0 := by
    have h := hfp 0
    simp only [zero_add] at h
    rw [h]
    congr 1
    change fourier (-n) (P : AddCircle P) = fourier (-n) ((0 : ℝ) : AddCircle P)
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  rw [intervalIntegral.integral_sub (hfg.intervalIntegrable 0 P)
    ((continuous_const.mul hff).intervalIntegrable 0 P),
    intervalIntegral.integral_const_mul, hend, sub_self, sub_eq_zero] at hint
  rw [periodicFourier_apply, periodicFourier_apply]
  change (1 / P) • (∫ x in 0..P, e x * g x) = l * ((1 / P) • ∫ x in 0..P, e x * f x)
  rw [hint]
  simp only [Complex.real_smul]
  ring

omit [Fact (0 < P)] in
private theorem potential_mul_periodic (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P)
    {g : ℝ → ℂ} (hp : Function.Periodic g P) :
    Function.Periodic (fun x => (V x : ℂ) * g x) P := by
  intro x
  change (V (x + P) : ℂ) * g (x + P) = (V x : ℂ) * g x
  rw [hV x, hp x]

theorem potential_periodicFourier (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P)
    {g : ℝ → ℂ} (hg : Continuous g) (hp : Function.Periodic g P) :
    fourierPotential (descendPotential V hV) (periodicFourier hg hp) =
      periodicFourier (P := P) ((Complex.continuous_ofReal.comp V.continuous).mul hg)
        (potential_mul_periodic V hV hp) := by
  apply (circleFourier P).injective
  rw [circleFourier_fourierPotential]
  unfold periodicFourier
  simp only [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  let U := periodicCircle hg hp
  let H := periodicCircle ((Complex.continuous_ofReal.comp V.continuous).mul hg)
    (P := P) (potential_mul_periodic V hV hp)
  have hu := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle U
  have hh := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle H
  filter_upwards [circlePotential_ae (descendPotential V hV)
    (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U), hu, hh] with q he hU hH
  change circlePotential (descendPotential V hV) (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U) q =
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ H q
  rw [he, hU, hH]
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  change ((descendPotential V hV (x : AddCircle P) : ℝ) : ℂ) *
      AddCircle.liftIco P 0 g (x : AddCircle P) =
    AddCircle.liftIco P 0 (fun x => (V x : ℂ) * g x) (x : AddCircle P)
  rw [descendPotential_coe, liftIco_periodic_coe hp,
    liftIco_periodic_coe (potential_mul_periodic V hV hp)]

theorem periodicFourier_potential_minus (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (E : ℝ)
    {g : ℝ → ℂ} (hg : Continuous g) (hp : Function.Periodic g P) (n : ℤ) :
    periodicFourier (P := P) (g := fun x => ((V x - E : ℝ) : ℂ) * g x)
      ((Complex.continuous_ofReal.comp (V.continuous.sub continuous_const)).mul hg)
      (fun x => by
        change ((V (x + P) - E : ℝ) : ℂ) * g (x + P) = ((V x - E : ℝ) : ℂ) * g x
        rw [hV x, hp x]) n =
      fourierPotential (descendPotential V hV) (periodicFourier hg hp) n -
        (E : ℂ) * periodicFourier hg hp n := by
  rw [potential_periodicFourier, periodicFourier_apply, periodicFourier_apply, periodicFourier_apply]
  let e (x : ℝ) := fourier (-n) (x : AddCircle P)
  have he : Continuous e := (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' P)
  have ha : Continuous (fun x => e x * ((V x : ℂ) * g x)) :=
    he.mul ((Complex.continuous_ofReal.comp V.continuous).mul hg)
  have hb : Continuous (fun x => e x * g x) := he.mul hg
  have hpt (x : ℝ) : e x * (((V x - E : ℝ) : ℂ) * g x) =
      e x * ((V x : ℂ) * g x) - (E : ℂ) * (e x * g x) := by push_cast; ring
  change (1 / P) • (∫ x in 0..P, e x * (((V x - E : ℝ) : ℂ) * g x)) =
    (1 / P) • (∫ x in 0..P, e x * ((V x : ℂ) * g x)) -
      (E : ℂ) * ((1 / P) • ∫ x in 0..P, e x * g x)
  simp only [hpt, intervalIntegral.integral_sub (ha.intervalIntegrable 0 P)
    ((continuous_const.mul hb).intervalIntegrable 0 P), intervalIntegral.integral_const_mul,
    Complex.real_smul]
  ring

/-- A classical periodic-gauge eigenfunction belongs to the maximal Fourier
operator domain and gives the same eigenvalue. -/
theorem fourierEigen_of_covariant_classical (k : ℝ) (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (E : ℝ)
    {g d : ℝ → ℂ} (hgp : Function.Periodic g P) (hdp : Function.Periodic d P)
    (hg : ∀ x, HasDerivAt g (d x - (Complex.I * (k : ℂ)) * g x) x)
    (hd : ∀ x, HasDerivAt d (((V x - E : ℝ) : ℂ) * g x - (Complex.I * (k : ℂ)) * d x) x)
    (hn : g ≠ 0) :
    ∃ u : FourierL2, u ≠ 0 ∧ FourierEigen (2 * Real.pi / P) k
      (fourierPotential (descendPotential V hV)) E u := by
  have hgC : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hdC : Continuous d := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  let u := periodicFourier hgC hgp
  let v := periodicFourier hdC hdp
  refine ⟨u, periodicFourier_ne_zero hgC hgp hn, fun n => ?_⟩
  let q : ℝ := 2 * Real.pi / P * (n : ℝ) + k
  let p (x : ℝ) := ((V x - E : ℝ) : ℂ) * g x
  have hpC : Continuous p := (Complex.continuous_ofReal.comp (V.continuous.sub continuous_const)).mul hgC
  have hpp : Function.Periodic p P := fun x => by simp only [p, hV x, hgp x]
  have h₁ : v n = (Complex.I * (q : ℂ)) * u n :=
    periodicFourier_shiftedDerivative k hgC hdC hgp hdp hg n
  have h₂ : periodicFourier hpC hpp n = (Complex.I * (q : ℂ)) * v n :=
    periodicFourier_shiftedDerivative k hdC hpC hdp hpp hd n
  have hpot : periodicFourier hpC hpp n =
      fourierPotential (descendPotential V hV) u n - (E : ℂ) * u n :=
    periodicFourier_potential_minus V hV E hgC hgp n
  rw [hpot, h₁, show (Complex.I * (q : ℂ)) * ((Complex.I * (q : ℂ)) * u n) =
    (Complex.I * Complex.I) * ((q : ℂ) ^ 2 * u n) by ring, Complex.I_mul_I] at h₂
  change ((0 + q ^ 2 : ℝ) : ℂ) * u n + fourierPotential (descendPotential V hV) u n =
    (E : ℂ) * u n
  simp only [zero_add, Complex.ofReal_pow]
  linear_combination h₂

/-- A zero of the fixed-phase Hill discriminant equation gives a nonzero
eigenvector of the concrete Fourier Schrödinger fiber at the same energy. -/
theorem fourierEigen_of_discriminant (k : ℝ) (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (E : ℝ)
    (hΔ : discriminant (V.continuous.sub continuous_const : Continuous (fun x => V x - E))
      (Fact.out : 0 < P) (fun x => by simp only [hV x]) = 2 * Real.cos (P * k)) :
    ∃ u : FourierL2, u ≠ 0 ∧ FourierEigen (2 * Real.pi / P) k
      (fourierPotential (descendPotential V hV)) E u := by
  obtain ⟨y, hy0, hy⟩ := (fixed_phase_of_continuous_criterion _ (Fact.out : 0 < P)
    (fun x => by simp only [hV x]) (P * k)).mp hΔ
  let c := -(k : ℂ) * Complex.I
  let t (x : ℝ) := Complex.exp ((x : ℂ) * c)
  let ρ := Complex.exp (((P * k : ℝ) : ℂ) * Complex.I)
  let g (x : ℝ) := t x * y.u x
  let d (x : ℝ) := t x * y.du x
  have ht (x : ℝ) : HasDerivAt t (t x * c) x := by
    simpa only [t, one_mul] using
      (((hasDerivAt_id (x : ℂ)).mul_const c).cexp).comp_ofReal (z := x)
  have hphase (x : ℝ) : t (x + P) * ρ = t x := by
    change Complex.exp (((x + P : ℝ) : ℂ) * c) * Complex.exp (((P * k : ℝ) : ℂ) * Complex.I) = _
    rw [← Complex.exp_add]
    change Complex.exp _ = Complex.exp ((x : ℂ) * c)
    congr 1
    push_cast
    simp only [c]
    ring
  have hgp : Function.Periodic g P := by
    intro x
    have hx := congrFun (hy x) 0
    change y.u (x + P) = ρ * y.u x at hx
    change t (x + P) * y.u (x + P) = t x * y.u x
    rw [hx, ← mul_assoc, hphase]
  have hdp : Function.Periodic d P := by
    intro x
    have hx := congrFun (hy x) 1
    change y.du (x + P) = ρ * y.du x at hx
    change t (x + P) * y.du (x + P) = t x * y.du x
    rw [hx, ← mul_assoc, hphase]
  have hg (x : ℝ) : HasDerivAt g (d x - (Complex.I * (k : ℂ)) * g x) x := by
    convert (ht x).mul (y.hu x) using 1
    simp only [d, g, c]
    ring
  have hd (x : ℝ) :
      HasDerivAt d (((V x - E : ℝ) : ℂ) * g x - (Complex.I * (k : ℂ)) * d x) x := by
    convert (ht x).mul (y.hdu x) using 1
    simp only [d, g, c]
    ring
  have hne : g ≠ 0 := by
    intro h
    have hU : y.u = 0 := by
      funext x
      have hx : t x * y.u x = 0 := congrFun h x
      exact (mul_eq_zero.mp hx).resolve_left (Complex.exp_ne_zero _)
    have hD := y.hu 0
    rw [hU] at hD
    have hz : y.du 0 = 0 := hD.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    apply hy0
    ext i
    fin_cases i <;> simp [Solution.state, hU, hz]
  exact fourierEigen_of_covariant_classical k V hV E hgp hdp hg hd hne

end ClassicalFiber

end Maxwell.Hill
