import MaxwellND.Operator
import MaxwellND.Green
import MaxwellND.Multiplier
import Maxwell.Coercive
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The magnetic variational problem in finite dimension -/

noncomputable section

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 700000

namespace MaxwellND

open MeasureTheory
open scoped SchwartzMap BoundedContinuousFunction InnerProductSpace

variable {n : ℕ}

/-- Alternating coefficient matrices with an \(L^2\) distributional codifferential. -/
def codifferentialGraph (n : ℕ) :
    Submodule ℂ (WithLp 2 (TwoForm n × OneForm n)) where
  carrier := {p | (∀ i j, p.fst (i,j) = -p.fst (j,i)) ∧ WeakCodifferential p.fst p.snd}
  zero_mem' := ⟨by simp, WeakCodifferential.zero⟩
  add_mem' := by
    rintro p q ⟨hp, hdp⟩ ⟨hq, hdq⟩
    refine ⟨?_, hdp.add hdq⟩
    intro i j
    change p.fst (i,j) + q.fst (i,j) = -(p.fst (j,i) + q.fst (j,i))
    rw [hp i j, hq i j, neg_add]
  smul_mem' := by
    rintro a p ⟨hp, hdp⟩
    refine ⟨?_, hdp.smul a⟩
    intro i j
    change a • p.fst (i,j) = -(a • p.fst (j,i))
    rw [hp i j, smul_neg]

abbrev HCodifferential (n : ℕ) := ↥(codifferentialGraph n)

theorem isClosed_codifferentialGraph :
    IsClosed (codifferentialGraph n : Set (WithLp 2 (TwoForm n × OneForm n))) := by
  let P := TwoForm n × OneForm n
  have h : IsClosed {p : P | (∀ i j : Fin n, p.1 (i,j) = -p.1 (j,i)) ∧
      WeakCodifferential p.1 p.2} := by
    unfold WeakCodifferential
    rw [Set.setOf_and]
    apply IsClosed.inter
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq ((PiLp.continuous_apply 2 _ (i,j)).comp continuous_fst)
          (((PiLp.continuous_apply 2 _ (j,i)).comp continuous_fst).neg)
    · simp only [Set.setOf_forall]
      refine isClosed_iInter fun j => isClosed_iInter fun φ => isClosed_eq ?_ ?_
      · exact continuous_const.inner ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
      · refine continuous_finset_sum _ fun i _ => ?_
        exact continuous_const.inner ((PiLp.continuous_apply 2 _ (i,j)).comp continuous_fst)
  exact h.preimage (WithLp.prod_continuous_ofLp 2 (TwoForm n) (OneForm n))

instance : CompleteSpace (HCodifferential n) :=
  isClosed_codifferentialGraph.isComplete.completeSpace_coe

def magneticField : HCodifferential n →L[ℂ] TwoForm n :=
  (WithLp.fstL 2 ℂ (TwoForm n) (OneForm n)).comp (codifferentialGraph n).subtypeL

def magneticCodifferential : HCodifferential n →L[ℂ] OneForm n :=
  (WithLp.sndL 2 ℂ (TwoForm n) (OneForm n)).comp (codifferentialGraph n).subtypeL

theorem hCodifferential_norm_sq (u : HCodifferential n) :
    ‖u‖ ^ 2 = ‖magneticField u‖ ^ 2 + ‖magneticCodifferential u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.val

theorem hCodifferential_weak (u : HCodifferential n) :
    WeakCodifferential (magneticField u) (magneticCodifferential u) := u.property.2

theorem hCodifferential_alternating (u : HCodifferential n) :
    ∀ i j, magneticField u (i,j) = -magneticField u (j,i) := u.property.1

/-- Riesz operator of the magnetic form in the ordered-pair convention.
The factor two compensates for the double counting in the magnetic norm. -/
def magneticFormOperator (T : OneForm n →L[ℂ] OneForm n) (t : ℝ) :
    HCodifferential n →L[ℂ] HCodifferential n :=
  (t : ℂ) • (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HCodifferential n) (F := TwoForm n) magneticField).comp magneticField +
    (2 : ℂ) • (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HCodifferential n) (F := OneForm n) magneticCodifferential).comp
      (T.comp magneticCodifferential)

theorem magneticFormOperator_inner (T : OneForm n →L[ℂ] OneForm n) (t : ℝ)
    (v u : HCodifferential n) :
    inner ℂ v (magneticFormOperator T t u) =
      (t : ℂ) * inner ℂ (magneticField v) (magneticField u) +
        2 * inner ℂ (magneticCodifferential v) (T (magneticCodifferential u)) := by
  simp only [magneticFormOperator, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, inner_add_right]
  rw [inner_smul_right v _ (t : ℂ), inner_smul_right v _ (2 : ℂ),
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

theorem magneticFormOperator_coercive (T : OneForm n →L[ℂ] OneForm n) {t b : ℝ}
    (hT : ∀ c, b * ‖c‖ ^ 2 ≤ (inner ℂ c (T c)).re) (u : HCodifferential n) :
    min t (2*b) * ‖u‖ ^ 2 ≤ (inner ℂ u (magneticFormOperator T t u)).re := by
  rw [magneticFormOperator_inner, hCodifferential_norm_sq, Complex.add_re,
    Complex.re_ofReal_mul]
  have hn : (inner ℂ (magneticField u) (magneticField u)).re = ‖magneticField u‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (magneticField u)
  rw [hn, mul_add]
  norm_num [Complex.mul_re]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (by linarith [hT (magneticCodifferential u)]))

theorem exists_magnetic_variational (T : OneForm n →L[ℂ] OneForm n) {t b : ℝ}
    (ht : 0 < t) (hb : 0 < b) (hT : ∀ c, b * ‖c‖ ^ 2 ≤ (inner ℂ c (T c)).re)
    (f : TwoForm n) : ∃ u : HCodifferential n, ∀ v : HCodifferential n,
      (t : ℂ) * inner ℂ (magneticField v) (magneticField u) +
        2 * inner ℂ (magneticCodifferential v) (T (magneticCodifferential u)) =
        inner ℂ (magneticField v) f := by
  obtain ⟨u, hu⟩ := Maxwell.surjective_of_re_inner_coercive (magneticFormOperator T t)
    (lt_min ht (mul_pos two_pos hb)) (magneticFormOperator_coercive T hT)
    ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HCodifferential n) (F := TwoForm n) magneticField) f)
  refine ⟨u, fun v => ?_⟩
  rw [← magneticFormOperator_inner, hu, ContinuousLinearMap.adjoint_inner_right]

private theorem test_inner_partial (i : Fin n) (φ ψ : Test n) :
    inner ℂ (φ.toLp 2 volume) ((partialTest i ψ).toLp 2 volume) =
    -inner ℂ ((partialTest i φ).toLp 2 volume) (ψ.toLp 2 volume) := by
  rw [SchwartzMap.inner_toL2_toL2_eq φ (partialTest i ψ) volume,
    SchwartzMap.inner_toL2_toL2_eq (partialTest i φ) ψ volume]
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have e := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) φ ψ B (Pi.single i 1)
  simpa only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', Complex.conjCLE_apply,
    RCLike.inner_apply, mul_comm] using e

private def matrixSlot (i j : Fin n) (φ : Test n) : TwoForm n :=
  WithLp.toLp 2 (fun ab => if ab = (i, j) then φ.toLp 2 volume else 0)

private def vectorSlot (i : Fin n) (φ : Test n) : OneForm n :=
  WithLp.toLp 2 (fun a => if a = i then φ.toLp 2 volume else 0)

private theorem inner_matrixSlot (i j : Fin n) (φ : Test n) (B : TwoForm n) :
    inner ℂ (matrixSlot i j φ) B = testPairing φ (B (i,j)) := by
  classical
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single (i, j)]
  · simp [matrixSlot, testPairing]
  · intro ab _ hab
    simp [matrixSlot, hab]
  · simp

private theorem inner_vectorSlot (i : Fin n) (φ : Test n) (E : OneForm n) :
    inner ℂ (vectorSlot i φ) E = testPairing φ (E i) := by
  classical
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp [vectorSlot, testPairing]
  · intro a _ ha
    simp [vectorSlot, ha]
  · simp

private theorem weakCodifferential_matrixSlot (i j : Fin n) (φ : Test n) :
    WeakCodifferential (matrixSlot i j φ) (-vectorSlot j (partialTest i φ)) := by
  classical
  intro l ψ
  by_cases hl : l = j
  · subst l
    rw [Finset.sum_eq_single i]
    · have e : (-vectorSlot j (partialTest i φ)) j = -(partialTest i φ).toLp 2 volume := by
        simp [vectorSlot, PiLp.neg_apply]
      rw [e, testPairing_neg, testPairing, test_inner_partial, neg_neg]
      simp only [testPairing, matrixSlot, WithLp.ofLp_toLp, if_true]
    · intro a _ ha
      simp [matrixSlot, testPairing, Prod.mk.injEq, ha]
    · simp
  · simp [matrixSlot, vectorSlot, testPairing, PiLp.neg_apply, Prod.mk.injEq, hl]

private def testPairMatrix (i j : Fin n) (φ : Test n) : TwoForm n :=
  matrixSlot i j φ - matrixSlot j i φ

private def testPairDerivative (i j : Fin n) (φ : Test n) : OneForm n :=
  -vectorSlot j (partialTest i φ) - -vectorSlot i (partialTest j φ)

private theorem testPairMatrix_alternating (i j : Fin n) (φ : Test n) :
    ∀ a b, testPairMatrix i j φ (a,b) = -testPairMatrix i j φ (b,a) := by
  classical
  intro a b
  simp only [testPairMatrix, PiLp.sub_apply, matrixSlot, Prod.mk.injEq, neg_sub, and_comm]

private def codifferentialTestPair (i j : Fin n) (φ : Test n) : HCodifferential n :=
  ⟨WithLp.toLp 2 (testPairMatrix i j φ, testPairDerivative i j φ),
    testPairMatrix_alternating i j φ, by
      simpa only [testPairMatrix, testPairDerivative, sub_eq_add_neg, neg_one_smul] using
        (weakCodifferential_matrixSlot i j φ).add ((weakCodifferential_matrixSlot j i φ).smul (-1))⟩

private theorem inner_testPairMatrix (i j : Fin n) (φ : Test n) (B : TwoForm n)
    (hB : ∀ a b, B (a,b) = -B (b,a)) :
    inner ℂ (testPairMatrix i j φ) B = 2 * testPairing φ (B (i,j)) := by
  rw [testPairMatrix, inner_sub_left, inner_matrixSlot, inner_matrixSlot,
    hB j i, testPairing_neg]
  ring

private theorem inner_testPairDerivative (i j : Fin n) (φ : Test n) (E : OneForm n) :
    inner ℂ (testPairDerivative i j φ) E =
      testPairing (partialTest j φ) (E i) - testPairing (partialTest i φ) (E j) := by
  rw [testPairDerivative, inner_sub_left, inner_neg_left, inner_neg_left,
    inner_vectorSlot, inner_vectorSlot]
  ring

theorem weakExterior_of_magnetic_variational (T : OneForm n →L[ℂ] OneForm n) {t : ℝ}
    (f : ClosedTwoForm n) (u : HCodifferential n)
    (hu : ∀ v : HCodifferential n,
      (t : ℂ) * inner ℂ (magneticField v) (magneticField u) +
        2 * inner ℂ (magneticCodifferential v) (T (magneticCodifferential u)) =
        inner ℂ (magneticField v) f.val) :
    WeakExterior (T (magneticCodifferential u)) (f.val - (t : ℂ) • magneticField u) := by
  intro i j φ
  let R := f.val - (t : ℂ) • magneticField u
  let q := T (magneticCodifferential u)
  have fAlt : ∀ a b, f.val (a,b) = -f.val (b,a) := (mem_closedTwoFormSpace_iff _).1 f.property |>.1
  have rAlt (a b : Fin n) : R (a,b) = -R (b,a) := by
    simp only [R, PiLp.sub_apply, PiLp.smul_apply, fAlt a b,
      hCodifferential_alternating u a b, smul_neg, neg_sub]
    abel
  have h := hu (codifferentialTestPair i j φ)
  change (t : ℂ) * inner ℂ (testPairMatrix i j φ) (magneticField u) +
    2 * inner ℂ (testPairDerivative i j φ) q = inner ℂ (testPairMatrix i j φ) f.val at h
  have e : inner ℂ (testPairMatrix i j φ) R =
      2 * inner ℂ (testPairDerivative i j φ) q := by
    change inner ℂ (testPairMatrix i j φ) (f.val - (t : ℂ) • magneticField u) = _
    rw [inner_sub_right, inner_smul_right _ _ (t : ℂ)]
    linear_combination -h
  rw [inner_testPairMatrix i j φ R rAlt, inner_testPairDerivative] at e
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) e

theorem closed_of_magnetic_variational (T : OneForm n →L[ℂ] OneForm n) {t : ℝ}
    (ht : 0 < t) (f : ClosedTwoForm n) (u : HCodifferential n)
    (hu : ∀ v : HCodifferential n,
      (t : ℂ) * inner ℂ (magneticField v) (magneticField u) +
        2 * inner ℂ (magneticCodifferential v) (T (magneticCodifferential u)) =
        inner ℂ (magneticField v) f.val) :
    magneticField u ∈ closedTwoFormSpace n := by
  have hres := (mem_closedTwoFormSpace_iff _).2
    (weakExterior_of_magnetic_variational T f u hu).closed
  have hmem := (closedTwoFormSpace n).sub_mem f.property hres
  rw [sub_sub_cancel] at hmem
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simpa only [smul_smul, inv_mul_cancel₀ htC, one_smul] using
    (closedTwoFormSpace n).smul_mem (t : ℂ)⁻¹ hmem

theorem shiftedGraph_of_magnetic_variational {ε : Space n → ℝ}
    (T : OneForm n →L[ℂ] OneForm n)
    (hT : ∀ c q, InversePermittivity ε c q ↔ q = T c) {t : ℝ} (ht : 0 < t)
    (f : ClosedTwoForm n) (u : HCodifferential n)
    (hu : ∀ v : HCodifferential n,
      (t : ℂ) * inner ℂ (magneticField v) (magneticField u) +
        2 * inner ℂ (magneticCodifferential v) (T (magneticCodifferential u)) =
        inner ℂ (magneticField v) f.val) :
    ∃ U : ClosedTwoForm n, U.val = magneticField u ∧ ShiftedGraph ε (-t) U f := by
  let U : ClosedTwoForm n := ⟨magneticField u, closed_of_magnetic_variational T ht f u hu⟩
  refine ⟨U, rfl, magneticCodifferential u, T (magneticCodifferential u), hCodifferential_weak u,
    (hT _ _).2 rfl, ?_⟩
  simpa only [Complex.ofReal_neg, Submodule.coe_add, Submodule.coe_smul,
    neg_smul, sub_eq_add_neg] using weakExterior_of_magnetic_variational T f u hu

theorem magneticGraph_quadratic_lower_bound_of_multiplier {ε : Space n → ℝ}
    (T : OneForm n →L[ℂ] OneForm n) (hT : ∀ c q, InversePermittivity ε c q ↔ q = T c)
    {b : ℝ} (hTbound : ∀ c, b * ‖c‖ ^ 2 ≤ (inner ℂ c (T c)).re)
    {u f : ClosedTwoForm n} (h : MagneticGraph ε u f) :
    ∃ c : OneForm n, WeakCodifferential u.val c ∧ 2 * b * ‖c‖ ^ 2 ≤ (inner ℂ u f).re := by
  obtain ⟨c, q, hc, hq, hf⟩ := h
  obtain rfl := (hT c q).1 hq
  have e := weakExterior_green hf hc ((mem_closedTwoFormSpace_iff _).1 u.property).1
  change inner ℂ u f = 2 * inner ℂ c (T c) at e
  refine ⟨c, hc, ?_⟩
  rw [e]
  norm_num [Complex.mul_re]
  linarith [hTbound c]

theorem shiftedGraph_neg_quadratic_bound_of_multiplier {ε : Space n → ℝ}
    (T : OneForm n →L[ℂ] OneForm n) (hT : ∀ c q, InversePermittivity ε c q ↔ q = T c)
    (hTbound : ∀ c, 0 ≤ (inner ℂ c (T c)).re)
    {t : ℝ} {u f : ClosedTwoForm n} (h : ShiftedGraph ε (-t) u f) :
    t * ‖u‖ ^ 2 ≤ (inner ℂ u f).re := by
  have hT' (c : OneForm n) : 0 * ‖c‖ ^ 2 ≤ (inner ℂ c (T c)).re := by
    simpa using hTbound c
  obtain ⟨c, _, hc⟩ := magneticGraph_quadratic_lower_bound_of_multiplier T hT hT' h
  have hnonneg : 0 ≤ (inner ℂ u (f + ((-t : ℝ) : ℂ) • u)).re := by simpa using hc
  have hnorm : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, hnorm] at hnonneg
  linarith

theorem shiftedGraph_neg_norm_le_of_multiplier {ε : Space n → ℝ}
    (T : OneForm n →L[ℂ] OneForm n) (hT : ∀ c q, InversePermittivity ε c q ↔ q = T c)
    (hTbound : ∀ c, 0 ≤ (inner ℂ c (T c)).re)
    {t : ℝ} (ht : 0 < t) {u f : ClosedTwoForm n} (h : ShiftedGraph ε (-t) u f) :
    ‖u‖ ≤ t⁻¹ * ‖f‖ := by
  have e := shiftedGraph_neg_quadratic_bound_of_multiplier T hT hTbound h
  have eb := e.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm u f))
  rw [le_inv_mul_iff₀ ht]
  by_cases hu : u = 0
  · simp [hu]
  · exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hu)).mp (by nlinarith)

theorem realResolvent_neg_of_multiplier {ε : Space n → ℝ}
    (T : OneForm n →L[ℂ] OneForm n) (hT : ∀ c q, InversePermittivity ε c q ↔ q = T c)
    {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hTbound : ∀ c, b * ‖c‖ ^ 2 ≤ (inner ℂ c (T c)).re) : RealResolvent ε (-t) := by
  have hTpos (c : OneForm n) : 0 ≤ (inner ℂ c (T c)).re :=
    (mul_nonneg hb.le (sq_nonneg _)).trans (hTbound c)
  have hnorm {u f : ClosedTwoForm n} (h : ShiftedGraph ε (-t) u f) :
      ‖u‖ ≤ t⁻¹ * ‖f‖ := shiftedGraph_neg_norm_le_of_multiplier T hT hTpos ht h
  apply (realResolvent_iff_solve_estimate ε (-t)).2
  refine ⟨fun f => ?_, t⁻¹, (inv_pos.mpr ht).le, fun _ _ => hnorm⟩
  obtain ⟨u, hu⟩ := exists_magnetic_variational T ht hb hTbound f.val
  obtain ⟨U, _, hU⟩ := shiftedGraph_of_magnetic_variational T hT ht f u hu
  refine ⟨U, hU, fun v hv => ?_⟩
  have hd : ShiftedGraph ε (-t) (v - U) 0 := by
    simpa [sub_eq_add_neg] using hv.add (hU.smul (-1))
  have e := hnorm hd
  simp only [norm_zero, mul_zero, norm_le_zero_iff] at e
  exact sub_eq_zero.mp e

theorem magneticGraph_symmetric_of_multiplier {ε : Space n → ℝ}
    (T : OneForm n →L[ℂ] OneForm n) (hT : ∀ c q, InversePermittivity ε c q ↔ q = T c)
    (hTs : IsSelfAdjoint T) {u f v g : ClosedTwoForm n}
    (hu : MagneticGraph ε u f) (hv : MagneticGraph ε v g) : inner ℂ u g = inner ℂ f v := by
  obtain ⟨c, q, hc, hq, hf⟩ := hu
  obtain ⟨d, r, hd, hr, hg⟩ := hv
  obtain rfl := (hT c q).1 hq
  obtain rfl := (hT d r).1 hr
  have e1 := weakExterior_green hg hc ((mem_closedTwoFormSpace_iff _).1 u.property).1
  have e2 := weakExterior_green hf hd ((mem_closedTwoFormSpace_iff _).1 v.property).1
  change inner ℂ u g = 2 * inner ℂ c (T d) at e1
  change inner ℂ v f = 2 * inner ℂ d (T c) at e2
  calc
    inner ℂ u g = 2 * inner ℂ c (T d) := e1
    _ = 2 * inner ℂ (T c) d :=
      congrArg (fun z : ℂ => 2 * z) ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hTs c d).symm)
    _ = inner ℂ f v := by simpa only [map_mul, map_ofNat, ← starRingEnd_apply, inner_conj_symm]
      using (congrArg (starRingEnd ℂ) e2).symm

theorem exists_positive_resolvent_neg_of_multiplier {ε : Space n → ℝ}
    (T : OneForm n →L[ℂ] OneForm n) (hT : ∀ c q, InversePermittivity ε c q ↔ q = T c)
    (hTs : IsSelfAdjoint T) {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hTbound : ∀ c, b * ‖c‖ ^ 2 ≤ (inner ℂ c (T c)).re) :
    ∃ R : ClosedTwoForm n →L[ℂ] ClosedTwoForm n, R.IsPositive ∧
      (∀ u f, ShiftedGraph ε (-t) u f ↔ R f = u) := by
  have hTpos (c : OneForm n) : 0 ≤ (inner ℂ c (T c)).re :=
    (mul_nonneg hb.le (sq_nonneg _)).trans (hTbound c)
  obtain ⟨R, hR⟩ := realResolvent_neg_of_multiplier T hT ht hb hTbound
  have hg (f : ClosedTwoForm n) : ShiftedGraph ε (-t) (R f) f := (hR _ _).2 rfl
  refine ⟨R, ContinuousLinearMap.isPositive_def'.mpr ⟨?_, ?_⟩, hR⟩
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    have e := magneticGraph_symmetric_of_multiplier T hT hTs (hg f) (hg g)
    have hreal : starRingEnd ℂ ((-t : ℝ) : ℂ) = ((-t : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hreal] at e
    exact add_right_cancel e
  · intro f
    exact (mul_nonneg ht.le (sq_nonneg _)).trans
      (shiftedGraph_neg_quadratic_bound_of_multiplier T hT hTpos (hg f))


private theorem reciprocal_bound_right (ε : Space n →ᵇ ℝ) {m M : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (hM : ∀ x, ε x ≤ M) (c : OneForm n) :
    M⁻¹ * ‖c‖ ^ 2 ≤ (inner ℂ c (fieldMultiplier (reciprocalCoefficient ε hm hε) c)).re := by
  have hsym : inner ℂ (fieldMultiplier (reciprocalCoefficient ε hm hε) c) c =
      inner ℂ c (fieldMultiplier (reciprocalCoefficient ε hm hε) c) :=
    (fieldMultiplier_isSelfAdjoint (reciprocalCoefficient ε hm hε)).isSymmetric c c
  rw [← hsym]
  exact (reciprocal_quadratic_bounds ε hm hε hM c).1

/-- Every strictly negative squared frequency lies in the real resolvent
for a bounded continuous uniformly positive dielectric. -/
theorem realResolvent_neg_of_uniform_lower_bound (ε : Space n →ᵇ ℝ) {m t : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (ht : 0 < t) : RealResolvent ε (-t) := by
  have hM (x : Space n) : ε x ≤ ‖ε‖ := (le_abs_self _).trans (ε.norm_coe_le_norm x)
  have hMpos : 0 < ‖ε‖ := (hm.trans_le (hε 0)).trans_le (hM 0)
  exact realResolvent_neg_of_multiplier (fieldMultiplier (reciprocalCoefficient ε hm hε))
    (inversePermittivity_iff_reciprocal ε hm hε) ht (inv_pos.mpr hMpos)
    (reciprocal_bound_right ε hm hε hM)

theorem realResolvent_neg_one_of_uniform_lower_bound (ε : Space n →ᵇ ℝ) {m : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) : RealResolvent ε (-1) :=
  realResolvent_neg_of_uniform_lower_bound ε hm hε zero_lt_one

/-- The resolvent inverse at a strictly negative shift is a positive
bounded operator on the closed magnetic two-form Hilbert space. -/
theorem exists_positive_resolvent_neg (ε : Space n →ᵇ ℝ) {m t : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (ht : 0 < t) :
    ∃ R : ClosedTwoForm n →L[ℂ] ClosedTwoForm n, R.IsPositive ∧
      (∀ u f, ShiftedGraph ε (-t) u f ↔ R f = u) := by
  have hM (x : Space n) : ε x ≤ ‖ε‖ := (le_abs_self _).trans (ε.norm_coe_le_norm x)
  have hMpos : 0 < ‖ε‖ := (hm.trans_le (hε 0)).trans_le (hM 0)
  exact exists_positive_resolvent_neg_of_multiplier
    (fieldMultiplier (reciprocalCoefficient ε hm hε))
    (inversePermittivity_iff_reciprocal ε hm hε)
    (fieldMultiplier_isSelfAdjoint (reciprocalCoefficient ε hm hε)) ht
    (inv_pos.mpr hMpos) (reciprocal_bound_right ε hm hε hM)

theorem exists_positive_resolvent_neg_one (ε : Space n →ᵇ ℝ) {m : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) :
    ∃ R : ClosedTwoForm n →L[ℂ] ClosedTwoForm n, R.IsPositive ∧
      (∀ u f, ShiftedGraph ε (-1) u f ↔ R f = u) :=
  exists_positive_resolvent_neg ε hm hε zero_lt_one

private theorem measurable_reciprocal_multiplier {ε : Space n → ℝ} {m M : ℝ}
    (hε : Measurable ε) (hm : 0 < m) (hlo : ∀ x, m ≤ ε x) (hhi : ∀ x, ε x ≤ M) :
    ∃ T : OneForm n →L[ℂ] OneForm n,
      (∀ c q, InversePermittivity ε c q ↔ q = T c) ∧ IsSelfAdjoint T ∧
      ∀ c, M⁻¹ * ‖c‖ ^ 2 ≤ (inner ℂ c (T c)).re := by
  classical
  let Q (c : OneForm n) : OneForm n := (exists_inversePermittivity hε hm hlo c).choose
  have hQ (c : OneForm n) : InversePermittivity ε c (Q c) :=
    (exists_inversePermittivity hε hm hlo c).choose_spec.1
  let L : OneForm n →ₗ[ℂ] OneForm n :=
    { toFun := Q
      map_add' := fun u v => (hQ _).unique ((hQ u).add (hQ v))
      map_smul' := fun a u => (hQ _).unique ((hQ u).smul a) }
  let T := L.mkContinuous m⁻¹ (fun c => (hQ c).norm_le hm hlo)
  have hT (c : OneForm n) : InversePermittivity ε c (T c) := hQ c
  refine ⟨T, (fun c q => ⟨fun h => h.unique (hT c), fun h => h ▸ hT c⟩), ?_, ?_⟩
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    simp only [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hT u i, hT v i] with x hu hv
    change inner ℂ (T u i x) (v i x) = inner ℂ (u i x) (T v i x)
    rw [hu, hv, ← Complex.ofReal_inv]
    simp [RCLike.inner_apply, mul_comm, mul_left_comm, mul_assoc]
  · intro c
    rw [PiLp.inner_apply, Complex.re_sum, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hnorm : (inner ℂ (c i) (c i)).re = ‖c i‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (c i)
    rw [← hnorm, L2.inner_def, L2.inner_def]
    change M⁻¹ * RCLike.re (∫ x, inner ℂ (c i x) (c i x)) ≤
      RCLike.re (∫ x, inner ℂ (c i x) (T c i x))
    have hcc := L2.integrable_inner (𝕜 := ℂ) (c i) (c i)
    have hcT := L2.integrable_inner (𝕜 := ℂ) (c i) (T c i)
    rw [← integral_re hcc, ← integral_re hcT, ← integral_const_mul]
    refine integral_mono_ae (hcc.re.const_mul _) (hcT.re) ?_
    filter_upwards [hT c i] with x hx
    change M⁻¹ * (inner ℂ (c i x) (c i x)).re ≤ (inner ℂ (c i x) (T c i x)).re
    rw [hx, ← Complex.ofReal_inv, ← smul_eq_mul (((ε x)⁻¹ : ℝ) : ℂ) (c i x),
      inner_smul_right, Complex.re_ofReal_mul]
    have hnorm : (inner ℂ (c i x) (c i x)).re = ‖c i x‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (c i x)
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (hm.trans_le (hlo x)) (hhi x)) (sq_nonneg _)

/-- Every negative squared frequency has a positive bounded inverse even for
measurable two-sided uniformly bounded scalar permittivity. -/
theorem exists_positive_resolvent_neg_of_measurable {ε : Space n → ℝ} {m M t : ℝ}
    (hε : Measurable ε) (hm : 0 < m) (hlo : ∀ x, m ≤ ε x) (hhi : ∀ x, ε x ≤ M)
    (ht : 0 < t) : ∃ R : ClosedTwoForm n →L[ℂ] ClosedTwoForm n, R.IsPositive ∧
      (∀ u f, ShiftedGraph ε (-t) u f ↔ R f = u) := by
  obtain ⟨T, hT, hTs, hTbound⟩ := measurable_reciprocal_multiplier hε hm hlo hhi
  have hM : 0 < M := (hm.trans_le (hlo 0)).trans_le (hhi 0)
  exact exists_positive_resolvent_neg_of_multiplier T hT hTs ht (inv_pos.mpr hM) hTbound

theorem realResolvent_neg_of_measurable {ε : Space n → ℝ} {m M t : ℝ}
    (hε : Measurable ε) (hm : 0 < m) (hlo : ∀ x, m ≤ ε x) (hhi : ∀ x, ε x ≤ M)
    (ht : 0 < t) : RealResolvent ε (-t) := by
  obtain ⟨R, _, hR⟩ := exists_positive_resolvent_neg_of_measurable hε hm hlo hhi ht
  exact ⟨R, hR⟩

end MaxwellND
