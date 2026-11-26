import MaxwellND.Apriori
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Compact Schwartz core for the whole-space exterior graphs -/

noncomputable section

namespace MaxwellND

open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal BoundedContinuousFunction SchwartzMap InnerProductSpace

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1500000

variable {n : ℕ}

abbrev OneFormTest (n : ℕ) := Fin n → Test n
abbrev TwoFormTest (n : ℕ) := (Fin n × Fin n) → Test n

def testOneForm (φ : OneFormTest n) : OneForm n :=
  WithLp.toLp 2 (fun i => (φ i).toLp 2 volume)

def testTwoForm (ψ : TwoFormTest n) : TwoForm n :=
  WithLp.toLp 2 (fun ij => (ψ ij).toLp 2 volume)

def testExterior (φ : OneFormTest n) : TwoForm n :=
  WithLp.toLp 2 (fun ij => (partialTest ij.1 (φ ij.2)).toLp 2 volume -
    (partialTest ij.2 (φ ij.1)).toLp 2 volume)

def testCodifferential (ψ : TwoFormTest n) : OneForm n :=
  WithLp.toLp 2 (fun j => -∑ i, (partialTest i (ψ (i,j))).toLp 2 volume)

def AlternatingTest (ψ : TwoFormTest n) : Prop :=
  ∀ i j, ψ (i,j) = -ψ (j,i)

theorem testTwoForm_alternating {ψ : TwoFormTest n} (hψ : AlternatingTest ψ) :
    ∀ i j, testTwoForm ψ (i,j) = -testTwoForm ψ (j,i) := by
  intro i j
  change (ψ (i,j)).toLp 2 volume = -(ψ (j,i)).toLp 2 volume
  rw [hψ i j]
  exact (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_neg _

private theorem test_inner_partial (i : Fin n) (φ ψ : Test n) :
    inner ℂ (φ.toLp 2 volume) ((partialTest i ψ).toLp 2 volume) =
    -inner ℂ ((partialTest i φ).toLp 2 volume) (ψ.toLp 2 volume) := by
  rw [SchwartzMap.inner_toL2_toL2_eq φ (partialTest i ψ) volume,
    SchwartzMap.inner_toL2_toL2_eq (partialTest i φ) ψ volume]
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have e := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := volume) φ ψ B (Pi.single i 1)
  simpa only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    Complex.conjCLE_apply, RCLike.inner_apply, mul_comm] using e

theorem weakExterior_testOneForm (φ : OneFormTest n) :
    WeakExterior (testOneForm φ) (testExterior φ) := by
  intro i j ψ
  change inner ℂ (ψ.toLp 2 volume) (_ - _) =
    inner ℂ ((partialTest j ψ).toLp 2 volume) ((φ i).toLp 2 volume) -
    inner ℂ ((partialTest i ψ).toLp 2 volume) ((φ j).toLp 2 volume)
  rw [inner_sub_right, test_inner_partial, test_inner_partial]
  abel

theorem weakCodifferential_testTwoForm (ψ : TwoFormTest n) :
    WeakCodifferential (testTwoForm ψ) (testCodifferential ψ) := by
  intro j φ
  change inner ℂ (φ.toLp 2 volume) (-∑ i, (partialTest i (ψ (i,j))).toLp 2 volume) =
    ∑ i, inner ℂ ((partialTest i φ).toLp 2 volume) ((ψ (i,j)).toLp 2 volume)
  simp only [inner_neg_right, inner_sum, test_inner_partial, Finset.sum_neg_distrib, neg_neg]

/-- The graph of the weak exterior derivative on one-forms. -/
def exteriorGraph (n : ℕ) : Submodule ℂ (WithLp 2 (OneForm n × TwoForm n)) where
  carrier := {p | WeakExterior p.fst p.snd}
  zero_mem' := WeakExterior.zero
  add_mem' := fun h g => h.add g
  smul_mem' := fun a _ h => h.smul a

abbrev HExterior (n : ℕ) := ↥(exteriorGraph n)

theorem isClosed_exteriorGraph :
    IsClosed (exteriorGraph n : Set (WithLp 2 (OneForm n × TwoForm n))) := by
  have h : IsClosed {p : OneForm n × TwoForm n | WeakExterior p.1 p.2} := by
    unfold WeakExterior
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun φ =>
      isClosed_eq ?_ ?_
    · exact continuous_const.inner ((PiLp.continuous_apply 2 _ (i,j)).comp continuous_snd)
    · exact (continuous_const.inner ((PiLp.continuous_apply 2 _ i).comp continuous_fst)).sub
        (continuous_const.inner ((PiLp.continuous_apply 2 _ j).comp continuous_fst))
  exact h.preimage (WithLp.prod_continuous_ofLp 2 (OneForm n) (TwoForm n))

instance : CompleteSpace (HExterior n) := isClosed_exteriorGraph.isComplete.completeSpace_coe

def electricField : HExterior n →L[ℂ] OneForm n :=
  (WithLp.fstL 2 ℂ (OneForm n) (TwoForm n)).comp (exteriorGraph n).subtypeL

def electricExterior : HExterior n →L[ℂ] TwoForm n :=
  (WithLp.sndL 2 ℂ (OneForm n) (TwoForm n)).comp (exteriorGraph n).subtypeL

theorem hExterior_weak (u : HExterior n) :
    WeakExterior (electricField u) (electricExterior u) := u.property

def hExteriorOfWeak {E : OneForm n} {F : TwoForm n} (h : WeakExterior E F) : HExterior n :=
  ⟨WithLp.toLp 2 (E,F), h⟩

def hCodifferentialOfWeak {B : TwoForm n} {C : OneForm n}
    (hB : ∀ i j, B (i,j) = -B (j,i)) (h : WeakCodifferential B C) : HCodifferential n :=
  ⟨WithLp.toLp 2 (B,C), hB, h⟩

def schwartzExteriorGraph (φ : OneFormTest n) : HExterior n :=
  hExteriorOfWeak (weakExterior_testOneForm φ)

def schwartzCodifferentialGraph (ψ : TwoFormTest n) (hψ : AlternatingTest ψ) :
    HCodifferential n :=
  hCodifferentialOfWeak (testTwoForm_alternating hψ) (weakCodifferential_testTwoForm ψ)

theorem electricField_injective : Function.Injective (electricField (n := n)) := by
  intro u v he
  have hd : electricExterior u = electricExterior v :=
    ((he ▸ hExterior_weak u) : WeakExterior (electricField v) (electricExterior u)).unique
      (hExterior_weak v)
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext he hd

theorem magneticField_injective : Function.Injective (magneticField (n := n)) := by
  intro u v hB
  have hC : magneticCodifferential u = magneticCodifferential v :=
    ((hB ▸ hCodifferential_weak u) :
      WeakCodifferential (magneticField v) (magneticCodifferential u)).unique
        (hCodifferential_weak v)
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext hB hC

private theorem testToLp_zero : (0 : Test n).toLp 2 volume = 0 :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_zero

private theorem partialTest_zero (i : Fin n) : partialTest i 0 = 0 := by
  simp [partialTest]

private theorem partialTest_sub (i : Fin n) (φ ψ : Test n) :
    partialTest i (φ - ψ) = partialTest i φ - partialTest i ψ := by
  simp [partialTest]

private theorem testToLp_sub (φ ψ : Test n) :
    (φ - ψ).toLp 2 volume = φ.toLp 2 volume - ψ.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_sub _ _

private def oneTestSlot (i : Fin n) (ψ : Test n) : OneFormTest n :=
  fun j => if j = i then ψ else 0

private def twoTestSlot (i j : Fin n) (ψ : Test n) : TwoFormTest n :=
  fun ab => if ab = (i,j) then ψ else 0

private def skewTestSlot (i j : Fin n) (ψ : Test n) : TwoFormTest n :=
  twoTestSlot i j ψ - twoTestSlot j i ψ

private theorem skewTestSlot_alternating (i j : Fin n) (ψ : Test n) :
    AlternatingTest (skewTestSlot i j ψ) := by
  intro a b
  simp only [skewTestSlot, twoTestSlot, Pi.sub_apply, Prod.mk.injEq, neg_sub, and_comm]

private theorem inner_testOneForm_slot (i : Fin n) (ψ : Test n) (E : OneForm n) :
    inner ℂ (testOneForm (oneTestSlot i ψ)) E = testPairing ψ (E i) := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [testOneForm, oneTestSlot, testPairing]
  · intro j _ hj
    simp [testOneForm, oneTestSlot, hj, testToLp_zero]
  · simp

private theorem inner_testTwoForm_slot (i j : Fin n) (ψ : Test n) (B : TwoForm n) :
    inner ℂ (testTwoForm (twoTestSlot i j ψ)) B = testPairing ψ (B (i,j)) := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single (i,j)]
  · simp [testTwoForm, twoTestSlot, testPairing]
  · intro ab _ hab
    simp [testTwoForm, twoTestSlot, hab, testToLp_zero]
  · simp

private theorem inner_if_left (P : Prop) [Decidable P] (u v : ScalarL2 n) :
    inner ℂ (if P then u else 0) v = if P then inner ℂ u v else 0 := by
  split <;> simp_all

private theorem inner_testExterior_slot (i : Fin n) (ψ : Test n) (B : TwoForm n)
    (hB : ∀ a b, B (a,b) = -B (b,a)) :
    inner ℂ (testExterior (oneTestSlot i ψ)) B =
      2 * ∑ a, testPairing (partialTest a ψ) (B (a,i)) := by
  classical
  have h (j k : Fin n) : (partialTest j (oneTestSlot i ψ k)).toLp 2 volume =
      if k = i then (partialTest j ψ).toLp 2 volume else 0 := by
    by_cases hk : k = i <;> simp [oneTestSlot, hk, partialTest_zero, testToLp_zero]
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  change (∑ a, ∑ b, inner ℂ
    ((partialTest a (oneTestSlot i ψ b)).toLp 2 volume -
      (partialTest b (oneTestSlot i ψ a)).toLp 2 volume) (B (a,b))) = _
  simp only [inner_sub_left, h, inner_if_left, Finset.sum_sub_distrib]
  have hswap :
      (∑ a : Fin n, ∑ b : Fin n, if a = i then inner ℂ ((partialTest b ψ).toLp 2 volume) (B (a,b)) else 0) =
        ∑ b : Fin n, inner ℂ ((partialTest b ψ).toLp 2 volume) (B (i,b)) := by
    rw [Finset.sum_comm]
    simp
  rw [hswap]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [testPairing]
  have he (a : Fin n) : inner ℂ ((partialTest a ψ).toLp 2 volume) (B (i,a)) =
      -inner ℂ ((partialTest a ψ).toLp 2 volume) (B (a,i)) := by
    rw [hB i a, inner_neg_right]
  simp only [he, Finset.sum_neg_distrib]
  ring

private theorem testTwoForm_sub (ψ φ : TwoFormTest n) :
    testTwoForm (ψ - φ) = testTwoForm ψ - testTwoForm φ := by
  apply PiLp.ext
  intro ij
  exact testToLp_sub _ _

private theorem testCodifferential_sub (ψ φ : TwoFormTest n) :
    testCodifferential (ψ - φ) = testCodifferential ψ - testCodifferential φ := by
  apply PiLp.ext
  intro j
  change -(∑ i, (partialTest i (ψ (i,j) - φ (i,j))).toLp 2 volume) =
    -(∑ i, (partialTest i (ψ (i,j))).toLp 2 volume) -
    -(∑ i, (partialTest i (φ (i,j))).toLp 2 volume)
  simp only [partialTest_sub, testToLp_sub, Finset.sum_sub_distrib]
  abel

private theorem inner_testCodifferential_slot (i j : Fin n) (ψ : Test n) (E : OneForm n) :
    inner ℂ (testCodifferential (twoTestSlot i j ψ)) E =
      -testPairing (partialTest i ψ) (E j) := by
  classical
  have h (a b : Fin n) : (partialTest a (twoTestSlot i j ψ (a,b))).toLp 2 volume =
      if b = j then (if a = i then (partialTest i ψ).toLp 2 volume else 0) else 0 := by
    by_cases ha : a = i <;> by_cases hb : b = j <;>
      simp [twoTestSlot, partialTest_zero, testToLp_zero, Prod.mk.injEq, ha, hb]
  rw [PiLp.inner_apply]
  change (∑ b, inner ℂ (-∑ a, (partialTest a (twoTestSlot i j ψ (a,b))).toLp 2 volume) (E b)) = _
  simp only [h, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const_zero, inner_neg_left, inner_if_left]
  simp [Finset.sum_neg_distrib, testPairing]

private theorem inner_testTwoForm_skewSlot (i j : Fin n) (ψ : Test n) (B : TwoForm n)
    (hB : ∀ a b, B (a,b) = -B (b,a)) :
    inner ℂ (testTwoForm (skewTestSlot i j ψ)) B = 2 * testPairing ψ (B (i,j)) := by
  rw [skewTestSlot, testTwoForm_sub, inner_sub_left, inner_testTwoForm_slot,
    inner_testTwoForm_slot, hB j i, testPairing_neg]
  ring

private theorem inner_testCodifferential_skewSlot (i j : Fin n) (ψ : Test n)
    (E : OneForm n) : inner ℂ (testCodifferential (skewTestSlot i j ψ)) E =
      testPairing (partialTest j ψ) (E i) - testPairing (partialTest i ψ) (E j) := by
  rw [skewTestSlot, testCodifferential_sub, inner_sub_left, inner_testCodifferential_slot,
    inner_testCodifferential_slot]
  ring

def alternatingTestSpace (n : ℕ) : Submodule ℂ (TwoFormTest n) where
  carrier := {ψ | AlternatingTest ψ}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro B F hB hF i j
    change AlternatingTest B at hB
    change AlternatingTest F at hF
    change B (i,j) + F (i,j) = -(B (j,i) + F (j,i))
    rw [hB i j, hF i j, neg_add]
  smul_mem' := by
    intro a B hB i j
    change AlternatingTest B at hB
    change a • B (i,j) = -(a • B (j,i))
    rw [hB i j, smul_neg]

def schwartzExteriorLinear : OneFormTest n →ₗ[ℂ] HExterior n where
  toFun := schwartzExteriorGraph
  map_add' φ ψ := by
    apply electricField_injective
    rw [map_add]
    apply PiLp.ext
    intro i
    exact (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add (φ i) (ψ i)
  map_smul' a φ := by
    apply electricField_injective
    rw [map_smul]
    apply PiLp.ext
    intro i
    exact (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul a (φ i)

def schwartzCodifferentialLinear : alternatingTestSpace n →ₗ[ℂ] HCodifferential n where
  toFun ψ := schwartzCodifferentialGraph ψ.val ψ.property
  map_add' φ ψ := by
    apply magneticField_injective
    rw [map_add]
    apply PiLp.ext
    intro ij
    exact (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add (φ.val ij) (ψ.val ij)
  map_smul' a φ := by
    apply magneticField_injective
    rw [map_smul]
    apply PiLp.ext
    intro ij
    exact (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul a (φ.val ij)


private theorem denseRange_image_of_orthogonal {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : F → E) (hzero : 0 ∈ range L)
    (hadd : ∀ v w, L v + L w ∈ range L)
    (hsmul : ∀ (a : ℂ) v, a • L v ∈ range L)
    (h : ∀ u, (∀ v, inner ℂ (L v) u = 0) → u = 0) : DenseRange L := by
  let S : Submodule ℂ E :=
    { carrier := range L
      zero_mem' := hzero
      add_mem' := by rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact hadd v w
      smul_mem' := by rintro a _ ⟨v, rfl⟩; exact hsmul a v }
  change Dense (S : Set E)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply (Submodule.topologicalClosure_eq_top_iff (K := S)).mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  exact h u (fun v => hu _ ⟨v, rfl⟩)

/-- Testing the exterior graph against one-slot Schwartz fields already
determines the orthogonal complement of the full smooth graph. -/
theorem denseRange_schwartzExteriorLinear :
    DenseRange (schwartzExteriorLinear (n := n)) := by
  let L := schwartzExteriorLinear (n := n)
  refine denseRange_image_of_orthogonal (fun v => L v) ⟨0, L.map_zero⟩
    (fun v w => ⟨v + w, L.map_add v w⟩) (fun a v => ⟨a • v, L.map_smul a v⟩) ?_
  intro u hu
  have hd := hExterior_weak u
  have hAlt := hd.closed.1
  have hδ : WeakCodifferential (electricExterior u)
      (-(((1 / 2 : ℝ) : ℂ) • electricField u)) := by
    intro i ψ
    have e := hu (oneTestSlot i ψ)
    change inner ℂ (testOneForm (oneTestSlot i ψ)) (electricField u) +
      inner ℂ (testExterior (oneTestSlot i ψ)) (electricExterior u) = 0 at e
    rw [inner_testOneForm_slot, inner_testExterior_slot _ _ _ hAlt] at e
    simp only [PiLp.neg_apply, PiLp.smul_apply, testPairing_neg, testPairing_smul]
    push_cast
    linear_combination -(1/2 : ℂ) * e
  have e := weakExterior_green hd hδ hAlt
  rw [inner_neg_left, inner_smul_left, Complex.conj_ofReal] at e
  have hr := congrArg Complex.re e
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hr
  have h1 : (inner ℂ (electricField u) (electricField u)).re = ‖electricField u‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h2 : (inner ℂ (electricExterior u) (electricExterior u)).re =
      ‖electricExterior u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  norm_num [Complex.mul_re, h1, h2] at hr
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hr
  apply norm_eq_zero.mp
  have hn : ‖u‖ ^ 2 = ‖electricField u‖ ^ 2 + ‖electricExterior u‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 u.val
  exact sq_eq_zero_iff.mp (by linarith : ‖u‖ ^ 2 = 0)

/-- Alternating two-slot tests determine the orthogonal complement of the
codifferential graph, with the ordered-pair normalization. -/
theorem denseRange_schwartzCodifferentialLinear :
    DenseRange (schwartzCodifferentialLinear (n := n)) := by
  let L := schwartzCodifferentialLinear (n := n)
  refine denseRange_image_of_orthogonal (fun v => L v) ⟨0, L.map_zero⟩
    (fun v w => ⟨v + w, L.map_add v w⟩) (fun a v => ⟨a • v, L.map_smul a v⟩) ?_
  intro u hu
  have hAlt := hCodifferential_alternating u
  have hd : WeakExterior (magneticCodifferential u) (-((2 : ℂ) • magneticField u)) := by
    intro i j ψ
    let φ : alternatingTestSpace n := ⟨skewTestSlot i j ψ, skewTestSlot_alternating i j ψ⟩
    have e := hu φ
    change inner ℂ (testTwoForm (skewTestSlot i j ψ)) (magneticField u) +
      inner ℂ (testCodifferential (skewTestSlot i j ψ)) (magneticCodifferential u) = 0 at e
    rw [inner_testTwoForm_skewSlot _ _ _ _ hAlt, inner_testCodifferential_skewSlot] at e
    simp only [PiLp.neg_apply, PiLp.smul_apply, testPairing_neg, testPairing_smul]
    linear_combination -e
  have e := weakExterior_green hd (hCodifferential_weak u) hAlt
  rw [inner_neg_right, inner_smul_right _ _ (2 : ℂ)] at e
  have hr := congrArg Complex.re e
  have h1 : (inner ℂ (magneticField u) (magneticField u)).re = ‖magneticField u‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h2 : (inner ℂ (magneticCodifferential u) (magneticCodifferential u)).re =
      ‖magneticCodifferential u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  norm_num [Complex.mul_re, h1, h2] at hr
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hr
  apply norm_eq_zero.mp
  exact sq_eq_zero_iff.mp (by linarith [hCodifferential_norm_sq u] : ‖u‖ ^ 2 = 0)


section Cutoff

variable {d : ℕ}

private def baseCutoff : ContDiffBump (0 : (Space d)) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private def cutoffScale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem cutoffScale_pos (n : ℕ) : 0 < cutoffScale n :=
  inv_pos.mpr (by positivity)

private theorem cutoffScale_le_one (n : ℕ) : cutoffScale n ≤ 1 := by
  unfold cutoffScale
  rw [inv_le_one₀ (by positivity)]
  exact le_add_of_nonneg_left (by positivity)

private def cutoff (n : ℕ) : (Space d) → ℝ := baseCutoff (d := d) ∘ fun x : (Space d) => cutoffScale n • x

private theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutoff (d := d) n) :=
  (baseCutoff (d := d)).contDiff.comp (contDiff_const_smul (cutoffScale n))

private theorem cutoff_support (n : ℕ) : HasCompactSupport (cutoff (d := d) n) :=
  (baseCutoff (d := d)).hasCompactSupport.comp_homeomorph
    (Homeomorph.smulOfNeZero _ (cutoffScale_pos n).ne')

private def cutoffTest (n : ℕ) (f : (Test d)) : (Test d) :=
  ((cutoff_support (d := d) n).smul_right (f' := (f : (Space d) → ℂ))).toSchwartzMap
    ((cutoff_smooth (d := d) n).smul (f.smooth ⊤))

private theorem cutoffTest_support (n : ℕ) (f : (Test d)) :
    HasCompactSupport (cutoffTest n f : (Space d) → ℂ) :=
  (cutoff_support (d := d) n).smul_right

private theorem cutoff_abs_sub_one (n : ℕ) (x : (Space d)) : |cutoff (d := d) n x - 1| ≤ 1 := by
  have hl : 0 ≤ cutoff (d := d) n x := (baseCutoff (d := d)).nonneg
  have hu : cutoff (d := d) n x ≤ 1 := (baseCutoff (d := d)).le_one
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith

private theorem eventually_cutoff_locally_one (x : (Space d)) :
    ∀ᶠ n : ℕ in atTop, cutoff (d := d) n =ᶠ[𝓝 x] 1 := by
  have hN : ∀ᶠ n : ℕ in atTop, ‖x‖ ≤ (n : ℝ) :=
    tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) ‖x‖
  filter_upwards [hN] with n hn
  have hball : cutoffScale n • x ∈ Metric.ball (0 : (Space d)) (baseCutoff (d := d)).rIn := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (cutoffScale_pos n)]
    change ((n : ℝ) + 1)⁻¹ * ‖x‖ < 1
    rw [← div_eq_inv_mul, div_lt_one (by positivity)]
    linarith
  exact ((baseCutoff (d := d)).eventuallyEq_one_of_mem_ball hball).comp_tendsto
    (continuous_const_smul (cutoffScale n)).continuousAt

private theorem cutoff_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x : (Space d), ‖fderiv ℝ (cutoff (d := d) n) x‖ ≤ C := by
  have hcont : Continuous (fun x : (Space d) => ‖fderiv ℝ (baseCutoff : (Space d) → ℝ) x‖) :=
    ((baseCutoff (d := d)).contDiff.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm
  obtain ⟨x₀, hx₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport
    ((baseCutoff (d := d)).hasCompactSupport.fderiv (𝕜 := ℝ)).norm
  refine ⟨‖fderiv ℝ (baseCutoff : (Space d) → ℝ) x₀‖, norm_nonneg _, fun n x => ?_⟩
  have hdiff : DifferentiableAt ℝ (fun x : (Space d) => cutoffScale n • x) x :=
    show DifferentiableAt ℝ (cutoffScale n • (id : (Space d) → (Space d))) x from
      differentiableAt_id.const_smul _
  have hb : DifferentiableAt ℝ (baseCutoff : (Space d) → ℝ) (cutoffScale n • x) :=
    ((baseCutoff (d := d)).contDiff.differentiable (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).differentiableAt
  unfold cutoff
  rw [fderiv_comp x hb hdiff]
  change ‖(fderiv ℝ (baseCutoff : (Space d) → ℝ) (cutoffScale n • x)).comp
    (fderiv ℝ (cutoffScale n • (id : (Space d) → (Space d))) x)‖ ≤ _
  rw [fderiv_const_smul differentiableAt_id, fderiv_id]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ ‖fderiv ℝ (baseCutoff : (Space d) → ℝ) (cutoffScale n • x)‖ * 1 := by
      gcongr
      exact (norm_smul_le _ _).trans (by
        rw [Real.norm_eq_abs, abs_of_pos (cutoffScale_pos n)]
        exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (cutoffScale_pos n).le).trans
          (by simpa using cutoffScale_le_one n))
    _ ≤ _ := by simpa using hx₀ (cutoffScale n • x)

private theorem tendsto_scalar_toLp_of_domination (u : ℕ → (Test d)) (f : (Test d))
    (g : (Space d) → ℝ) (hg : MemLp g 2 volume)
    (hbound : ∀ n x, ‖u n x - f x‖ ≤ ‖g x‖)
    (heq : ∀ x, ∀ᶠ n : ℕ in atTop, u n x = f x) :
    Tendsto (fun n => (u n).toLp 2 volume) atTop (𝓝 (f.toLp 2 volume)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (u n : (Space d) → ℂ))
    (fun n => (u n).memLp 2 volume) (f : (Space d) → ℂ) (f.memLp 2 volume)).mpr
  have hfin : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ := by
    intro htop
    have hk := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hk
    simp only [ENNReal.toReal_ofNat] at hk
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hk
    exact (lt_irrefl _ hk)
  have hdct : Tendsto (fun n => ∫⁻ x, ‖u n x - f x‖ₑ ^ (2 : ℝ) ∂volume)
      atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := (volume : Measure (Space d)))]
    apply tendsto_lintegral_of_dominated_convergence (fun x => ‖g x‖ₑ ^ (2 : ℝ))
    · intro n
      exact (ENNReal.continuous_rpow_const.comp ((u n).continuous.sub f.continuous).enorm).measurable
    · intro n
      exact ae_of_all _ fun x =>
        ENNReal.rpow_le_rpow (by simpa only [enorm_le_iff_norm_le] using hbound n x) (by norm_num)
    · exact hfin
    · exact ae_of_all _ fun x => tendsto_const_nhds.congr' (by
        filter_upwards [heq x] with n hn
        simp [hn])
  simp only [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), ENNReal.toReal_ofNat, Pi.sub_apply]
  simpa only [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] using
    (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hdct

private theorem cutoffTest_tendsto (f : (Test d)) :
    Tendsto (fun n => (cutoffTest n f).toLp 2 volume) atTop (𝓝 (f.toLp 2 volume)) := by
  apply tendsto_scalar_toLp_of_domination _ f (fun x => ‖f x‖) ((f.memLp 2 volume).norm)
  · intro n x
    change ‖cutoff (d := d) n x • f x - f x‖ ≤ ‖‖f x‖‖
    have hsub : cutoff (d := d) n x • f x - f x = (cutoff (d := d) n x - 1) • f x := by
      rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, norm_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_abs_sub_one n x)
  · intro x
    filter_upwards [eventually_cutoff_locally_one x] with n h
    change cutoff (d := d) n x • f x = f x
    rw [h.eq_of_nhds]
    exact one_smul ℝ _

private theorem partial_cutoffTest_tendsto (i : Fin d) (f : (Test d)) :
    Tendsto (fun n => (partialTest i (cutoffTest n f)).toLp 2 volume) atTop
      (𝓝 ((partialTest i f).toLp 2 volume)) := by
  obtain ⟨C, hC, hderiv⟩ := cutoff_fderiv_bound (d := d)
  let e : (Space d) := Pi.single i 1
  let g : (Space d) → ℝ := fun x => ‖partialTest i f x‖ + (C * ‖e‖) * ‖f x‖
  have hg : MemLp g 2 volume :=
    (((partialTest i f).memLp 2 volume).norm).add ((f.memLp 2 volume).norm.const_mul _)
  apply tendsto_scalar_toLp_of_domination _ _ g hg
  · intro n x
    change ‖fderiv ℝ (cutoff (d := d) n • (f : (Space d) → ℂ)) x e - fderiv ℝ (f : (Space d) → ℂ) x e‖ ≤ ‖g x‖
    rw [fderiv_smul (((cutoff_smooth (d := d) n).differentiable (by simp)).differentiableAt) f.differentiableAt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    have hsub : cutoff (d := d) n x • fderiv ℝ (f : (Space d) → ℂ) x e -
        fderiv ℝ (f : (Space d) → ℂ) x e = (cutoff (d := d) n x - 1) • fderiv ℝ (f : (Space d) → ℂ) x e := by
      rw [sub_smul, one_smul]
    rw [add_sub_right_comm, hsub]
    have hprod : ‖(cutoff (d := d) n x - 1) • fderiv ℝ (f : (Space d) → ℂ) x e‖ ≤ ‖partialTest i f x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_abs_sub_one n x)
    have hcross : ‖fderiv ℝ (cutoff (d := d) n) x e • f x‖ ≤ (C * ‖e‖) * ‖f x‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hderiv n x) (norm_nonneg _)))
        (norm_nonneg _)
    have hgpos : 0 ≤ g x := by dsimp [g]; positivity
    exact (norm_add_le _ _).trans (by rw [Real.norm_of_nonneg hgpos]; exact add_le_add hprod hcross)
  · intro x
    filter_upwards [eventually_cutoff_locally_one x] with n h
    have heq : (cutoff (d := d) n • (f : (Space d) → ℂ)) =ᶠ[𝓝 x] (f : (Space d) → ℂ) := by
      filter_upwards [h] with y hy
      change cutoff n y = 1 at hy
      change cutoff n y • f y = f y
      rw [hy, one_smul]
    exact congrArg (fun d : (Space d) →L[ℝ] ℂ => d e) (heq.fderiv_eq (𝕜 := ℝ))


end Cutoff

private theorem cutoffTest_neg (r : ℕ) (φ : Test n) :
    cutoffTest r (-φ) = -cutoffTest r φ := by
  ext x
  change cutoff r x • (-φ x) = -(cutoff r x • φ x)
  exact smul_neg _ _

theorem schwartzExterior_approximated_by_compact (φ : OneFormTest n) :
    ∃ χ : ℕ → OneFormTest n, (∀ r i, HasCompactSupport (χ r i : Space n → ℂ)) ∧
      Tendsto (fun r => schwartzExteriorLinear (χ r)) atTop
        (𝓝 (schwartzExteriorLinear φ)) := by
  let χ : ℕ → OneFormTest n := fun r i => cutoffTest r (φ i)
  refine ⟨χ, fun r i => cutoffTest_support r (φ i), tendsto_subtype_rng.mpr ?_⟩
  have hE : Tendsto (fun r => testOneForm (χ r)) atTop (𝓝 (testOneForm φ)) :=
    (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i => cutoffTest_tendsto (φ i))
  have hd : Tendsto (fun r => testExterior (χ r)) atTop (𝓝 (testExterior φ)) :=
    (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun ij =>
        (partial_cutoffTest_tendsto ij.1 (φ ij.2)).sub
          (partial_cutoffTest_tendsto ij.2 (φ ij.1)))
  exact (WithLp.prod_continuous_toLp 2 (OneForm n) (TwoForm n)).continuousAt.tendsto.comp
    (hE.prodMk_nhds hd)

theorem schwartzCodifferential_approximated_by_compact (ψ : alternatingTestSpace n) :
    ∃ χ : ℕ → alternatingTestSpace n,
      (∀ r ij, HasCompactSupport ((χ r).val ij : Space n → ℂ)) ∧
      Tendsto (fun r => schwartzCodifferentialLinear (χ r)) atTop
        (𝓝 (schwartzCodifferentialLinear ψ)) := by
  let χ : ℕ → alternatingTestSpace n := fun r =>
    ⟨(fun ij => cutoffTest r (ψ.val ij)), by
      intro i j
      change cutoffTest r (ψ.val (i,j)) = -cutoffTest r (ψ.val (j,i))
      have hψ : AlternatingTest ψ.val := ψ.property
      rw [hψ i j, cutoffTest_neg]⟩
  refine ⟨χ, fun r ij => cutoffTest_support r (ψ.val ij), tendsto_subtype_rng.mpr ?_⟩
  have hB : Tendsto (fun r => testTwoForm (χ r).val) atTop (𝓝 (testTwoForm ψ.val)) :=
    (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun ij => cutoffTest_tendsto (ψ.val ij))
  have hδ : Tendsto (fun r => testCodifferential (χ r).val) atTop
      (𝓝 (testCodifferential ψ.val)) :=
    (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun j =>
        (tendsto_finset_sum _ fun i _ => partial_cutoffTest_tendsto i (ψ.val (i,j))).neg)
  exact (WithLp.prod_continuous_toLp 2 (TwoForm n) (OneForm n)).continuousAt.tendsto.comp
    (hB.prodMk_nhds hδ)

theorem dense_compactExterior :
    Dense (schwartzExteriorLinear '' {φ : OneFormTest n |
      ∀ i, HasCompactSupport (φ i : Space n → ℂ)}) := by
  apply dense_iff_closure_eq.mpr
  apply Set.eq_univ_of_forall
  intro u
  refine denseRange_schwartzExteriorLinear.induction_on u isClosed_closure ?_
  intro φ
  obtain ⟨χ, hχ, ht⟩ := schwartzExterior_approximated_by_compact φ
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun r => ⟨χ r, hχ r, rfl⟩)

theorem dense_compactCodifferential :
    Dense (schwartzCodifferentialLinear '' {ψ : alternatingTestSpace n |
      ∀ ij, HasCompactSupport (ψ.val ij : Space n → ℂ)}) := by
  apply dense_iff_closure_eq.mpr
  apply Set.eq_univ_of_forall
  intro u
  refine denseRange_schwartzCodifferentialLinear.induction_on u isClosed_closure ?_
  intro ψ
  obtain ⟨χ, hχ, ht⟩ := schwartzCodifferential_approximated_by_compact ψ
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun r => ⟨χ r, hχ r, rfl⟩)

/-- A uniform first-order residual bound for compact smooth pairs extends
to the true whole-space graph and yields the squared-energy resolvent. -/
theorem realResolvent_of_compact_pair_estimate (ε : Space n →ᵇ ℝ) {m : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (z K : ℝ) (hK : 0 ≤ K)
    (ht : ∀ (B : TwoFormTest n) (E : OneFormTest n), AlternatingTest B →
      (∀ ij, HasCompactSupport (B ij : Space n → ℂ)) →
      (∀ i, HasCompactSupport (E i : Space n → ℂ)) →
      ‖testTwoForm B‖ ≤ K * (‖testCodifferential B - fieldMultiplier ε (testOneForm E)‖ +
        ‖testExterior E - (z : ℂ) • testTwoForm B‖)) : RealResolvent ε z := by
  let P (u : HCodifferential n) (v : HExterior n) : Prop :=
    ‖magneticField u‖ ≤ K * (‖magneticCodifferential u - fieldMultiplier ε (electricField v)‖ +
      ‖electricExterior v - (z : ℂ) • magneticField u‖)
  have hclosed : IsClosed {p : HCodifferential n × HExterior n | P p.1 p.2} := by
    apply isClosed_le
    · exact (magneticField.continuous.comp continuous_fst).norm
    · exact continuous_const.mul
        (((magneticCodifferential.continuous.comp continuous_fst).sub
          ((fieldMultiplier ε).continuous.comp (electricField.continuous.comp continuous_snd))).norm.add
          ((electricExterior.continuous.comp continuous_snd).sub
            (continuous_const.smul (magneticField.continuous.comp continuous_fst))).norm)
  have hall (u : HCodifferential n) (v : HExterior n) : P u v := by
    have hmtest (w : HCodifferential n) (hw : w ∈ schwartzCodifferentialLinear ''
        {ψ : alternatingTestSpace n | ∀ ij, HasCompactSupport (ψ.val ij : Space n → ℂ)}) :
        P w v := by
      obtain ⟨ψ, hψ, rfl⟩ := hw
      have hs : (schwartzExteriorLinear '' {φ : OneFormTest n |
          ∀ i, HasCompactSupport (φ i : Space n → ℂ)}) ⊆ {v | P (schwartzCodifferentialLinear ψ) v} := by
        rintro _ ⟨φ, hφ, rfl⟩
        exact ht ψ.val φ ψ.property hψ hφ
      exact closure_minimal hs (hclosed.preimage (continuous_const.prodMk continuous_id))
        (dense_compactExterior v)
    exact closure_minimal hmtest (hclosed.preimage (continuous_id.prodMk continuous_const))
      (dense_compactCodifferential u)
  apply realResolvent_of_weak_pair_estimate ε hm hε z K hK
  intro B F C E hB hC hF
  exact hall (hCodifferentialOfWeak hB hC) (hExteriorOfWeak hF)

end MaxwellND
