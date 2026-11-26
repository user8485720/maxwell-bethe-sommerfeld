import MaxwellND.Coercive
import MaxwellND.Resolvent
import Maxwell.Accumulation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Whole-space codifferential and magnetic spectrum are unbounded. -/

noncomputable section

namespace MaxwellND

open MeasureTheory
open scoped BoundedContinuousFunction ContDiff Topology BigOperators

variable {n : ℕ}

private def testForm {ι : Type*} [Fintype ι] (φ : ι → Test n) :
    PiLp 2 (fun _ : ι => ScalarL2 n) :=
  WithLp.toLp 2 (fun i => (φ i).toLp 2 volume)

private theorem testForm_smul {ι : Type*} [Fintype ι] (a : ℂ) (φ : ι → Test n) :
    testForm (fun i => a • φ i) = a • testForm φ := by
  apply PiLp.ext
  intro i
  rw [PiLp.smul_apply]
  exact map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 volume) a (φ i)

private def exteriorTest (φ : Fin n → Test n) : Fin n × Fin n → Test n :=
  fun ij => partialTest ij.1 (φ ij.2) - partialTest ij.2 (φ ij.1)

private def codifferentialTest (β : Fin n × Fin n → Test n) : Fin n → Test n :=
  fun j => -(∑ i, partialTest i (β (i,j)))

private theorem inner_partial_test (i : Fin n) (φ ψ : Test n) :
    inner ℂ (φ.toLp 2 volume) ((partialTest i ψ).toLp 2 volume) =
    -inner ℂ ((partialTest i φ).toLp 2 volume) (ψ.toLp 2 volume) := by
  rw [SchwartzMap.inner_toL2_toL2_eq φ (partialTest i ψ) volume,
    SchwartzMap.inner_toL2_toL2_eq (partialTest i φ) ψ volume]
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have e := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume)
    φ ψ B (Pi.single i 1)
  simpa only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    Complex.conjCLE_apply, RCLike.inner_apply, mul_comm] using e

private theorem weakExterior_testForm (φ : Fin n → Test n) :
    WeakExterior (testForm φ) (testForm (exteriorTest φ)) := by
  intro i j ψ
  change inner ℂ (ψ.toLp 2 volume)
    ((SchwartzMap.toLpCLM ℂ ℂ 2 volume) (partialTest i (φ j) - partialTest j (φ i))) = _
  rw [map_sub, inner_sub_right]
  change inner ℂ (ψ.toLp 2 volume) ((partialTest i (φ j)).toLp 2 volume) -
    inner ℂ (ψ.toLp 2 volume) ((partialTest j (φ i)).toLp 2 volume) = _
  rw [inner_partial_test, inner_partial_test]
  unfold testPairing
  change -inner ℂ ((partialTest i ψ).toLp 2 volume) ((φ j).toLp 2 volume) -
    -inner ℂ ((partialTest j ψ).toLp 2 volume) ((φ i).toLp 2 volume) =
    inner ℂ ((partialTest j ψ).toLp 2 volume) ((φ i).toLp 2 volume) -
      inner ℂ ((partialTest i ψ).toLp 2 volume) ((φ j).toLp 2 volume)
  abel

private theorem weakCodifferential_testForm (β : Fin n × Fin n → Test n) :
    WeakCodifferential (testForm β) (testForm (codifferentialTest β)) := by
  intro j ψ
  change inner ℂ (ψ.toLp 2 volume)
    ((SchwartzMap.toLpCLM ℂ ℂ 2 volume) (-(∑ i, partialTest i (β (i,j))))) =
    ∑ i, inner ℂ ((partialTest i ψ).toLp 2 volume) ((β (i,j)).toLp 2 volume)
  rw [map_neg, map_sum, inner_neg_right, inner_sum]
  simp only [show ∀ i, inner ℂ (ψ.toLp 2 volume)
      ((SchwartzMap.toLpCLM ℂ ℂ 2 volume) (partialTest i (β (i,j)))) =
      -inner ℂ ((partialTest i ψ).toLp 2 volume) ((β (i,j)).toLp 2 volume) from
    fun i => inner_partial_test i ψ (β (i,j)), Finset.sum_neg_distrib, neg_neg]

/-- An exact nonzero Schwartz two-form exists as soon as there are two axes. -/
private theorem exists_exterior_seed (hn : 2 ≤ n) :
    ∃ φ : Fin n → Test n, testForm (exteriorTest φ) ≠ 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    omega
  let bump : ContDiffBump (0 : Space n) := ⟨1, 2, by norm_num, by norm_num⟩
  let coord : Space n →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  let f : Space n → ℂ := fun x => (bump x : ℂ) * coord x
  have hb : HasCompactSupport (fun x => (bump x : ℂ)) :=
    bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf : HasCompactSupport f := hb.mul_right
  have hs : ContDiff ℝ ∞ f := by
    unfold f
    exact (Complex.ofRealCLM.contDiff.comp bump.contDiff).mul coord.contDiff
  let ψ : Test n := hf.toSchwartzMap hs
  have hlocal : (ψ : Space n → ℂ) =ᶠ[𝓝 (0 : Space n)] coord := by
    filter_upwards [bump.eventuallyEq_one] with x hx
    change f x = coord x
    change bump x = 1 at hx
    simp [f, hx]
  have hpartial : partialTest i ψ 0 = 1 := by
    change fderiv ℝ (ψ : Space n → ℂ) 0 (Pi.single i 1) = 1
    rw [hlocal.fderiv_eq, coord.fderiv]
    simp [coord]
  let φ : Fin n → Test n := fun k => if k = j then ψ else 0
  refine ⟨φ, ?_⟩
  intro h
  have hc := congrArg (fun u : TwoForm n => u (i,j)) h
  change (exteriorTest φ (i,j)).toLp 2 volume = 0 at hc
  have ht : exteriorTest φ (i,j) = 0 := by
    apply SchwartzMap.injective_toLp 2 (volume : Measure (Space n))
    simpa using hc
  have hz : partialTest j (0 : Test n) = 0 := by simp [partialTest]
  have ht' : partialTest i ψ = 0 := by simpa [exteriorTest, φ, hij, hz] using ht
  exact one_ne_zero (hpartial.symm.trans (congrArg (fun g : Test n => g 0) ht'))

private def dilMap (a : ℝˣ) : Space n ≃L[ℝ] Space n :=
  (LinearEquiv.smulOfUnit (M := Space n) a).toContinuousLinearEquiv

private abbrev dilTest (a : ℝˣ) (φ : Test n) : Test n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilMap a) φ

private abbrev dilTests {ι : Type*} (a : ℝˣ) (φ : ι → Test n) : ι → Test n :=
  fun i => dilTest a (φ i)

private theorem dilTest_partial (a : ℝˣ) (i : Fin n) (φ : Test n) :
    partialTest i (dilTest a φ) = (a : ℝ) • dilTest a (partialTest i φ) := by
  change LineDeriv.lineDerivOp (Pi.single i 1 : Space n)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilMap a) φ) = _
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilMap a)
    (LineDeriv.lineDerivOp ((a : ℝ) • (Pi.single i 1 : Space n)) φ) = _
  rw [LineDeriv.lineDerivOp_left_smul, map_smul]
  rfl

private theorem exteriorTest_dil (a : ℝˣ) (φ : Fin n → Test n) :
    exteriorTest (dilTests a φ) = fun ij => ((a : ℝ) : ℂ) • dilTests a (exteriorTest φ) ij := by
  funext ij
  simp only [exteriorTest, dilTests, dilTest_partial, ← smul_sub, map_sub]
  ext x
  simp [Complex.real_smul]

private theorem codifferentialTest_dil (a : ℝˣ) (β : Fin n × Fin n → Test n) :
    codifferentialTest (dilTests a β) =
      fun j => ((a : ℝ) : ℂ) • dilTests a (codifferentialTest β) j := by
  funext j
  simp only [codifferentialTest, dilTests, dilTest_partial, map_neg, map_sum,
    ← Finset.smul_sum, ← smul_neg]
  ext x
  simp [Complex.real_smul]

private def dilJac (n : ℕ) (a : ℝˣ) : ℝ := |((a : ℝ) ^ Module.finrank ℝ (Space n))⁻¹|

private theorem dilJac_pos (n : ℕ) (a : ℝˣ) : 0 < dilJac n a :=
  abs_pos.mpr (inv_ne_zero (pow_ne_zero _ a.ne_zero))

private theorem inner_dilTest (a : ℝˣ) (φ : Test n) :
    inner ℂ ((dilTest a φ).toLp 2 volume) ((dilTest a φ).toLp 2 volume) =
      (dilJac n a : ℂ) * inner ℂ (φ.toLp 2 volume) (φ.toLp 2 volume) := by
  rw [SchwartzMap.inner_toL2_toL2_eq (dilTest a φ) (dilTest a φ) volume,
    SchwartzMap.inner_toL2_toL2_eq φ φ volume]
  exact Measure.integral_comp_smul volume (fun x : Space n => inner ℂ (φ x) (φ x)) (a : ℝ)

private theorem norm_dilTests {ι : Type*} [Fintype ι] (a : ℝˣ) (φ : ι → Test n) :
    ‖testForm (dilTests a φ)‖ = Real.sqrt (dilJac n a) * ‖testForm φ‖ := by
  have hi : inner ℂ (testForm (dilTests a φ)) (testForm (dilTests a φ)) =
      (dilJac n a : ℂ) * inner ℂ (testForm φ) (testForm φ) := by
    change (∑ i, inner ℂ ((dilTest a (φ i)).toLp 2 volume)
      ((dilTest a (φ i)).toLp 2 volume)) =
      (dilJac n a : ℂ) * ∑ i, inner ℂ ((φ i).toLp 2 volume) ((φ i).toLp 2 volume)
    simp only [inner_dilTest, Finset.mul_sum]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (testForm (dilTests a φ)),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) (testForm φ), hi]
  change Real.sqrt (((dilJac n a : ℂ) * inner ℂ (testForm φ) (testForm φ)).re) =
    Real.sqrt (dilJac n a) * Real.sqrt (inner ℂ (testForm φ) (testForm φ)).re
  rw [Complex.re_ofReal_mul, Real.sqrt_mul (dilJac_pos n a).le]

/-- Exact Schwartz dilates make the codifferential-to-field norm ratio unbounded. -/
theorem weakCodifferential_unbounded (hn : 2 ≤ n) (K : ℝ) :
    ∃ B : TwoForm n, ∃ D : OneForm n,
      WeakCodifferential B D ∧ B ∈ closedTwoFormSpace n ∧ K * ‖B‖ < ‖D‖ := by
  obtain ⟨φ, hφ⟩ := exists_exterior_seed hn
  let β := exteriorTest φ
  let χ := codifferentialTest β
  have hχ : 0 < ‖testForm χ‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have he := weakExterior_testForm φ
    have hg := weakExterior_green he (weakCodifferential_testForm β) he.closed.1
    change inner ℂ (testForm β) (testForm β) = 2 * inner ℂ (testForm χ) (testForm φ) at hg
    rw [hz, inner_zero_left, mul_zero] at hg
    exact hφ (inner_self_eq_zero.mp hg)
  let scale : ℝ := max K 0 * ‖testForm β‖ / ‖testForm χ‖ + 1
  have hscale : 0 < scale := by unfold scale; positivity
  let a : ℝˣ := Units.mk0 scale hscale.ne'
  have ha : (a : ℝ) = scale := rfl
  have hcoeff : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.ne_zero
  have hclosed : testForm (dilTests a β) ∈ closedTwoFormSpace n := by
    have hm : testForm (exteriorTest (dilTests a φ)) ∈ closedTwoFormSpace n :=
      (weakExterior_testForm (dilTests a φ)).closed
    rw [exteriorTest_dil, testForm_smul] at hm
    have hinv := (closedTwoFormSpace n).smul_mem (((a : ℝ) : ℂ)⁻¹) hm
    simpa only [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] using hinv
  refine ⟨testForm (dilTests a β), testForm (codifferentialTest (dilTests a β)),
    weakCodifferential_testForm _, hclosed, ?_⟩
  rw [codifferentialTest_dil, testForm_smul, norm_smul, Complex.norm_real, ha, Real.norm_eq_abs,
    abs_of_pos hscale, norm_dilTests, norm_dilTests]
  have hbound : K * ‖testForm β‖ < scale * ‖testForm χ‖ := by
    have hmax := mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg (testForm β))
    unfold scale
    rw [add_mul, div_mul_cancel₀ _ hχ.ne', one_mul]
    linarith
  have hsqrt : 0 < Real.sqrt (dilJac n a) := Real.sqrt_pos.2 (dilJac_pos n a)
  calc
    K * (Real.sqrt (dilJac n a) * ‖testForm β‖) =
      Real.sqrt (dilJac n a) * (K * ‖testForm β‖) := by ring
    _ < Real.sqrt (dilJac n a) * (scale * ‖testForm χ‖) :=
      mul_lt_mul_of_pos_left hbound hsqrt
    _ = scale * (Real.sqrt (dilJac n a) * ‖testForm χ‖) := by ring

private theorem isClosed_weakCodifferential :
    IsClosed {p : TwoForm n × OneForm n | WeakCodifferential p.1 p.2} := by
  have heq : {p : TwoForm n × OneForm n | WeakCodifferential p.1 p.2} =
      ⋂ (j : Fin n) (φ : Test n), {p : TwoForm n × OneForm n |
        testPairing φ (p.2 j) = ∑ i, testPairing (partialTest i φ) (p.1 (i,j))} := by
    ext p
    simp [WeakCodifferential]
  rw [heq]
  refine isClosed_iInter fun j => isClosed_iInter fun φ => isClosed_eq ?_ ?_
  · exact continuous_const.inner ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
  · exact continuous_finset_sum _ fun i _ =>
      continuous_const.inner ((PiLp.continuous_apply 2 _ (i,j)).comp continuous_fst)

theorem not_isUnit_magnetic_inverse (hn : 2 ≤ n) (ε : Space n → ℝ) (z : ℝ)
    (R : ClosedTwoForm n →L[ℂ] ClosedTwoForm n)
    (hR : ∀ u f, ShiftedGraph ε z u f ↔ R f = u) : ¬ IsUnit R := by
  intro hunit
  have hall (u : ClosedTwoForm n) : ∃ c, WeakCodifferential u.val c := by
    obtain ⟨f, hf⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).surjective u
    obtain ⟨c, q, hc, hq, he⟩ := (hR _ _).2 hf
    exact ⟨c, hc⟩
  choose deriv hderiv using hall
  let D : ClosedTwoForm n →ₗ[ℂ] OneForm n := {
    toFun := deriv
    map_add' := fun u v => (hderiv (u+v)).unique ((hderiv u).add (hderiv v))
    map_smul' := fun a u => (hderiv (a • u)).unique ((hderiv u).smul a) }
  have hclosed : IsClosed (D.graph : Set (ClosedTwoForm n × OneForm n)) := by
    have hset : (D.graph : Set (ClosedTwoForm n × OneForm n)) =
        (fun p : ClosedTwoForm n × OneForm n => (p.1.val, p.2)) ⁻¹'
          {p : TwoForm n × OneForm n | WeakCodifferential p.1 p.2} := by
      ext p
      change p.2 = deriv p.1 ↔ WeakCodifferential p.1.val p.2
      exact ⟨fun e => e.symm ▸ hderiv p.1, fun h => h.unique (hderiv p.1)⟩
    rw [hset]
    exact isClosed_weakCodifferential.preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let T : ClosedTwoForm n →L[ℂ] OneForm n := ContinuousLinearMap.ofIsClosedGraph hclosed
  obtain ⟨u, c, hc, hu, hlarge⟩ := weakCodifferential_unbounded hn ‖T‖
  let v : ClosedTwoForm n := ⟨u, hu⟩
  have he : T v = c := (hderiv v).unique hc
  exact hlarge.not_ge (he ▸ T.le_opNorm v)

/-- The genuine real spectrum is unbounded above once the inverse at
energy \(-1\) has been constructed and shown positive. -/
theorem realSpectrum_unbounded_of_positive_inverse (hn : 2 ≤ n)
    (ε : Space n → ℝ) (R : ClosedTwoForm n →L[ℂ] ClosedTwoForm n) (hpos : R.IsPositive)
    (hR : ∀ u f, ShiftedGraph ε (-1) u f ↔ R f = u) : ¬ BddAbove (RealSpectrum ε) := by
  apply not_bddAbove_iff.mpr
  intro b
  let d := |b| + 2
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨s, hs, hpos', hsmall⟩ := Maxwell.exists_pos_lt_mem_spectrum_of_injective_of_not_isUnit
    R hpos (magnetic_inverse_injective ε (-1) R hR)
    (not_isUnit_magnetic_inverse hn ε (-1) R hR) d⁻¹ (inv_pos.mpr hd)
  refine ⟨-1 + s⁻¹, (realSpectrum_shift_reciprocal ε (-1) s hpos'.ne' R hR).2 hs, ?_⟩
  have hds : d < s⁻¹ := by
    rwa [lt_inv_comm₀ hd hpos']
  dsimp [d] at hds
  linarith [le_abs_self b]

/-- The spectrum is unbounded above for uniformly positive bounded continuous media. -/
theorem realSpectrum_unbounded (hn : 2 ≤ n) (ε : Space n →ᵇ ℝ) {m : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) : ¬ BddAbove (RealSpectrum ε) := by
  obtain ⟨R, hpos, hR⟩ := exists_positive_resolvent_neg_one ε hm hε
  exact realSpectrum_unbounded_of_positive_inverse hn ε R hpos hR

/-- The same conclusion for measurable uniformly positive bounded media. -/
theorem realSpectrum_unbounded_of_measurable (hn : 2 ≤ n) {ε : Space n → ℝ} {m M : ℝ}
    (hε : Measurable ε) (hm : 0 < m) (hlo : ∀ x, m ≤ ε x) (hhi : ∀ x, ε x ≤ M) :
    ¬ BddAbove (RealSpectrum ε) := by
  obtain ⟨R, hpos, hR⟩ := exists_positive_resolvent_neg_of_measurable hε hm hlo hhi zero_lt_one
  exact realSpectrum_unbounded_of_positive_inverse hn ε R hpos hR

end MaxwellND
