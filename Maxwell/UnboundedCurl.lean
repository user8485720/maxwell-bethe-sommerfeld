import Maxwell.CurlFourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The weak curl is unbounded on divergence-free fields -/

noncomputable section
namespace Maxwell
open MeasureTheory
open scoped ContDiff Topology

private def curlTests (φ : Fin 3 → Test) : Fin 3 → Test :=
  fun i => partialTest (i + 1) (φ (i + 2)) - partialTest (i + 2) (φ (i + 1))

private theorem testField_curlTests (φ : Fin 3 → Test) :
    testField (curlTests φ) = testCurl φ := by
  apply PiLp.ext
  intro i
  exact map_sub (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ _

private theorem testField_smul (b : ℂ) (φ : Fin 3 → Test) :
    testField (fun i => b • φ i) = b • testField φ := by
  apply PiLp.ext
  intro i
  rw [PiLp.smul_apply]
  exact map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 volume) b (φ i)

private theorem weakCurl_curlTests (φ : Fin 3 → Test) :
    WeakCurl (testField φ) (testField (curlTests φ)) := by
  rw [testField_curlTests]
  exact weakCurl_testField φ

/-- A compactly supported test field with nonzero curl. -/
private theorem exists_curl_seed : ∃ φ : Fin 3 → Test, testField (curlTests φ) ≠ 0 := by
  let bump : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  let coord : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj (2 : Fin 3))
  let f : Space → ℂ := fun x => (bump x : ℂ) * coord x
  have hb : HasCompactSupport (fun x => (bump x : ℂ)) :=
    bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf : HasCompactSupport f := hb.mul_right
  have hs : ContDiff ℝ ∞ f := by
    unfold f
    exact (Complex.ofRealCLM.contDiff.comp bump.contDiff).mul coord.contDiff
  let ψ : Test := hf.toSchwartzMap hs
  have hlocal : (ψ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] coord := by
    filter_upwards [bump.eventuallyEq_one] with x hx
    change f x = coord x
    change bump x = 1 at hx
    simp [f, hx]
  have hpartial : partialTest 2 ψ 0 = 1 := by
    change fderiv ℝ (ψ : Space → ℂ) 0 (Pi.single (2 : Fin 3) 1) = 1
    rw [hlocal.fderiv_eq, coord.fderiv]
    simp [coord]
  let φ : Fin 3 → Test := fun i => if i = 0 then ψ else 0
  refine ⟨φ, ?_⟩
  intro h
  have hc := congrArg (fun u : Field => u 1) h
  change (curlTests φ 1).toLp 2 volume = 0 at hc
  have ht : curlTests φ 1 = 0 := by
    apply SchwartzMap.injective_toLp 2 (volume : Measure Space)
    simpa using hc
  have hz : partialTest 0 (0 : Test) = 0 := by simp [partialTest]
  have ht' : partialTest 2 ψ = 0 := by
    simpa [curlTests, φ, show (1 + 1 : Fin 3) = 2 from rfl,
      show (1 + 2 : Fin 3) = 0 from rfl, hz] using ht
  have ht0 := congrArg (fun g : Test => g 0) ht'
  exact one_ne_zero (hpartial.symm.trans ht0)

private def dilMap (a : ℝˣ) : Space ≃L[ℝ] Space :=
  (LinearEquiv.smulOfUnit (M := Space) a).toContinuousLinearEquiv

private abbrev dilTest (a : ℝˣ) (φ : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilMap a) φ

private abbrev dilTests (a : ℝˣ) (φ : Fin 3 → Test) : Fin 3 → Test :=
  fun i => dilTest a (φ i)

private theorem dilTest_partial (a : ℝˣ) (i : Fin 3) (φ : Test) :
    partialTest i (dilTest a φ) = (a : ℝ) • dilTest a (partialTest i φ) := by
  change LineDeriv.lineDerivOp (Pi.single i 1 : Space)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilMap a) φ) = _
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  change SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilMap a)
    (LineDeriv.lineDerivOp ((a : ℝ) • (Pi.single i 1 : Space)) φ) = _
  rw [LineDeriv.lineDerivOp_left_smul, map_smul]
  rfl

private theorem curlTests_dil (a : ℝˣ) (φ : Fin 3 → Test) :
    curlTests (dilTests a φ) = fun i => ((a : ℝ) : ℂ) • dilTests a (curlTests φ) i := by
  funext i
  simp only [curlTests, dilTests, dilTest_partial, ← smul_sub, map_sub]
  ext x
  simp [Complex.real_smul]

private def dilJac (a : ℝˣ) : ℝ := |((a : ℝ) ^ Module.finrank ℝ Space)⁻¹|

private theorem dilJac_pos (a : ℝˣ) : 0 < dilJac a := by
  exact abs_pos.mpr (inv_ne_zero (pow_ne_zero _ a.ne_zero))

private theorem inner_dilTest (a : ℝˣ) (φ : Test) :
    inner ℂ ((dilTest a φ).toLp 2 volume) ((dilTest a φ).toLp 2 volume) =
      (dilJac a : ℂ) * inner ℂ (φ.toLp 2 volume) (φ.toLp 2 volume) := by
  rw [SchwartzMap.inner_toL2_toL2_eq (dilTest a φ) (dilTest a φ) volume,
    SchwartzMap.inner_toL2_toL2_eq φ φ volume]
  exact Measure.integral_comp_smul volume (fun x : Space => inner ℂ (φ x) (φ x)) (a : ℝ)

private theorem norm_dilTests (a : ℝˣ) (φ : Fin 3 → Test) :
    ‖testField (dilTests a φ)‖ = Real.sqrt (dilJac a) * ‖testField φ‖ := by
  have hi : inner ℂ (testField (dilTests a φ)) (testField (dilTests a φ)) =
      (dilJac a : ℂ) * inner ℂ (testField φ) (testField φ) := by
    simp only [PiLp.inner_apply, testField, dilTests, inner_dilTest, Finset.mul_sum]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (testField (dilTests a φ)),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) (testField φ), hi]
  change Real.sqrt (((dilJac a : ℂ) * inner ℂ (testField φ) (testField φ)).re) =
    Real.sqrt (dilJac a) * Real.sqrt (inner ℂ (testField φ) (testField φ)).re
  rw [Complex.re_ofReal_mul, Real.sqrt_mul (dilJac_pos a).le]

/-- The curl-to-field norm ratio on the solenoidal (L^2) space has no finite
upper bound, as witnessed by dilates of a smooth test curl. -/
theorem weakCurl_unbounded (K : ℝ) :
    ∃ u c : Field, WeakCurl u c ∧ u ∈ solenoidalSpace ∧ K * ‖u‖ < ‖c‖ := by
  obtain ⟨φ, hφ⟩ := exists_curl_seed
  let ψ := curlTests φ
  let χ := curlTests ψ
  have hχ : 0 < ‖testField χ‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hgreen := (weakCurl_curlTests φ).green (weakCurl_curlTests ψ)
    change inner ℂ (testField ψ) (testField ψ) =
      inner ℂ (testField φ) (testField χ) at hgreen
    rw [hz, inner_zero_right] at hgreen
    exact hφ (inner_self_eq_zero.mp hgreen)
  let scale : ℝ := max K 0 * ‖testField ψ‖ / ‖testField χ‖ + 1
  have hscale : 0 < scale := by unfold scale; positivity
  let a : ℝˣ := Units.mk0 scale hscale.ne'
  have ha : (a : ℝ) = scale := rfl
  have hcoeff : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.ne_zero
  have hsol : testField (dilTests a ψ) ∈ solenoidalSpace := by
    have hm := (weakCurl_curlTests (dilTests a φ)).solenoidal
    rw [curlTests_dil, testField_smul] at hm
    have hinv := solenoidalSpace.smul_mem (((a : ℝ) : ℂ)⁻¹) hm
    simpa only [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] using hinv
  refine ⟨testField (dilTests a ψ), testField (curlTests (dilTests a ψ)),
    weakCurl_curlTests _, hsol, ?_⟩
  rw [curlTests_dil, testField_smul, norm_smul, Complex.norm_real, ha, Real.norm_eq_abs,
    abs_of_pos hscale, norm_dilTests, norm_dilTests]
  have hbound : K * ‖testField ψ‖ < scale * ‖testField χ‖ := by
    have hmax := mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg (testField ψ))
    unfold scale
    rw [add_mul, div_mul_cancel₀ _ hχ.ne', one_mul]
    linarith
  have hsqrt : 0 < Real.sqrt (dilJac a) := Real.sqrt_pos.2 (dilJac_pos a)
  calc
    K * (Real.sqrt (dilJac a) * ‖testField ψ‖) =
      Real.sqrt (dilJac a) * (K * ‖testField ψ‖) := by ring
    _ < Real.sqrt (dilJac a) * (scale * ‖testField χ‖) :=
      mul_lt_mul_of_pos_left hbound hsqrt
    _ = scale * (Real.sqrt (dilJac a) * ‖testField χ‖) := by ring

end Maxwell
