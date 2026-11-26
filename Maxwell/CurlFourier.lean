import Maxwell.Operator
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Fourier representation of the weak curl on the whole space -/

noncomputable section
namespace Maxwell
open MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ComplexConjugate ContDiff

namespace CurlFourier

abbrev Frequency := EuclideanSpace ℝ (Fin 3)
abbrev FrequencyL2 := Lp ℂ 2 (volume : Measure Frequency)
abbrev FrequencyTest := SchwartzMap Frequency ℂ

private abbrev coordEquiv : Frequency ≃L[ℝ] Space :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

private def toEuclidean : ScalarL2 →ₗᵢ[ℂ] FrequencyL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ WithLp.ofLp (PiLp.volume_preserving_ofLp (Fin 3))

/-- Unitary Fourier coordinates of a component in the physical field. -/
def transform (u : ScalarL2) : FrequencyL2 := 𝓕 (toEuclidean u)

theorem inner_transform (u v : ScalarL2) :
    inner ℂ (transform u) (transform v) = inner ℂ u v := by
  rw [transform, transform, Lp.inner_fourier_eq]
  exact toEuclidean.inner_map_map u v

private abbrev pullTest (φ : FrequencyTest) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ coordEquiv.symm φ

private abbrev axis (i : Fin 3) : Frequency := coordEquiv.symm (Pi.single i 1)

private theorem pullTest_partial (i : Fin 3) (φ : FrequencyTest) :
    partialTest i (pullTest φ) = pullTest (∂_{axis i} φ) :=
  SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv ℝ (Pi.single i 1) coordEquiv.symm φ

private theorem pullTest_toLp (φ : FrequencyTest) :
    toEuclidean ((pullTest φ).toLp 2 volume) = φ.toLp 2 volume := by
  rfl

private theorem transform_pullTest (φ : FrequencyTest) :
    transform ((pullTest φ).toLp 2 volume) = (𝓕 φ).toLp 2 volume := by
  rw [transform, pullTest_toLp, SchwartzMap.toLp_fourier_eq]

private def derivTest (i : Fin 3) (φ : FrequencyTest) : FrequencyTest :=
  (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (axis i)) φ

private theorem transform_partial (φ : FrequencyTest) (i : Fin 3) :
    transform ((partialTest i (pullTest φ)).toLp 2 volume) = (derivTest i (𝓕 φ)).toLp 2 volume := by
  rw [pullTest_partial, transform_pullTest, SchwartzMap.fourier_lineDerivOp_eq]
  rfl

private theorem transformed_tests {u c : Field} (h : WeakCurl u c) (i : Fin 3) (φ : FrequencyTest) :
    inner ℂ (φ.toLp 2 volume) (transform (c i)) =
      inner ℂ ((derivTest (i+2) φ).toLp 2 volume) (transform (u (i+1))) -
      inner ℂ ((derivTest (i+1) φ).toLp 2 volume) (transform (u (i+2))) := by
  have w := h i (pullTest (𝓕⁻ φ))
  simp only [← inner_transform, transform_pullTest, transform_partial, fourier_fourierInv_eq] at w
  exact w

/-- Fourier symbol of a single coordinate derivative under Mathlib's transform convention. -/
def derivSymbol (i : Fin 3) (x : Frequency) : ℂ :=
  (2 * Real.pi * Complex.I) * (inner ℝ x (axis i) : ℝ)

private lemma derivTest_apply (i : Fin 3) (φ : FrequencyTest) (x : Frequency) :
    derivTest i φ x = derivSymbol i x * φ x := by
  have hg : (inner ℝ · (axis i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (axis i)).hasTemperateGrowth
  simp only [derivTest, derivSymbol, SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg,
    Complex.real_smul, smul_eq_mul, mul_assoc]

private theorem locallyIntegrable_term (f : FrequencyL2) (i : Fin 3) :
    LocallyIntegrable (fun x => conj (derivSymbol i x) * f x) volume := by
  have hs : Continuous (fun x => conj (derivSymbol i x)) := by unfold derivSymbol; fun_prop
  rw [locallyIntegrable_iff]
  intro K hK
  exact ((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
    |>.continuousOn_mul hs.continuousOn hK

private theorem inner_test (φ : FrequencyTest) (f : FrequencyL2) :
    inner ℂ (φ.toLp 2 volume) f = ∫ x, conj (φ x) * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx
  rw [RCLike.inner_apply', hx]

/-- Distributional curl becomes pointwise multiplication by its matrix symbol, almost everywhere. -/
theorem WeakCurl_symbol {u c : Field} (h : WeakCurl u c) (i : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Frequency), transform (c i) x =
      conj (derivSymbol (i+2) x) * transform (u (i+1)) x -
      conj (derivSymbol (i+1) x) * transform (u (i+2)) x := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (locallyIntegrable_term _ _).sub (locallyIntegrable_term _ _)
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ : FrequencyTest := hs'.toSchwartzMap hg'
  have hφ (x : Frequency) : φ x = (g x : ℂ) := rfl
  have w := transformed_tests h i φ
  simp only [inner_test, derivTest_apply, hφ, map_mul, Complex.conj_ofReal] at w
  have hi (j : Fin 3) (f : FrequencyL2) :
      Integrable (fun x => g x • (conj (derivSymbol j x) * f x)) volume :=
    (locallyIntegrable_term f j).integrable_smul_left_of_hasCompactSupport hg.continuous hs
  simp only [smul_sub]
  rw [integral_sub (hi (i+2) (transform (u (i+1)))) (hi (i+1) (transform (u (i+2))))]
  simpa only [Complex.real_smul, mul_left_comm, mul_assoc] using w

private lemma conj_symbol (i : Fin 3) (x : Frequency) :
    conj (derivSymbol i x) = - derivSymbol i x := by
  have htwo : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp [derivSymbol, htwo]

private theorem pointwise_green (x : Frequency) (u c v d : Fin 3 → ℂ)
    (hc : ∀ i, c i = conj (derivSymbol (i+2) x) * u (i+1) -
      conj (derivSymbol (i+1) x) * u (i+2))
    (hd : ∀ i, d i = conj (derivSymbol (i+2) x) * v (i+1) -
      conj (derivSymbol (i+1) x) * v (i+2)) :
    ∑ i, inner ℂ (c i) (v i) = ∑ i, inner ℂ (u i) (d i) := by
  simp only [Fin.sum_univ_three, RCLike.inner_apply', hc, hd, map_sub, map_mul,
    map_neg, conj_symbol, neg_neg,
    show (0 + 1 : Fin 3) = 1 from rfl, show (0 + 2 : Fin 3) = 2 from rfl,
    show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl]
  ring

private theorem field_inner_integral (u v : Field) :
    inner ℂ u v = ∫ x, ∑ i, inner ℂ (transform (u i) x) (transform (v i) x) := by
  rw [PiLp.inner_apply, integral_finset_sum]
  · exact Finset.sum_congr rfl (fun i _ => (inner_transform _ _).symm)
  · exact fun i _ => L2.integrable_inner (transform (u i)) (transform (v i))

end CurlFourier

/-- The whole-space weak curl satisfies Green's identity on its full distributional domain. -/
theorem WeakCurl.green {u c v d : Field} (hc : WeakCurl u c) (hd : WeakCurl v d) :
    inner ℂ c v = inner ℂ u d := by
  rw [CurlFourier.field_inner_integral, CurlFourier.field_inner_integral]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 (CurlFourier.WeakCurl_symbol hc),
    ae_all_iff.2 (CurlFourier.WeakCurl_symbol hd)] with x hu hv
  exact CurlFourier.pointwise_green x _ _ _ _ hu hv

end Maxwell
