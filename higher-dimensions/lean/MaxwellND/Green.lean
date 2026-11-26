import MaxwellND.Operator
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Whole-space Green identity for one-forms and two-forms -/

noncomputable section
namespace MaxwellND
open MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ComplexConjugate ContDiff

namespace Green

variable {n : ℕ}

abbrev Frequency (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev FrequencyL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Frequency n))
abbrev FrequencyTest (n : ℕ) := SchwartzMap (Frequency n) ℂ

private abbrev coordEquiv : Frequency n ≃L[ℝ] Space n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

private def toEuclidean : ScalarL2 n →ₗᵢ[ℂ] FrequencyL2 n :=
  Lp.compMeasurePreservingₗᵢ ℂ WithLp.ofLp (PiLp.volume_preserving_ofLp (Fin n))

/-- Unitary Fourier coordinates of a component in the physical field. -/
def transform (u : ScalarL2 n) : FrequencyL2 n := 𝓕 (toEuclidean u)

theorem inner_transform (u v : ScalarL2 n) :
    inner ℂ (transform u) (transform v) = inner ℂ u v := by
  rw [transform, transform, Lp.inner_fourier_eq]
  exact toEuclidean.inner_map_map u v

private abbrev pullTest (φ : FrequencyTest n) : Test n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ coordEquiv.symm φ

private abbrev axis (i : Fin n) : Frequency n := coordEquiv.symm (Pi.single i 1)

private theorem pullTest_partial (i : Fin n) (φ : FrequencyTest n) :
    partialTest i (pullTest φ) = pullTest (∂_{axis i} φ) :=
  SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv ℝ (Pi.single i 1) coordEquiv.symm φ

private theorem pullTest_toLp (φ : FrequencyTest n) :
    toEuclidean ((pullTest φ).toLp 2 volume) = φ.toLp 2 volume := by
  rfl

private theorem transform_pullTest (φ : FrequencyTest n) :
    transform ((pullTest φ).toLp 2 volume) = (𝓕 φ).toLp 2 volume := by
  rw [transform, pullTest_toLp, SchwartzMap.toLp_fourier_eq]

private def derivTest (i : Fin n) (φ : FrequencyTest n) : FrequencyTest n :=
  (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (axis i)) φ

private theorem transform_partial (φ : FrequencyTest n) (i : Fin n) :
    transform ((partialTest i (pullTest φ)).toLp 2 volume) = (derivTest i (𝓕 φ)).toLp 2 volume := by
  rw [pullTest_partial, transform_pullTest, SchwartzMap.fourier_lineDerivOp_eq]
  rfl

private theorem transformed_exterior {E : OneForm n} {C : TwoForm n}
    (h : WeakExterior E C) (i j : Fin n) (φ : FrequencyTest n) :
    inner ℂ (φ.toLp 2 volume) (transform (C (i,j))) =
      inner ℂ ((derivTest j φ).toLp 2 volume) (transform (E i)) -
      inner ℂ ((derivTest i φ).toLp 2 volume) (transform (E j)) := by
  have w := h i j (pullTest (𝓕⁻ φ))
  simp only [testPairing, ← inner_transform, transform_pullTest, transform_partial,
    fourier_fourierInv_eq] at w
  exact w

private theorem transformed_codifferential {B : TwoForm n} {D : OneForm n}
    (h : WeakCodifferential B D) (j : Fin n) (φ : FrequencyTest n) :
    inner ℂ (φ.toLp 2 volume) (transform (D j)) =
      ∑ i, inner ℂ ((derivTest i φ).toLp 2 volume) (transform (B (i,j))) := by
  have w := h j (pullTest (𝓕⁻ φ))
  simp only [testPairing, ← inner_transform, transform_pullTest, transform_partial,
    fourier_fourierInv_eq] at w
  exact w

/-- Fourier symbol of a single coordinate derivative under Mathlib's transform convention. -/
def derivSymbol (i : Fin n) (x : Frequency n) : ℂ :=
  (2 * Real.pi * Complex.I) * (inner ℝ x (axis i) : ℝ)

private lemma derivTest_apply (i : Fin n) (φ : FrequencyTest n) (x : Frequency n) :
    derivTest i φ x = derivSymbol i x * φ x := by
  have hg : (inner ℝ · (axis i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (axis i)).hasTemperateGrowth
  simp only [derivTest, derivSymbol, SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg,
    Complex.real_smul, smul_eq_mul, mul_assoc]

private theorem locallyIntegrable_term (f : FrequencyL2 n) (i : Fin n) :
    LocallyIntegrable (fun x => conj (derivSymbol i x) * f x) volume := by
  have hs : Continuous (fun x => conj (derivSymbol i x)) := by unfold derivSymbol; fun_prop
  rw [locallyIntegrable_iff]
  intro K hK
  exact ((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
    |>.continuousOn_mul hs.continuousOn hK

private theorem inner_test (φ : FrequencyTest n) (f : FrequencyL2 n) :
    inner ℂ (φ.toLp 2 volume) f = ∫ x, conj (φ x) * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx
  rw [RCLike.inner_apply', hx]

/-- Fourier symbol of the weak exterior derivative, almost everywhere. -/
theorem exterior_symbol {E : OneForm n} {C : TwoForm n}
    (h : WeakExterior E C) (i j : Fin n) :
    ∀ᵐ x ∂(volume : Measure (Frequency n)), transform (C (i,j)) x =
      conj (derivSymbol j x) * transform (E i) x -
      conj (derivSymbol i x) * transform (E j) x := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (locallyIntegrable_term _ _).sub (locallyIntegrable_term _ _)
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ : FrequencyTest n := hs'.toSchwartzMap hg'
  have hφ (x : Frequency n) : φ x = (g x : ℂ) := rfl
  have w := transformed_exterior h i j φ
  simp only [inner_test, derivTest_apply, hφ, map_mul, Complex.conj_ofReal] at w
  have hi (j : Fin n) (f : FrequencyL2 n) :
      Integrable (fun x => g x • (conj (derivSymbol j x) * f x)) volume :=
    (locallyIntegrable_term f j).integrable_smul_left_of_hasCompactSupport hg.continuous hs
  simp only [smul_sub]
  rw [integral_sub (hi j (transform (E i))) (hi i (transform (E j)))]
  simpa only [Complex.real_smul, mul_left_comm, mul_assoc] using w

private lemma conj_symbol (i : Fin n) (x : Frequency n) :
    conj (derivSymbol i x) = - derivSymbol i x := by
  have htwo : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp [derivSymbol, htwo]

/-- Fourier symbol of the weak codifferential, almost everywhere. -/
theorem codifferential_symbol {B : TwoForm n} {D : OneForm n}
    (h : WeakCodifferential B D) (j : Fin n) :
    ∀ᵐ x ∂(volume : Measure (Frequency n)), transform (D j) x =
      ∑ i, conj (derivSymbol i x) * transform (B (i,j)) x := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact locallyIntegrable_finset_sum _ fun i _ => locallyIntegrable_term _ i
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ : FrequencyTest n := hs'.toSchwartzMap hg'
  have hφ (x : Frequency n) : φ x = (g x : ℂ) := rfl
  have w := transformed_codifferential h j φ
  simp only [inner_test, derivTest_apply, hφ, map_mul, Complex.conj_ofReal] at w
  have hi (i : Fin n) :
      Integrable (fun x => g x • (conj (derivSymbol i x) * transform (B (i,j)) x)) volume :=
    (locallyIntegrable_term _ i).integrable_smul_left_of_hasCompactSupport hg.continuous hs
  simp only [Finset.smul_sum]
  rw [integral_finset_sum _ fun i _ => hi i]
  simpa only [Complex.real_smul, mul_left_comm, mul_assoc] using w

private theorem transform_neg (u : ScalarL2 n) : transform (-u) = - transform u := by
  change (Lp.fourierTransformₗᵢ (Frequency n) ℂ) (toEuclidean (-u)) = _
  rw [map_neg, map_neg]
  rfl

private theorem alternating_symbol {B : TwoForm n}
    (hB : ∀ i j, B (i,j) = -B (j,i)) (i j : Fin n) :
    ∀ᵐ x ∂(volume : Measure (Frequency n)),
      transform (B (i,j)) x = - transform (B (j,i)) x := by
  rw [hB i j, transform_neg]
  exact Lp.coeFn_neg (transform (B (j,i)))

private theorem pointwise_green (x : Frequency n) (E D : Fin n → ℂ)
    (B C : Fin n → Fin n → ℂ) (hB : ∀ i j, B i j = -B j i)
    (hC : ∀ i j, C i j = conj (derivSymbol j x) * E i - conj (derivSymbol i x) * E j)
    (hD : ∀ j, D j = ∑ i, conj (derivSymbol i x) * B i j) :
    ∑ ij : Fin n × Fin n, inner ℂ (B ij.1 ij.2) (C ij.1 ij.2) =
      2 * ∑ j, inner ℂ (D j) (E j) := by
  rw [Fintype.sum_prod_type]
  simp only [RCLike.inner_apply', hC, hD, mul_sub, Finset.sum_sub_distrib,
    map_sum, map_mul, map_neg, neg_neg, Finset.sum_mul, conj_symbol]
  have hswap :
      (∑ i, ∑ j, conj (B i j) * (-(derivSymbol j x) * E i)) =
        ∑ j, ∑ i, derivSymbol i x * conj (B i j) * E j := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hB j i, map_neg]
    ring
  rw [hswap]
  have hother :
      (∑ i, ∑ j, conj (B i j) * (-(derivSymbol i x) * E j)) =
        -(∑ j, ∑ i, derivSymbol i x * conj (B i j) * E j) := by
    calc
      _ = ∑ j, ∑ i, conj (B i j) * (-(derivSymbol i x) * E j) := Finset.sum_comm
      _ = _ := ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hother]
  ring

private theorem field_inner_integral {ι : Type*} [Fintype ι]
    (u v : PiLp 2 (fun _ : ι => ScalarL2 n)) :
    inner ℂ u v = ∫ x, ∑ i, inner ℂ (transform (u i) x) (transform (v i) x) := by
  classical
  rw [PiLp.inner_apply, integral_finset_sum]
  · exact Finset.sum_congr rfl (fun i _ => (inner_transform _ _).symm)
  · exact fun i _ => L2.integrable_inner (transform (u i)) (transform (v i))

end Green

/-- The ordered-pair norm counts each alternating entry twice. The full
whole-space weak graphs therefore satisfy Green's identity with factor two. -/
theorem weakExterior_green {E D : OneForm n} {B C : TwoForm n}
    (hC : WeakExterior E C) (hD : WeakCodifferential B D)
    (hB : ∀ i j, B (i,j) = -B (j,i)) :
    inner ℂ B C = 2 * inner ℂ D E := by
  rw [Green.field_inner_integral, Green.field_inner_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (Green.exterior_symbol hC i)),
    ae_all_iff.2 (Green.codifferential_symbol hD),
    ae_all_iff.2 (fun i => ae_all_iff.2 (Green.alternating_symbol hB i))] with x he hd hb
  exact Green.pointwise_green x _ _ _ _ hb he hd

end MaxwellND
