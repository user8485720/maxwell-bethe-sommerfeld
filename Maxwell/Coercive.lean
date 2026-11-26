import Maxwell.CurlFourier
import Maxwell.Multiplier
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The whole-space curl variational problem

The graph of the distributional curl is a closed subspace of the Hilbert
direct sum of two vector-field spaces. Compression of a positive multiplier to
this subspace gives the coercive variational operator at a negative energy.
-/

noncomputable section
namespace Maxwell

open MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

/-- Graph-norm model of the full space of square-integrable fields with
square-integrable distributional curl. -/
def hcurlGraph : Submodule ℂ (WithLp 2 (Field × Field)) where
  carrier := {p | WeakCurl p.fst p.snd}
  zero_mem' := WeakCurl.zero
  add_mem' := fun hu hv => hu.add hv
  smul_mem' := fun a _ hu => hu.smul a

abbrev HCurl := ↥hcurlGraph

instance : CompleteSpace HCurl :=
  (isClosed_weakCurl.preimage (WithLp.prod_continuous_ofLp 2 Field Field)).completeSpace_coe

def hcurlField : HCurl →L[ℂ] Field :=
  (WithLp.fstL 2 ℂ Field Field).comp hcurlGraph.subtypeL

def hcurlCurl : HCurl →L[ℂ] Field :=
  (WithLp.sndL 2 ℂ Field Field).comp hcurlGraph.subtypeL

theorem hcurl_norm_sq (v : HCurl) :
    ‖v‖ ^ 2 = ‖hcurlField v‖ ^ 2 + ‖hcurlCurl v‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 v.val

/-- A complex coercive bounded operator has closed range and zero-dimensional
orthogonal complement, hence is surjective. Symmetry is unnecessary. -/
theorem surjective_of_re_inner_coercive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E)
    {b : ℝ} (hb : 0 < b) (hA : ∀ v, b * ‖v‖ ^ 2 ≤ (inner ℂ v (A v)).re) :
    Function.Surjective A := by
  have hbound (v : E) : b * ‖v‖ ≤ ‖A v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have h := (hA v).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm v (A v)))
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp (by nlinarith)
  let K : NNReal := ⟨b⁻¹, (inv_pos.mpr hb).le⟩
  have hant : AntilipschitzWith K A := A.antilipschitz_of_bound fun v => by
    change ‖v‖ ≤ b⁻¹ * ‖A v‖
    rw [le_inv_mul_iff₀ hb]
    exact hbound v
  have hclosed : IsClosed ((A.range : Submodule ℂ E) : Set E) :=
    hant.isClosed_range A.uniformContinuous
  haveI : CompleteSpace A.range := hclosed.completeSpace_coe
  apply LinearMap.range_eq_top.mp
  rw [← A.range.orthogonal_orthogonal, Submodule.eq_top_iff']
  intro v w hw
  have hinner : inner ℂ w (A w) = 0 := inner_eq_zero_symm.mp (hw _ ⟨w, rfl⟩)
  have hzero := hA w
  rw [hinner, Complex.zero_re] at hzero
  obtain rfl : w = 0 := by
    by_contra hn
    exact (not_lt_of_ge hzero) (mul_pos hb (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  exact inner_zero_left _

/-- The Riesz operator for the form
`t ⟪v,u⟫ + ⟪curl v, T (curl u)⟫`. -/
def hcurlFormOperator (T : Field →L[ℂ] Field) (t : ℝ) : HCurl →L[ℂ] HCurl :=
  (t : ℂ) • (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HCurl) (F := Field) hcurlField).comp hcurlField +
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HCurl) (F := Field) hcurlCurl).comp (T.comp hcurlCurl)

theorem hcurlFormOperator_inner (T : Field →L[ℂ] Field) (t : ℝ) (v u : HCurl) :
    inner ℂ v (hcurlFormOperator T t u) =
      (t : ℂ) * inner ℂ (hcurlField v) (hcurlField u) +
        inner ℂ (hcurlCurl v) (T (hcurlCurl u)) := by
  simp only [hcurlFormOperator, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]
  rw [inner_smul_right v _ (t : ℂ), ContinuousLinearMap.adjoint_inner_right]

theorem hcurlFormOperator_coercive (T : Field →L[ℂ] Field) {t b : ℝ}
    (hT : ∀ c, b * ‖c‖ ^ 2 ≤ (inner ℂ c (T c)).re) (u : HCurl) :
    min t b * ‖u‖ ^ 2 ≤ (inner ℂ u (hcurlFormOperator T t u)).re := by
  rw [hcurlFormOperator_inner, hcurl_norm_sq, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hnorm : (inner ℂ (hcurlField u) (hcurlField u)).re = ‖hcurlField u‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (hcurlField u)
  rw [hnorm, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hT _))

/-- Existence in the complete curl graph for every ambient source. -/
theorem exists_hcurl_variational (T : Field →L[ℂ] Field) {t b : ℝ}
    (ht : 0 < t) (hb : 0 < b) (hT : ∀ c, b * ‖c‖ ^ 2 ≤ (inner ℂ c (T c)).re)
    (f : Field) :
    ∃ u : HCurl, ∀ v : HCurl,
      (t : ℂ) * inner ℂ (hcurlField v) (hcurlField u) +
        inner ℂ (hcurlCurl v) (T (hcurlCurl u)) = inner ℂ (hcurlField v) f := by
  obtain ⟨u, hu⟩ := surjective_of_re_inner_coercive (hcurlFormOperator T t) (lt_min ht hb)
    (hcurlFormOperator_coercive T hT) ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := HCurl) (F := Field) hcurlField) f)
  refine ⟨u, fun v => ?_⟩
  rw [← hcurlFormOperator_inner, hu, ContinuousLinearMap.adjoint_inner_right]

/-- The vector form of the Schwartz tests is equivalent to the componentwise
distributional curl. -/
theorem weakCurl_iff_test_identity (u c : Field) :
    WeakCurl u c ↔ ∀ φ, inner ℂ (testField φ) c = inner ℂ (testCurl φ) u := by
  refine ⟨fun h => h.test_identity, ?_⟩
  intro h i φ
  have h0 : (0 : Test).toLp 2 volume = 0 := (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_zero
  have hz (j : Fin 3) : partialTest j 0 = 0 := by simp [partialTest]
  have e := h (fun j => if j = i then φ else 0)
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three] at e
  fin_cases i <;> simp +decide [testField, testCurl, hz, h0] at e <;>
    rw [sub_eq_add_neg] <;> first | exact e | exact e.trans (add_comm _ _)

/-- Package a field and its weak curl as a vector in the complete curl graph. -/
def hcurlOfWeakCurl {u c : Field} (h : WeakCurl u c) : HCurl :=
  ⟨WithLp.toLp 2 (u, c), h⟩

theorem weakCurl_hcurl (u : HCurl) : WeakCurl (hcurlField u) (hcurlCurl u) := u.property

/-- A solution of the full curl form with a solenoidal source solves the
physical shifted graph equation. Its solenoidal constraint follows from the
fact that its difference from the source, after scaling, is a curl. -/
theorem shiftedGraph_of_hcurl_variational (ε : Space →ᵇ ℝ) {m t : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (ht : 0 < t) (f : Solenoidal) (u : HCurl)
    (hu : ∀ v : HCurl,
      (t : ℂ) * inner ℂ (hcurlField v) (hcurlField u) +
      inner ℂ (hcurlCurl v) (fieldMultiplier (reciprocalCoefficient ε hm hε) (hcurlCurl u)) =
      inner ℂ (hcurlField v) f.val) :
    ∃ U : Solenoidal, U.val = hcurlField u ∧ ShiftedGraph ε (-t) U f := by
  let q := fieldMultiplier (reciprocalCoefficient ε hm hε) (hcurlCurl u)
  have hq : WeakCurl q (f.val - (t : ℂ) • hcurlField u) := by
    rw [weakCurl_iff_test_identity]
    intro φ
    have e := hu (hcurlOfWeakCurl (weakCurl_testField φ))
    change (t : ℂ) * inner ℂ (testField φ) (hcurlField u) + inner ℂ (testCurl φ) q =
      inner ℂ (testField φ) f.val at e
    rw [inner_sub_right, inner_smul_right, ← e, add_sub_cancel_left]
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsol : hcurlField u ∈ solenoidalSpace := by
    apply (mem_solenoidalSpace_iff _).2
    intro φ
    have e := (mem_solenoidalSpace_iff _).1 hq.solenoidal φ
    rw [inner_sub_right, inner_smul_right, (mem_solenoidalSpace_iff _).1 f.property φ,
      zero_sub, neg_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_left htC
  refine ⟨⟨hcurlField u, hsol⟩, rfl, hcurlCurl u, q, weakCurl_hcurl u,
    (inversePermittivity_iff_reciprocal ε hm hε _ _).2 rfl, ?_⟩
  simpa only [Complex.ofReal_neg, Submodule.coe_add, Submodule.coe_smul,
    neg_smul, sub_eq_add_neg] using hq

/-- Green's identity on the two weak curls gives the form equation for every
full-domain curl test. -/
theorem MagneticGraph.form_identity {ε : Space → ℝ} {u f : Solenoidal}
    (h : MagneticGraph ε u f) :
    ∃ c q : Field, WeakCurl u.val c ∧ InversePermittivity ε c q ∧
      ∀ v : HCurl, inner ℂ (hcurlCurl v) q = inner ℂ (hcurlField v) f.val := by
  obtain ⟨c, q, hc, hq, hf⟩ := h
  exact ⟨c, q, hc, hq, fun v => (weakCurl_hcurl v).green hf⟩

private theorem reciprocal_quadratic_lower_bound_right (ε : Space →ᵇ ℝ) {m M : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (hM : ∀ x, ε x ≤ M) (c : Field) :
    M⁻¹ * ‖c‖ ^ 2 ≤ (inner ℂ c (fieldMultiplier (reciprocalCoefficient ε hm hε) c)).re := by
  have hsym : inner ℂ (fieldMultiplier (reciprocalCoefficient ε hm hε) c) c =
      inner ℂ c (fieldMultiplier (reciprocalCoefficient ε hm hε) c) :=
    (fieldMultiplier_isSelfAdjoint (reciprocalCoefficient ε hm hε)).isSymmetric c c
  rw [← hsym]
  exact (reciprocal_quadratic_bounds ε hm hε hM c).1

/-- The material-weighted curl energy controls the whole-space Maxwell form. -/
theorem magneticGraph_quadratic_lower_bound (ε : Space →ᵇ ℝ) {m M : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (hM : ∀ x, ε x ≤ M)
    {u f : Solenoidal} (h : MagneticGraph ε u f) :
    ∃ c : Field, WeakCurl u.val c ∧ M⁻¹ * ‖c‖ ^ 2 ≤ (inner ℂ u f).re := by
  obtain ⟨c, q, hc, hq, hform⟩ := h.form_identity
  have e := hform (hcurlOfWeakCurl hc)
  change inner ℂ c q = inner ℂ u f at e
  rw [(inversePermittivity_iff_reciprocal ε hm hε c q).1 hq] at e
  refine ⟨c, hc, ?_⟩
  rw [← e]
  exact reciprocal_quadratic_lower_bound_right ε hm hε hM c

/-- The shifted Maxwell form dominates the mass term. -/
theorem shiftedGraph_neg_quadratic_bound (ε : Space →ᵇ ℝ) {m t : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) {u f : Solenoidal}
    (h : ShiftedGraph ε (-t) u f) : t * ‖u‖ ^ 2 ≤ (inner ℂ u f).re := by
  have hM (x : Space) : ε x ≤ ‖ε‖ := (le_abs_self _).trans (ε.norm_coe_le_norm x)
  obtain ⟨c, _, hc⟩ := magneticGraph_quadratic_lower_bound ε hm hε hM h
  have hn := (mul_nonneg (inv_nonneg.mpr (norm_nonneg ε)) (sq_nonneg ‖c‖)).trans hc
  have hu : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, hu] at hn
  linarith

/-- A physical solution at energy `-t` obeys the `L²` inverse bound `1/t`. -/
theorem shiftedGraph_neg_norm_le (ε : Space →ᵇ ℝ) {m t : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (ht : 0 < t)
    {u f : Solenoidal} (h : ShiftedGraph ε (-t) u f) : ‖u‖ ≤ t⁻¹ * ‖f‖ := by
  have e := shiftedGraph_neg_quadratic_bound ε hm hε h
  have eb := e.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm u f))
  rw [le_inv_mul_iff₀ ht]
  by_cases hu : u = 0
  · simp [hu]
  · exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hu)).mp (by nlinarith)

/-- The natural whole-space operator has a bounded inverse at every strictly
negative energy for a bounded continuous uniformly positive permittivity. -/
theorem realResolvent_neg_of_uniform_lower_bound (ε : Space →ᵇ ℝ) {m t : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (ht : 0 < t) : RealResolvent ε (-t) := by
  have hM (x : Space) : ε x ≤ ‖ε‖ := (le_abs_self _).trans (ε.norm_coe_le_norm x)
  have hMpos : 0 < ‖ε‖ := (hm.trans_le (hε 0)).trans_le (hM 0)
  apply (realResolvent_iff_solve_estimate ε (-t)).2
  refine ⟨fun f => ?_, t⁻¹, (inv_pos.mpr ht).le, fun _ _ => shiftedGraph_neg_norm_le ε hm hε ht⟩
  obtain ⟨u, hu⟩ := exists_hcurl_variational (fieldMultiplier (reciprocalCoefficient ε hm hε))
    ht (inv_pos.mpr hMpos) (reciprocal_quadratic_lower_bound_right ε hm hε hM) f.val
  obtain ⟨U, _, hU⟩ := shiftedGraph_of_hcurl_variational ε hm hε ht f u hu
  refine ⟨U, hU, fun v hv => ?_⟩
  have hd : ShiftedGraph ε (-t) (v - U) 0 := by
    simpa [sub_eq_add_neg] using hv.add (hU.smul (-1))
  have e := shiftedGraph_neg_norm_le ε hm hε ht hd
  simp only [norm_zero, mul_zero, norm_le_zero_iff] at e
  exact sub_eq_zero.mp e

/-- The bounded inverse of `Mε + 1` on physical fields. -/
theorem realResolvent_neg_one_of_uniform_lower_bound (ε : Space →ᵇ ℝ) {m : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) : RealResolvent ε (-1) :=
  realResolvent_neg_of_uniform_lower_bound ε hm hε zero_lt_one

/-- The distributional Maxwell graph is symmetric on its actual domain. -/
theorem magneticGraph_symmetric (ε : Space →ᵇ ℝ) {m : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) {u f v g : Solenoidal}
    (hu : MagneticGraph ε u f) (hv : MagneticGraph ε v g) : inner ℂ u g = inner ℂ f v := by
  obtain ⟨c, q, hc, hq, hf⟩ := hu
  obtain ⟨d, r, hd, hr, hg⟩ := hv
  obtain rfl := (inversePermittivity_iff_reciprocal ε hm hε c q).1 hq
  obtain rfl := (inversePermittivity_iff_reciprocal ε hm hε d r).1 hr
  calc
    inner ℂ u g = inner ℂ c (fieldMultiplier (reciprocalCoefficient ε hm hε) d) :=
      (hc.green hg).symm
    _ = inner ℂ (fieldMultiplier (reciprocalCoefficient ε hm hε) c) d :=
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (fieldMultiplier_isSelfAdjoint (reciprocalCoefficient ε hm hε))) c d).symm
    _ = inner ℂ f v := by
      simpa only [← starRingEnd_apply, inner_conj_symm] using congrArg star (hd.green hf)

/-- The bounded inverse at every negative shift is positive on the physical space. -/
theorem exists_positive_resolvent_neg (ε : Space →ᵇ ℝ) {m t : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) (ht : 0 < t) :
    ∃ R : Solenoidal →L[ℂ] Solenoidal, R.IsPositive ∧
      (∀ u f, ShiftedGraph ε (-t) u f ↔ R f = u) := by
  obtain ⟨R, hR⟩ := realResolvent_neg_of_uniform_lower_bound ε hm hε ht
  have hg (f : Solenoidal) : ShiftedGraph ε (-t) (R f) f := (hR _ _).2 rfl
  refine ⟨R, ContinuousLinearMap.isPositive_def'.mpr ⟨?_, ?_⟩, hR⟩
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    have e := magneticGraph_symmetric ε hm hε (hg f) (hg g)
    have hreal : starRingEnd ℂ ((-t : ℝ) : ℂ) = ((-t : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hreal] at e
    exact add_right_cancel e
  · intro f
    exact (mul_nonneg ht.le (sq_nonneg _)).trans (shiftedGraph_neg_quadratic_bound ε hm hε (hg f))

/-- Positive contraction inverse of `Mε + 1`, characterized by its physical graph. -/
theorem exists_positive_resolvent_neg_one (ε : Space →ᵇ ℝ) {m : ℝ}
    (hm : 0 < m) (hε : ∀ x, m ≤ ε x) :
    ∃ R : Solenoidal →L[ℂ] Solenoidal, R.IsPositive ∧
      (∀ u f, ShiftedGraph ε (-1) u f ↔ R f = u) :=
  exists_positive_resolvent_neg ε hm hε zero_lt_one

end Maxwell
