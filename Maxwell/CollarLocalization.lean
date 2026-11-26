import Maxwell.CellCutoff
import Maxwell.CollarRetention
import Maxwell.PeriodFolding
import Maxwell.StripeCutoffs
import Maxwell.Insertion

/-! # Iterated collar localization for the sharp Maxwell composite -/

noncomputable section
namespace Maxwell.CollarSmoothing

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

set_option maxHeartbeats 800000

/-- A nested collar cutoff, acting on the full cell Fourier space. -/
def faceCutoffOperator (w : ℝ) (j : ℕ) : Fiber.CellL2 →L[ℂ] Fiber.CellL2 :=
  Fiber.cellMaterial one_ne_zero (nestedFaceCutoffBCF w j) (nestedFaceCutoffBCF_periodic w j)

/-- The complementary cutoff used to obtain an interior quasi-mode. -/
def interiorCutoffOperator (w : ℝ) : Fiber.CellL2 →L[ℂ] Fiber.CellL2 :=
  Fiber.cellMaterial one_ne_zero (cellInteriorCutoff w) (cellInteriorCutoff_periodic w)

/-- The derivative bound for one three-dimensional cutoff, excluding the factor 1/w. -/
def collarDerivativeBound : ℝ := 3 * faceCutoffDerivativeConstant

theorem collarDerivativeBound_nonneg : 0 ≤ collarDerivativeBound :=
  mul_nonneg (by norm_num) faceCutoffDerivativeConstant_nonneg

private theorem norm_faceCutoffOperator_le (w : ℝ) (j : ℕ) (u : Fiber.CellL2) :
    ‖faceCutoffOperator w j u‖ ≤ ‖u‖ := by
  have hχ : ‖nestedFaceCutoffBCF w j‖ ≤ 1 := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro x
    rw [nestedFaceCutoffBCF_apply, Real.norm_of_nonneg (nestedFaceCutoff_bounds w j x).1]
    exact (nestedFaceCutoff_bounds w j x).2
  have hA := (Fiber.norm_cellMaterial_le one_ne_zero (nestedFaceCutoffBCF w j)
    (nestedFaceCutoffBCF_periodic w j)).trans hχ
  simpa only [one_mul] using ((faceCutoffOperator w j).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg u))

private theorem norm_faceCutoffOperator_le_next {w : ℝ} (hw : 0 < w) (j : ℕ) (u : Fiber.CellL2) :
    ‖faceCutoffOperator w j u‖ ≤ ‖faceCutoffOperator w (j+1) u‖ := by
  rw [← Fiber.cellFourier.norm_map (faceCutoffOperator w j u),
    ← Fiber.cellFourier.norm_map (faceCutoffOperator w (j+1) u)]
  suffices h : ‖Fiber.cellFourier (faceCutoffOperator w j u)‖ ≤
      (1 : ℝ) * ‖Fiber.cellFourier (faceCutoffOperator w (j+1) u)‖ by simpa using h
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Fiber.cellMaterial_ae one_ne_zero (nestedFaceCutoffBCF w j)
      (nestedFaceCutoffBCF_periodic w j) u,
    Fiber.cellMaterial_ae one_ne_zero (nestedFaceCutoffBCF w (j+1))
      (nestedFaceCutoffBCF_periodic w (j+1)) u] with q h₁ h₂
  change ‖Fiber.cellFourier (faceCutoffOperator w j u) q‖ ≤
    1 * ‖Fiber.cellFourier (faceCutoffOperator w (j+1) u) q‖
  simp only [faceCutoffOperator]
  rw [h₁, h₂, one_mul, norm_smul, norm_smul]
  obtain ⟨x, rfl⟩ := Fiber.cellProjection_surjective (T := 1) one_ne_zero q
  rw [Fiber.materialOnTorus_projection, Fiber.materialOnTorus_projection, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [nestedFaceCutoffBCF_apply]
  by_cases h : nestedFaceCutoff w j x = 0
  · simp [h]
  · rw [nestedFaceCutoff_next_eq_one hw h, abs_one,
      abs_of_nonneg (nestedFaceCutoff_bounds w j x).1]
    exact (nestedFaceCutoff_bounds w j x).2

theorem interiorCutoffOperator_eq_sub (w : ℝ) (u : Fiber.CellL2) :
    interiorCutoffOperator w u = u - faceCutoffOperator w 0 u := by
  apply Fiber.cellFourier.injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [Fiber.cellMaterial_ae one_ne_zero (cellInteriorCutoff w) (cellInteriorCutoff_periodic w) u,
    Fiber.cellMaterial_ae one_ne_zero (nestedFaceCutoffBCF w 0) (nestedFaceCutoffBCF_periodic w 0) u,
    Lp.coeFn_sub (Fiber.cellFourier u) (Fiber.cellFourier (faceCutoffOperator w 0 u))]
    with q hi hf hsub
  change Fiber.cellFourier (interiorCutoffOperator w u) q =
    (Fiber.cellFourier u - Fiber.cellFourier (faceCutoffOperator w 0 u)) q
  rw [hsub, Pi.sub_apply]; simp only [interiorCutoffOperator, faceCutoffOperator]; rw [hi, hf]
  obtain ⟨x, rfl⟩ := Fiber.cellProjection_surjective (T := 1) one_ne_zero q
  rw [Fiber.materialOnTorus_projection, Fiber.materialOnTorus_projection, cellInteriorCutoff_apply,
    nestedFaceCutoffBCF_apply, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]

private def faceCutoffError {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j+1 ≤ 31) :
    Fiber.CellL2 →L[ℂ] Fiber.CellL2 :=
  Fiber.cellCutoffError one_ne_zero (nestedFaceCutoffDerivative hw hj)
    (nestedFaceCutoffDerivative_periodic hw hj)

/-- The unscaled derivative error of the interior localization. -/
def interiorCutoffError {w : ℝ} (hw : 0 < w) : Fiber.CellL2 →L[ℂ] Fiber.CellL2 :=
  Fiber.cellCutoffError one_ne_zero (cellInteriorCutoffDerivative hw)
    (cellInteriorCutoffDerivative_periodic hw)

private theorem norm_faceCutoffError_le {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j+1 ≤ 31)
    (u : Fiber.CellL2) :
    ‖faceCutoffError hw hj u‖ ≤ collarDerivativeBound / w * ‖faceCutoffOperator w (j+1) u‖ := by
  simpa [collarDerivativeBound, Finset.sum_const, nsmul_eq_mul, mul_div_assoc,
    faceCutoffError, faceCutoffOperator] using
    (Fiber.norm_cellCutoffError_apply_le_localized one_ne_zero (nestedFaceCutoffDerivative hw hj)
      (nestedFaceCutoffDerivative_periodic hw hj) (nestedFaceCutoffBCF w (j+1))
      (nestedFaceCutoffBCF_periodic w (j+1)) (fun _ => faceCutoffDerivativeConstant / w)
      (nestedFaceCutoffDerivative_localized hw hj) u)

private theorem norm_interiorCutoffError_le {w : ℝ} (hw : 0 < w) (u : Fiber.CellL2) :
    ‖interiorCutoffError hw u‖ ≤ collarDerivativeBound / w * ‖faceCutoffOperator w 1 u‖ := by
  simpa [collarDerivativeBound, Finset.sum_const, nsmul_eq_mul, mul_div_assoc,
    interiorCutoffError, faceCutoffOperator] using
    (Fiber.norm_cellCutoffError_apply_le_localized one_ne_zero (cellInteriorCutoffDerivative hw)
      (cellInteriorCutoffDerivative_periodic hw) (nestedFaceCutoffBCF w 1)
      (nestedFaceCutoffBCF_periodic w 1) (fun _ => faceCutoffDerivativeConstant / w)
      (cellInteriorCutoffDerivative_localized hw) u)

private theorem faceCutoff_graph {w : ℝ} (hw : 0 < w) {j : ℕ} (hj : j+1 ≤ 31)
    {k : Fiber.Wave} {u c : Fiber.CellL2} (h : Fiber.CellCurl (2 * Real.pi) k u c) :
    Fiber.CellCurl (2 * Real.pi) k (faceCutoffOperator w j u)
      (faceCutoffOperator w j c + faceCutoffError hw hj u) := by
  have hh : Fiber.CellCurl (2 * Real.pi / 1) k u c := by simpa only [div_one] using h
  have hg := Fiber.CellCurl.cutoff (T := 1) one_ne_zero (nestedFaceCutoffBCF w j)
    (nestedFaceCutoffBCF_periodic w j) (nestedFaceCutoffBCF_smooth w j)
    (nestedFaceCutoffDerivative hw hj) (nestedFaceCutoffDerivative_periodic hw hj)
    (nestedFaceCutoffDerivative_eq hw hj) hh
  simpa only [div_one] using hg

private theorem interiorCutoff_graph {w : ℝ} (hw : 0 < w)
    {k : Fiber.Wave} {u c : Fiber.CellL2} (h : Fiber.CellCurl (2 * Real.pi) k u c) :
    Fiber.CellCurl (2 * Real.pi) k (interiorCutoffOperator w u)
      (interiorCutoffOperator w c + interiorCutoffError hw u) := by
  have hh : Fiber.CellCurl (2 * Real.pi / 1) k u c := by simpa only [div_one] using h
  have hg := Fiber.CellCurl.cutoff (T := 1) one_ne_zero (cellInteriorCutoff w)
    (cellInteriorCutoff_periodic w) (cellInteriorCutoff_smooth w)
    (cellInteriorCutoffDerivative hw) (cellInteriorCutoffDerivative_periodic hw)
    (cellInteriorCutoffDerivative_eq hw) hh
  simpa only [div_one] using hg

/-- Exact composite-material agreement with the compressed seed on the
support of each of the face cutoffs. -/
theorem faceCutoffOperator_intertwines_sharp {w m M : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2)
    (b s : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) (hm : 0 < m) (hM : 0 < M)
    (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M)
    {j : ℕ} (hj : j+1 ≤ 31) (u : Fiber.CellL2) :
    faceCutoffOperator w j (piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl u) =
      Fiber.cellMaterial one_ne_zero s (blochPeriodic_of_invariant hs) (faceCutoffOperator w j u) := by
  apply Fiber.cutoff_intertwines_materials one_ne_zero
    (nestedFaceCutoffBCF w j) (nestedFaceCutoffBCF_periodic w j) _ _
    (fun q => (piecewiseCompositeOnTorus w b s hb hs q : ℂ))
    (Fiber.materialOnTorus one_ne_zero s (blochPeriodic_of_invariant hs))
    (piecewiseCompositeCellMaterial_ae hw hw' b s hb hs hm hM hbl hsl)
    (Fiber.cellMaterial_ae one_ne_zero s (blochPeriodic_of_invariant hs))
  apply Filter.Eventually.of_forall
  intro q
  obtain ⟨x, rfl⟩ := Fiber.cellProjection_surjective (T := 1) one_ne_zero q
  rw [Fiber.materialOnTorus_projection, Fiber.materialOnTorus_projection,
    piecewiseCompositeOnTorus_projection hw hw' b s hb hs, nestedFaceCutoffBCF_apply]
  by_cases hx : x ∈ stripe w
  · rw [show piecewiseComposite w b s x = s x by simp [piecewiseComposite, hx], mul_comm]
  · rw [nestedFaceCutoff_eq_zero_off hw hj hx, Complex.ofReal_zero, zero_mul, mul_zero]

private theorem interiorCutoffOperator_commutes_sharp {w m M : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2)
    (b s : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) (hm : 0 < m) (hM : 0 < M)
    (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M) (u : Fiber.CellL2) :
    interiorCutoffOperator w (piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl u) =
      piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl (interiorCutoffOperator w u) := by
  apply Fiber.cutoff_intertwines_materials one_ne_zero
    (cellInteriorCutoff w) (cellInteriorCutoff_periodic w) _ _
    (fun q => (piecewiseCompositeOnTorus w b s hb hs q : ℂ))
    (fun q => (piecewiseCompositeOnTorus w b s hb hs q : ℂ))
    (piecewiseCompositeCellMaterial_ae hw hw' b s hb hs hm hM hbl hsl)
    (piecewiseCompositeCellMaterial_ae hw hw' b s hb hs hm hM hbl hsl)
  exact Filter.Eventually.of_forall fun _ => mul_comm _ _

/-- Sixteen localization steps give the full pair mass near the faces and the
first-order residual of the complementary interior mode. -/
theorem interior_localization_of_face_intertwining {w C : ℝ} (hw : 0 < w)
    (A B : Fiber.CellL2 →L[ℂ] Fiber.CellL2)
    (hface : ∀ j < 17, ∀ u, faceCutoffOperator w (j+1) (A u) =
      B (faceCutoffOperator w (j+1) u))
    (hinter : ∀ u, interiorCutoffOperator w (A u) = A (interiorCutoffOperator w u))
    {N : ℕ} (hN : 0 < N) (hC : 0 ≤ C) {k : Fiber.Wave} {z : ℂ}
    (hseed : ∀ H E c d : Fiber.CellL2,
      Fiber.CellCurl (2 * Real.pi) k H c → Fiber.CellCurl (2 * Real.pi) k E d →
      ‖H‖ + ‖E‖ ≤ C / (N : ℝ) * (‖c - (N : ℂ) • B E‖ + ‖d - ((N : ℂ) * z) • H‖))
    {H E : Fiber.CellL2} (hH : Fiber.CellCurl (2 * Real.pi) k H ((N : ℂ) • A E))
    (hE : Fiber.CellCurl (2 * Real.pi) k E (((N : ℂ) * z) • H)) :
    let L := interiorCutoffOperator w
    let R := interiorCutoffError hw
    let q := C / (N : ℝ) * (collarDerivativeBound / w)
    Fiber.CellCurl (2 * Real.pi) k (L H) ((N : ℂ) • A (L E) + R H) ∧
      Fiber.CellCurl (2 * Real.pi) k (L E) (((N : ℂ) * z) • L H + R E) ∧
      ‖H - L H‖ + ‖E - L E‖ ≤ q ^ 16 * (‖H‖ + ‖E‖) ∧
      ‖R H‖ + ‖R E‖ ≤ collarDerivativeBound / w * q ^ 16 * (‖H‖ + ‖E‖) := by
  dsimp only
  let q := C / (N : ℝ) * (collarDerivativeBound / w)
  have hCN : 0 ≤ C / (N : ℝ) := div_nonneg hC (by positivity)
  have hD : 0 ≤ collarDerivativeBound / w := div_nonneg collarDerivativeBound_nonneg hw.le
  let mass (i : ℕ) := ‖faceCutoffOperator w (i+1) H‖ + ‖faceCutoffOperator w (i+1) E‖
  have hstep (i : ℕ) (hi : i < 16) : mass i ≤ q * mass (i+1) := by
    let j := i+1
    have hj : j+1 ≤ 31 := by dsimp [j]; omega
    let L := faceCutoffOperator w j
    let R := faceCutoffError hw hj
    have hhm : Fiber.CellCurl (2 * Real.pi) k (L H) ((N : ℂ) • B (L E) + R H) := by
      have h := faceCutoff_graph hw hj hH
      rw [map_smul, hface i (by omega) E] at h
      exact h
    have hem : Fiber.CellCurl (2 * Real.pi) k (L E) (((N : ℂ) * z) • L H + R E) := by
      have h := faceCutoff_graph hw hj hE
      rw [map_smul] at h
      exact h
    have hloc := hseed (L H) (L E) _ _ hhm hem
    simp only [add_sub_cancel_left] at hloc
    have hr := add_le_add (norm_faceCutoffError_le hw hj H) (norm_faceCutoffError_le hw hj E)
    rw [← mul_add] at hr
    exact hloc.trans (by simpa only [q, mass, j, mul_assoc] using mul_le_mul_of_nonneg_left hr hCN)
  have houter : mass 16 ≤ ‖H‖ + ‖E‖ :=
    add_le_add (norm_faceCutoffOperator_le w 17 H) (norm_faceCutoffOperator_le w 17 E)
  have hmass : mass 0 ≤ q ^ 16 * (‖H‖ + ‖E‖) :=
    (Maxwell.nested_cutoff_bound mass (mul_nonneg hCN hD) 16 hstep).trans
      (mul_le_mul_of_nonneg_left houter (pow_nonneg (mul_nonneg hCN hD) 16))
  let L := interiorCutoffOperator w
  let R := interiorCutoffError hw
  have hfinalH := interiorCutoff_graph hw hH
  have hfinalE := interiorCutoff_graph hw hE
  rw [map_smul, hinter E] at hfinalH
  rw [map_smul] at hfinalE
  refine ⟨hfinalH, hfinalE, ?_, ?_⟩
  · rw [interiorCutoffOperator_eq_sub, interiorCutoffOperator_eq_sub, sub_sub_cancel,
      sub_sub_cancel]
    exact (add_le_add (norm_faceCutoffOperator_le_next hw 0 H)
      (norm_faceCutoffOperator_le_next hw 0 E)).trans hmass
  · have hr := add_le_add (norm_interiorCutoffError_le hw H) (norm_interiorCutoffError_le hw E)
    rw [← mul_add] at hr
    exact hr.trans (by simpa only [mass, ← mul_assoc] using mul_le_mul_of_nonneg_left hmass hD)

/-- Sixteen localization steps give the full pair mass near the faces and the
first-order residual of the complementary interior mode. The electric field
uses the seed normalization of the period-folded estimate. -/
theorem sharpComposite_interior_localization {w m M C : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 2)
    (b s : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b)
    (hs : InvariantUnder latticeTranslate s) (hm : 0 < m) (hM : 0 < M)
    (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M)
    {N : ℕ} (hN : 0 < N) (hC : 0 ≤ C) {k : Fiber.Wave} {z : ℂ}
    (hseed : ∀ H E c d : Fiber.CellL2,
      Fiber.CellCurl (2 * Real.pi) k H c → Fiber.CellCurl (2 * Real.pi) k E d →
      ‖H‖ + ‖E‖ ≤ C / (N : ℝ) *
        (‖c - (N : ℂ) • Fiber.cellMaterial one_ne_zero s (blochPeriodic_of_invariant hs) E‖ +
          ‖d - ((N : ℂ) * z) • H‖))
    {H E : Fiber.CellL2}
    (hH : Fiber.CellCurl (2 * Real.pi) k H ((N : ℂ) •
      piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl E))
    (hE : Fiber.CellCurl (2 * Real.pi) k E (((N : ℂ) * z) • H)) :
    let A := piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl
    let L := interiorCutoffOperator w
    let R := interiorCutoffError hw
    let q := C / (N : ℝ) * (collarDerivativeBound / w)
    Fiber.CellCurl (2 * Real.pi) k (L H) ((N : ℂ) • A (L E) + R H) ∧
      Fiber.CellCurl (2 * Real.pi) k (L E) (((N : ℂ) * z) • L H + R E) ∧
      ‖H - L H‖ + ‖E - L E‖ ≤ q ^ 16 * (‖H‖ + ‖E‖) ∧
      ‖R H‖ + ‖R E‖ ≤ collarDerivativeBound / w * q ^ 16 * (‖H‖ + ‖E‖) := by
  exact interior_localization_of_face_intertwining hw _ _
    (fun j hj => faceCutoffOperator_intertwines_sharp hw hw' b s hb hs hm hM hbl hsl (by omega))
    (interiorCutoffOperator_commutes_sharp hw hw' b s hb hs hm hM hbl hsl)
    hN hC hseed hH hE

end Maxwell.CollarSmoothing
