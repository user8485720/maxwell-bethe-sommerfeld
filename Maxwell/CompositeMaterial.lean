import Maxwell.CollarRetention

/-! # Quantitative direct and inverse material bounds for a sharp composite -/
noncomputable section
namespace Maxwell.Fiber
open MeasureTheory
open scoped InnerProductSpace

/-- Direct and reciprocal cell actions, with constants independent of scale. -/
structure MaterialInverseBounds (A : CellL2 →L[ℂ] CellL2) (m M : ℝ) where
  inverse : CellL2 →L[ℂ] CellL2
  norm_le : ‖A‖ ≤ M
  coercive : ∀ x, m*‖x‖^2 ≤ (inner ℂ x (A x)).re
  selfAdjoint : IsSelfAdjoint A
  inverse_norm_le : ‖inverse‖ ≤ m⁻¹
  inverse_coercive : ∀ x, M⁻¹*‖x‖^2 ≤ (inner ℂ x (inverse x)).re
  inverse_selfAdjoint : IsSelfAdjoint inverse
  leftInverse : ∀ x, inverse (A x) = x
  rightInverse : ∀ x, A (inverse x) = x

theorem norm_conjugateReciprocal_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : CellL2 ≃ₗᵢ[ℂ] Lp Polarization 2 μ) (ε : X → ℝ)
    (hε : AEMeasurable ε μ) {m : ℝ} (hm : 0 < m) (hl : ∀ᵐ x ∂μ, m ≤ ε x) :
    ‖conjugateReciprocal F ε hε hm hl‖ ≤ m⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le)
  intro x
  change ‖F.symm (l2ReciprocalMultiplier (E := Polarization) ε hε hm hl (F x))‖ ≤ _
  rw [F.symm.norm_map]
  calc
    _ ≤ ‖l2ReciprocalMultiplier (E := Polarization) ε hε hm hl‖ * ‖F x‖ :=
      (l2ReciprocalMultiplier (E := Polarization) ε hε hm hl).le_opNorm _
    _ ≤ m⁻¹ * ‖F x‖ := mul_le_mul_of_nonneg_right
      (l2ReciprocalMultiplier_norm_le (E := Polarization) ε hε hm hl) (norm_nonneg _)
    _ = _ := by rw [F.norm_map]

end Maxwell.Fiber
namespace Maxwell.CollarSmoothing
open Set MeasureTheory Fiber
open scoped BoundedContinuousFunction InnerProductSpace
local instance materialBoundsMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The sharp composite and its actual reciprocal satisfy uniform operator bounds
with the same ellipticity constants as the two constituents. -/
def piecewiseCompositeMaterialBounds {w m M : ℝ} (hw : 0 < w) (hw' : w ≤ 1/2)
    (b s : Space →ᵇ ℝ) (hb : InvariantUnder latticeTranslate b) (hs : InvariantUnder latticeTranslate s)
    (hm : 0 < m) (hM : 0 < M) (hbl : ∀ x, b x ∈ Icc m M) (hsl : ∀ x, s x ∈ Icc m M) :
    MaterialInverseBounds (piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl) m M := by
  let ε := piecewiseCompositeOnTorus w b s hb hs
  let A := piecewiseCompositeCellMaterial hw hw' b s hb hs hm hM hbl hsl
  have hε : AEMeasurable ε volume := (piecewiseCompositeOnTorus_measurable w b s hb hs).aemeasurable
  have he (q : Bloch.BrillouinTorus) : ε q ∈ Icc m M := piecewiseCompositeOnTorus_mem_Icc hw hw' b s hb hs hbl hsl q
  have hl : ∀ᵐ q ∂volume, m ≤ ε q := .of_forall fun q => (he q).1
  have hhi : ∀ᵐ q ∂volume, ε q ≤ M := .of_forall fun q => (he q).2
  have hli : ∀ᵐ q ∂volume, M⁻¹ ≤ (ε q)⁻¹ := .of_forall fun q => inv_anti₀ (hm.trans_le (he q).1) (he q).2
  have hhi' : ∀ᵐ q ∂volume, (ε q)⁻¹ ≤ m⁻¹ := .of_forall fun q => inv_anti₀ hm (he q).1
  let T := conjugateReciprocal cellFourier ε hε hm hl
  have heqT (u : CellL2) : ∀ᵐ q ∂volume, cellFourier (T u) q =
      ((ε q : ℂ)⁻¹) • cellFourier u q := by
    have hequiv : cellFourier (T u) = l2ReciprocalMultiplier ε hε hm hl (cellFourier u) :=
      cellFourier.apply_symm_apply _
    rw [hequiv]
    exact l2ReciprocalMultiplier_ae ε hε hm hl _
  have heqA (u : CellL2) : ∀ᵐ q ∂volume, cellFourier (A u) q = (ε q : ℂ) • cellFourier u q :=
    piecewiseCompositeCellMaterial_ae hw hw' b s hb hs hm hM hbl hsl u
  have hne (q : Bloch.BrillouinTorus) : (ε q : ℂ) ≠ 0 := by exact_mod_cast (hm.trans_le (he q).1).ne'
  refine ⟨T,?_,?_,conjugateReciprocal_isSelfAdjoint _ _ _ _ _,norm_conjugateReciprocal_le _ _ _ _ _,
    ?_,conjugateReciprocal_isSelfAdjoint _ _ _ _ _,?_,?_⟩
  · simpa only [inv_inv] using
      norm_conjugateReciprocal_le cellFourier (fun q => (ε q)⁻¹) hε.inv (inv_pos.mpr hM) hli
  · intro x
    rw [piecewiseCompositeCellMaterial, conjugateReciprocal_inner, ← cellFourier.norm_map x]
    simpa only [inv_inv] using l2ReciprocalMultiplier_quadratic_lower (fun q => (ε q)⁻¹)
      hε.inv (inv_pos.mpr hM) hli hhi' (cellFourier x)
  · intro x
    change _ ≤ (inner ℂ x (conjugateReciprocal cellFourier ε hε hm hl x)).re
    rw [conjugateReciprocal_inner, ← cellFourier.norm_map x]
    exact l2ReciprocalMultiplier_quadratic_lower ε hε hm hl hhi (cellFourier x)
  · intro x
    apply cellFourier.injective
    apply Lp.ext
    filter_upwards [heqT (A x), heqA x] with q h₁ h₂
    rw [h₁,h₂,inv_smul_smul₀ (hne q)]
  · intro x
    apply cellFourier.injective
    apply Lp.ext
    filter_upwards [heqA (T x), heqT x] with q h₁ h₂
    rw [h₁,h₂,smul_inv_smul₀ (hne q)]

end Maxwell.CollarSmoothing
