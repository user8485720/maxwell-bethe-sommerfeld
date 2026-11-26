import Maxwell.CellMaterial

/-! # The physical diagonal tensor in Fourier-cell coordinates -/
noncomputable section
namespace Maxwell.Fiber
open Filter MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace
local instance diagonalTorusMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private def axisProject (i : Axis) : Polarization →L[ℂ] Polarization :=
  (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Axis => ℂ) i).smulRight (WithLp.toLp 2 (Pi.single i (1 : ℂ)))

private theorem axisProject_apply (i j : Axis) (v : Polarization) :
    axisProject i v j = if i = j then v i else 0 := by
  change (v i) * ((Pi.single i (1 : ℂ) : Axis → ℂ) j) = _
  by_cases h : i = j
  · subst j; simp
  · simp [h]

private def coordinatePart (i : Axis) : CellL2 →L[ℂ] CellL2 :=
  cellFourier.symm.toLinearIsometry.toContinuousLinearMap.comp
    (((axisProject i).compLpL 2 (volume : Measure Bloch.BrillouinTorus)).comp
      cellFourier.toLinearIsometry.toContinuousLinearMap)

private theorem coordinatePart_ae (i : Axis) (u : CellL2) :
    ∀ᵐ q ∂volume, cellFourier (coordinatePart i u) q = axisProject i (cellFourier u q) := by
  rw [show cellFourier (coordinatePart i u) =
    (axisProject i).compLpL 2 volume (cellFourier u) from cellFourier.apply_symm_apply _]
  exact (axisProject i).coeFn_compLpL _

/-- Multiplication by a real, diagonal, spatially varying dielectric. -/
def diagonalMaterial {T : ℝ} (hT : T ≠ 0) (b : Axis → Bloch.Space →ᵇ ℝ)
    (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ))) : CellL2 →L[ℂ] CellL2 :=
  ∑ i, (coordinatePart i).comp (cellMaterial hT (b i) (hp i))

private theorem cellTorus_finset_sum_ae (s : Finset Axis) (f : Axis → CellTorusL2) :
    ∀ᵐ q ∂volume, (∑ i ∈ s, f i) q = ∑ i ∈ s, f i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero Polarization 2 (volume : Measure Bloch.BrillouinTorus))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with q h e
    rw [h, Pi.add_apply, e, Finset.sum_insert hi]

theorem diagonalMaterial_ae {T : ℝ} (hT : T ≠ 0) (b : Axis → Bloch.Space →ᵇ ℝ)
    (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ))) (u : CellL2) :
    ∀ᵐ q ∂volume, ∀ j, cellFourier (diagonalMaterial hT b hp u) q j =
      materialOnTorus hT (b j) (hp j) q * cellFourier u q j := by
  let w (i : Axis) := cellMaterial hT (b i) (hp i) u
  have he : cellFourier (diagonalMaterial hT b hp u) = ∑ i, cellFourier (coordinatePart i (w i)) := by
    simp only [diagonalMaterial, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, map_sum, w]
  rw [he]
  filter_upwards [cellTorus_finset_sum_ae Finset.univ (fun i => cellFourier (coordinatePart i (w i))),
    ae_all_iff.mpr (fun i => coordinatePart_ae i (w i)),
    ae_all_iff.mpr (fun i => cellMaterial_ae hT (b i) (hp i) u)] with q hsum hproj hmul j
  rw [hsum]
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Axis => ℂ) j) (∑ i, cellFourier (coordinatePart i (w i)) q) = _
  rw [map_sum]
  change (∑ i, cellFourier (coordinatePart i (w i)) q j) = _
  simp only [hproj, axisProject_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change cellFourier (w j) q j = _
  rw [show cellFourier (w j) q = _ from hmul j]
  rfl

theorem diagonalMaterial_cellVector {T : ℝ} (hT : T ≠ 0) (b : Axis → Bloch.Space →ᵇ ℝ)
    (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ))) {U : Bloch.VectorField}
    (hU : ∀ i, Bloch.Periodic T (U i)) (hc : ∀ i, Continuous (U i)) :
    diagonalMaterial hT b hp (cellFourier.symm (cellVector hT hU hc)) =
      cellFourier.symm (cellVector (F := fun i x => (b i x : ℂ) * U i x) hT
        (fun i n x => congrArg₂ (· * ·) (hp i n x) (hU i n x))
        (fun i => (Complex.continuous_ofReal.comp (b i).continuous).mul (hc i))) := by
  apply cellFourier.injective
  rw [cellFourier.apply_symm_apply]
  apply Lp.ext
  filter_upwards [diagonalMaterial_ae hT b hp (cellFourier.symm (cellVector hT hU hc)),
    cellVector_ae hT hU hc, cellVector_ae (F := fun i x => (b i x : ℂ) * U i x) hT _ _] with q hd hu hv
  apply PiLp.ext
  intro i
  rw [hd, cellFourier.apply_symm_apply, hu, hv]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  simp only [materialOnTorus_projection, descendCell_projection]

private theorem selfAdjoint_of_diagonal_action {T : ℝ} (hT : T ≠ 0) (b : Axis → Bloch.Space →ᵇ ℝ)
    (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ))) (A : CellL2 →L[ℂ] CellL2)
    (h : ∀ u, ∀ᵐ q ∂volume, ∀ i, cellFourier (A u) q i =
      materialOnTorus hT (b i) (hp i) q * cellFourier u q i) : IsSelfAdjoint A := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ (A u) v = inner ℂ u (A v)
  rw [← cellFourier.inner_map_map (A u) v, ← cellFourier.inner_map_map u (A v), L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h u, h v] with q hu hv
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  simp only [PiLp.inner_apply, RCLike.inner_apply, hu, hv, materialOnTorus_projection, map_mul,
    Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem diagonalMaterial_isSelfAdjoint {T : ℝ} (hT : T ≠ 0) (b : Axis → Bloch.Space →ᵇ ℝ)
    (hp : ∀ i, Bloch.Periodic T (fun x => (b i x : ℂ))) : IsSelfAdjoint (diagonalMaterial hT b hp) :=
  selfAdjoint_of_diagonal_action hT b hp _ (diagonalMaterial_ae hT b hp)

theorem cellMaterial_isSelfAdjoint {T : ℝ} (hT : T ≠ 0) (b : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic T (fun x => (b x : ℂ))) : IsSelfAdjoint (cellMaterial hT b hp) := by
  apply selfAdjoint_of_diagonal_action hT (fun _ => b) (fun _ => hp) _
  intro u
  filter_upwards [cellMaterial_ae hT b hp u] with q h i
  rw [h]
  rfl

end Maxwell.Fiber
