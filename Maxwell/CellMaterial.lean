import Maxwell.CellFourier

/-! # Physical material multiplication in the cell Fourier space -/

noncomputable section
namespace Maxwell.Fiber

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal InnerProductSpace ContDiff

local instance materialMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance materialProbabilityMeasureUnitAddCircle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem memLp_cell_smul (a : C(Bloch.BrillouinTorus, ℂ)) {M : ℝ}
    (hM : ∀ q, ‖a q‖ ≤ M) (u : CellTorusL2) :
    MemLp (fun q => a q • u q) 2 (volume : Measure Bloch.BrillouinTorus) :=
  (Lp.memLp u).of_le_mul (a.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
    (.of_forall fun q => (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM q) (norm_nonneg _)))

private def cellMulLinear (a : C(Bloch.BrillouinTorus, ℂ)) {M : ℝ}
    (hM : ∀ q, ‖a q‖ ≤ M) : CellTorusL2 →ₗ[ℂ] CellTorusL2 where
  toFun u := (memLp_cell_smul a hM u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u v, (memLp_cell_smul a hM (u + v)).coeFn_toLp,
      (memLp_cell_smul a hM u).coeFn_toLp, (memLp_cell_smul a hM v).coeFn_toLp,
      Lp.coeFn_add ((memLp_cell_smul a hM u).toLp _) ((memLp_cell_smul a hM v).toLp _)]
      with q huv hsum hu hv hadd
    simp only [hsum, hadd, huv, Pi.add_apply, hu, hv, smul_add]
  map_smul' z u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul z u, (memLp_cell_smul a hM (z • u)).coeFn_toLp,
      (memLp_cell_smul a hM u).coeFn_toLp,
      Lp.coeFn_smul z ((memLp_cell_smul a hM u).toLp _)] with q hzu hprod hu hsmul
    simp only [RingHom.id_apply, hprod, hsmul, hzu, Pi.smul_apply, hu]
    exact smul_comm _ _ _

private def cellMul (a : C(Bloch.BrillouinTorus, ℂ)) {M : ℝ}
    (hM : ∀ q, ‖a q‖ ≤ M) : CellTorusL2 →L[ℂ] CellTorusL2 :=
  (cellMulLinear a hM).mkContinuous M fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(memLp_cell_smul a hM u).coeFn_toLp] with q hu
    change ‖(memLp_cell_smul a hM u).toLp _ q‖ ≤ M * ‖u q‖
    rw [hu]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hM q) (norm_nonneg _))

private theorem cellMul_ae (a : C(Bloch.BrillouinTorus, ℂ)) {M : ℝ}
    (hM : ∀ q, ‖a q‖ ≤ M) (u : CellTorusL2) :
    ∀ᵐ q ∂volume, cellMul a hM u q = a q • u q :=
  (memLp_cell_smul a hM u).coeFn_toLp

/-- The unscaled physical material on the fractional coordinate torus. -/
def materialOnTorus {T : ℝ} (hT : T ≠ 0) (ε : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) : C(Bloch.BrillouinTorus, ℂ) :=
  descendCell hT hp (Complex.continuous_ofReal.comp ε.continuous)

@[simp] theorem materialOnTorus_projection {T : ℝ} (hT : T ≠ 0) (ε : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) (x : Bloch.Space) :
    materialOnTorus hT ε hp (cellProjection T x) = (ε x : ℂ) :=
  descendCell_projection hT hp _ x

theorem norm_materialOnTorus_le {T : ℝ} (hT : T ≠ 0) (ε : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) (q : Bloch.BrillouinTorus) :
    ‖materialOnTorus hT ε hp q‖ ≤ ‖ε‖ := by
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  simpa only [materialOnTorus_projection, Complex.norm_real] using ε.norm_coe_le_norm x

/-- Cell Fourier representation of multiplication by the continuous periodic scalar dielectric. -/
def cellMaterial {T : ℝ} (hT : T ≠ 0) (ε : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) : CellL2 →L[ℂ] CellL2 :=
  cellFourier.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((cellMul (materialOnTorus hT ε hp) (norm_materialOnTorus_le hT ε hp)).comp
      cellFourier.toLinearIsometry.toContinuousLinearMap)

theorem cellMaterial_ae {T : ℝ} (hT : T ≠ 0) (ε : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) (u : CellL2) :
    ∀ᵐ q ∂volume, cellFourier (cellMaterial hT ε hp u) q =
      materialOnTorus hT ε hp q • cellFourier u q := by
  have h : cellFourier (cellMaterial hT ε hp u) =
      cellMul (materialOnTorus hT ε hp) (norm_materialOnTorus_le hT ε hp) (cellFourier u) :=
    cellFourier.apply_symm_apply _
  rw [h]
  exact cellMul_ae _ _ _

theorem norm_cellMaterial_le {T : ℝ} (hT : T ≠ 0) (ε : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) :
    ‖cellMaterial hT ε hp‖ ≤ ‖ε‖ := by
  apply (cellMaterial hT ε hp).opNorm_le_bound (norm_nonneg ε)
  intro u
  rw [← cellFourier.norm_map (cellMaterial hT ε hp u), ← cellFourier.norm_map u]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cellMaterial_ae hT ε hp u] with q hq
  rw [hq, norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_materialOnTorus_le hT ε hp q) (norm_nonneg _)

theorem cellMaterial_coercive {T : ℝ} (hT : T ≠ 0) (ε : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) {m : ℝ}
    (hε : ∀ x, m ≤ ε x) (u : CellL2) :
    m * ‖u‖ ^ 2 ≤ (inner ℂ u (cellMaterial hT ε hp u)).re := by
  let v := cellFourier u
  let a := materialOnTorus hT ε hp
  let w := cellMul a (norm_materialOnTorus_le hT ε hp) v
  have hinner : inner ℂ u (cellMaterial hT ε hp u) = inner ℂ v w := by
    rw [← cellFourier.inner_map_map]
    change inner ℂ v (cellFourier (cellFourier.symm w)) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hinner, ← cellFourier.norm_map u, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change m * (inner ℂ v v).re ≤ (inner ℂ v w).re
  rw [L2.inner_def, L2.inner_def]
  change m * RCLike.re (∫ q, inner ℂ (v q) (v q)) ≤
    RCLike.re (∫ q, inner ℂ (v q) (w q))
  have h1 := L2.integrable_inner (𝕜 := ℂ) v v
  have h2 := L2.integrable_inner (𝕜 := ℂ) v w
  rw [← integral_re h1, ← integral_re h2, ← integral_const_mul]
  apply integral_mono_ae (h1.re.const_mul _) h2.re
  filter_upwards [cellMul_ae a (norm_materialOnTorus_le hT ε hp) v] with q hw
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  change m * (inner ℂ (v _) (v _)).re ≤ (inner ℂ (v _) (w _)).re
  rw [show w (cellProjection T x) = _ from hw, inner_smul_right, show a (cellProjection T x) = (ε x : ℂ) from materialOnTorus_projection hT ε hp x,
    Complex.re_ofReal_mul]
  change m * RCLike.re (inner ℂ (v (cellProjection T x)) (v (cellProjection T x))) ≤
    ε x * RCLike.re (inner ℂ (v (cellProjection T x)) (v (cellProjection T x)))
  exact mul_le_mul_of_nonneg_right (hε x) (inner_self_nonneg (𝕜 := ℂ))

private theorem periodic_mul {T : ℝ} {f g : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hg : Bloch.Periodic T g) : Bloch.Periodic T (f * g) :=
  fun n x => by simp only [Pi.mul_apply, hf n x, hg n x]

theorem cellMaterial_cellVector {T : ℝ} (hT : T ≠ 0) (ε : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) {F : Bloch.VectorField}
    (hFp : ∀ i, Bloch.Periodic T (F i)) (hFc : ∀ i, Continuous (F i)) :
    cellMaterial hT ε hp (cellFourier.symm (cellVector hT hFp hFc)) =
      cellFourier.symm (cellVector (F := fun i x => (ε x : ℂ) * F i x) hT
        (fun i => periodic_mul hp (hFp i))
        (fun i => (Complex.continuous_ofReal.comp ε.continuous).mul (hFc i))) := by
  let a := materialOnTorus hT ε hp
  let u := cellVector hT hFp hFc
  let hGp : ∀ i, Bloch.Periodic T (fun x => (ε x : ℂ) * F i x) :=
    fun i => periodic_mul hp (hFp i)
  let hGc : ∀ i, Continuous (fun x => (ε x : ℂ) * F i x) :=
    fun i => (Complex.continuous_ofReal.comp ε.continuous).mul (hFc i)
  change cellFourier.symm (cellMul a (norm_materialOnTorus_le hT ε hp)
    (cellFourier (cellFourier.symm u))) = cellFourier.symm (cellVector hT hGp hGc)
  rw [LinearIsometryEquiv.apply_symm_apply]
  congr 1
  apply Lp.ext
  filter_upwards [cellMul_ae a (norm_materialOnTorus_le hT ε hp) u,
    cellVector_ae hT hFp hFc, cellVector_ae hT hGp hGc] with q hm hu hv
  rw [hm, show u q = _ from hu, hv]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  apply PiLp.ext
  intro i
  simp only [PiLp.smul_apply, descendCell_projection,
    show a (cellProjection T x) = (ε x : ℂ) from materialOnTorus_projection hT ε hp x, smul_eq_mul]

end Maxwell.Fiber
