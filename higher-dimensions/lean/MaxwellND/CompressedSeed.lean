import MaxwellND.PeriodFolding
import MaxwellND.SpatialFourier
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Integer compression of a real scalar cell multiplier. -/

noncomputable section
namespace MaxwellND.Cell

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace Topology
open MaxwellND.Smooth (cellProjection cellProjection_surjective)

local instance compressedSeedCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance compressedSeedCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance compressedSeedCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 1200000

variable {d : ℕ}

def multiplyTorus (N : ℕ) : (Torus d) →+ (Torus d) where
  toFun q := N • q
  map_zero' := nsmul_zero _
  map_add' x y := nsmul_add x y N

theorem multiplyTorus_projection (N : ℕ) (x : (Space d)) :
    multiplyTorus N (cellProjection 1 x) = cellProjection 1 ((N : ℝ) • x) := by
  funext i
  change N • ((x i / 1 : ℝ) : UnitAddCircle) = ((N * x i / 1 : ℝ) : UnitAddCircle)
  simp only [div_one, ← AddCircle.coe_nsmul, nsmul_eq_mul]

theorem multiplyTorus_preserving {N : ℕ} (hN : 0 < N) :
    MeasurePreserving (multiplyTorus N) (volume : Measure (Torus d)) volume := by
  let f := multiplyTorus (d := d) N
  have hf : Continuous f := continuous_id.nsmul N
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := cellProjection_surjective (T := 1) one_ne_zero q
    refine ⟨cellProjection 1 ((N : ℝ)⁻¹ • x), ?_⟩
    have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [show f = multiplyTorus N from rfl, multiplyTorus_projection, smul_smul,
      mul_inv_cancel₀ hNz, one_smul]
  letI := Measure.isAddHaarMeasure_map_of_isFiniteMeasure
    (volume : Measure (Torus d)) f hf hsurj
  letI := Measure.isProbabilityMeasure_map hf.measurable.aemeasurable (μ := (volume : Measure (Torus d)))
  exact ⟨hf.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

private def residueIndex {N : ℕ} (r : CellResidue d N) : (Lattice d) :=
  fun i => (r i : ℕ)

private def residueCharacter {N : ℕ} (r : CellResidue d N) : C((Torus d), ℂ) :=
  UnitAddTorus.mFourier (residueIndex r)

private theorem norm_residueCharacter {N : ℕ} (r : CellResidue d N) (q : (Torus d)) :
    ‖residueCharacter r q‖ = 1 := by
  simp [residueCharacter, UnitAddTorus.mFourier, fourier_apply, norm_prod]

private def foldTorusMemLp {N : ℕ} (hN : 0 < N) (r : CellResidue d N) (u : (TorusField d (Fin d))) :
    MemLp (fun q => residueCharacter r q • u (multiplyTorus N q)) 2 volume :=
  ((Lp.memLp u).comp_measurePreserving (multiplyTorus_preserving hN)).of_le_mul
    ((residueCharacter r).continuous.aestronglyMeasurable.smul
      ((Lp.memLp u).comp_measurePreserving (multiplyTorus_preserving hN)).1)
    (c := 1) (.of_forall fun q => by simp only [norm_smul, norm_residueCharacter, one_mul,
      Function.comp_apply, le_refl])

private def foldTorus {N : ℕ} (hN : 0 < N) (r : CellResidue d N) :
    (TorusField d (Fin d)) →ₗᵢ[ℂ] (TorusField d (Fin d)) where
  toFun u := (foldTorusMemLp hN r u).toLp _
  map_add' u v := by
    apply Lp.ext
    have huv := (multiplyTorus_preserving hN).quasiMeasurePreserving.ae
      (Lp.coeFn_add u v)
    filter_upwards [huv, (foldTorusMemLp hN r (u + v)).coeFn_toLp,
      (foldTorusMemLp hN r u).coeFn_toLp, (foldTorusMemLp hN r v).coeFn_toLp,
      Lp.coeFn_add ((foldTorusMemLp hN r u).toLp _) ((foldTorusMemLp hN r v).toLp _)]
      with q hsum huv hu hv h
    rw [huv, h, Pi.add_apply, hu, hv, hsum, Pi.add_apply, smul_add]
  map_smul' z u := by
    apply Lp.ext
    have hzu := (multiplyTorus_preserving hN).quasiMeasurePreserving.ae
      (Lp.coeFn_smul z u)
    filter_upwards [hzu, (foldTorusMemLp hN r (z • u)).coeFn_toLp,
      (foldTorusMemLp hN r u).coeFn_toLp,
      Lp.coeFn_smul z ((foldTorusMemLp hN r u).toLp _)] with q hzu hfold hu hz
    simp only [RingHom.id_apply, hfold, hz, Pi.smul_apply, hu, hzu]
    exact smul_comm _ _ _
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(foldTorusMemLp hN r u).toLp _‖ ^ 2 = ‖u‖ ^ 2
    rw [← Lp.norm_compMeasurePreserving u (multiplyTorus_preserving hN),
      cellTorus_norm_sq, cellTorus_norm_sq]
    apply integral_congr_ae
    filter_upwards [(foldTorusMemLp hN r u).coeFn_toLp,
      Lp.coeFn_compMeasurePreserving u (multiplyTorus_preserving hN)] with q hq hw
    simp only [hq, hw, norm_smul, norm_residueCharacter, one_mul, Function.comp_apply]

private theorem foldTorus_ae {N : ℕ} (hN : 0 < N) (r : CellResidue d N) (u : (TorusField d (Fin d))) :
    ∀ᵐ q ∂volume, foldTorus hN r u q = residueCharacter r q • u (multiplyTorus N q) :=
  (foldTorusMemLp hN r u).coeFn_toLp

private def embedFoldedCell {N : ℕ} (hN : 0 < N) (r : CellResidue d N) :
    (Electric d) →ₗᵢ[ℂ] (Electric d) :=
  (cellFourier d (Fin d)).symm.toLinearIsometry.comp ((foldTorus hN r).comp (cellFourier d (Fin d)).toLinearIsometry)

private theorem mFourier_multiplyTorus {N : ℕ} (r : CellResidue d N) (n : (Lattice d))
    (q : (Torus d)) :
    residueCharacter r q * UnitAddTorus.mFourier n (multiplyTorus N q) =
      UnitAddTorus.mFourier (foldedIndex N r n) q := by
  obtain ⟨x, rfl⟩ := cellProjection_surjective (T := 1) one_ne_zero q
  rw [multiplyTorus_projection]
  simp only [residueCharacter, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    cellProjection, div_one, Pi.smul_apply, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one,
    div_one, ← Finset.prod_mul_distrib, ← Complex.exp_add, residueIndex, foldedIndex]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  push_cast
  ring

private theorem cellFourier_single_ae (m : Lattice d) (v : ElectricMode d) :
    ∀ᵐ q ∂volume, (cellFourier d (Fin d)) (lp.single 2 m v) q =
      UnitAddTorus.mFourier m q • v := by
  classical
  let plane : C(Torus d, ElectricMode d) :=
    ⟨fun q => UnitAddTorus.mFourier m q • v, (UnitAddTorus.mFourier m).continuous.smul continuous_const⟩
  let P := ContinuousMap.toLp 2 volume ℂ plane
  have hP : P =ᵐ[volume] plane := ContinuousMap.coeFn_toLp volume plane
  have he : (cellFourier d (Fin d)).symm P = lp.single 2 m v := by
    ext l i
    rw [cellFourier_symm_apply]
    let u := (v i) • UnitAddTorus.mFourierLp 2 m
    have hU : ∀ᵐ q ∂volume, u q = (v i) * UnitAddTorus.mFourier m q := by
      filter_upwards [Lp.coeFn_smul (v i) (UnitAddTorus.mFourierLp 2 m),
        UnitAddTorus.coeFn_mFourierLp 2 m] with q hu hq
      change u q = (v i) * UnitAddTorus.mFourier m q
      rw [show u q = (v i) * ((UnitAddTorus.mFourierLp 2 m : Lp ℂ 2 volume) q) from hu, hq]
    have hac : UnitAddTorus.mFourierCoeff (fun x => P x i) l = UnitAddTorus.mFourierCoeff u l := by
      apply integral_congr_ae
      filter_upwards [hP, hU] with q hq hu
      change UnitAddTorus.mFourier (-l) q • P q i = UnitAddTorus.mFourier (-l) q • u q
      rw [hq, hu]
      change _ • (UnitAddTorus.mFourier m q * v i) = _
      rw [mul_comm (UnitAddTorus.mFourier m q)]
    rw [hac, ← UnitAddTorus.mFourierBasis_repr]
    have hb : UnitAddTorus.mFourierBasis (d := Fin d) m = UnitAddTorus.mFourierLp 2 m := by simp
    dsimp only [u]
    rw [← hb, map_smul, HilbertBasis.repr_self]
    by_cases eq : l = m
    · subst l
      simp [lp.coeFn_single]
    · simp [lp.coeFn_single, eq]
  rw [← he, LinearIsometryEquiv.apply_symm_apply]
  exact hP

private theorem embedFoldedCell_single {N : ℕ} (hN : 0 < N) (r : CellResidue d N)
    (m : Lattice d) (v : ElectricMode d) :
    embedFoldedCell hN r (lp.single 2 m v) = lp.single 2 (foldedIndex N r m) v := by
  let F := cellFourier d (Fin d)
  apply F.injective
  change F (F.symm (foldTorus hN r (F (lp.single 2 m v)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [foldTorus_ae hN r (F (lp.single 2 m v)),
    (multiplyTorus_preserving hN).quasiMeasurePreserving.ae (cellFourier_single_ae m v),
    cellFourier_single_ae (foldedIndex N r m) v] with q hq hn hm
  rw [hq, hn, hm, smul_smul, mFourier_multiplyTorus]

private theorem inner_embedFoldedCell {N : ℕ} (hN : 0 < N) (r : CellResidue d N)
    (u v : Electric d) : inner ℂ u (embedFoldedCell hN r v) = inner ℂ (restrictFoldedCell hN r u) v := by
  classical
  have hs := lp.hasSum_single (p := 2) (by norm_num) v
  let f := (innerSL ℂ u).comp (embedFoldedCell hN r).toContinuousLinearMap
  let g := innerSL ℂ (restrictFoldedCell hN r u)
  have hF := f.hasSum hs
  have hG := g.hasSum hs
  have h (m : Lattice d) : f (lp.single 2 m (v m)) = g (lp.single 2 m (v m)) := by
    change inner ℂ u (embedFoldedCell hN r (lp.single 2 m (v m))) =
      inner ℂ (restrictFoldedCell hN r u) (lp.single 2 m (v m))
    rw [embedFoldedCell_single, lp.inner_single_right, lp.inner_single_right, restrictFoldedCell_apply]
  simp_rw [h] at hF
  exact hF.unique hG

/-- Bounded scalar material compressed by a positive integer on the unit torus. -/
def compressedTorusScalar (N : ℕ) (s : Torus d → ℝ) : Torus d → ℝ := s ∘ multiplyTorus N

theorem compressedTorusScalar_measurable {N : ℕ} (hN : 0 < N)
    {s : Torus d → ℝ} (hs : AEMeasurable s volume) :
    AEMeasurable (compressedTorusScalar N s) volume :=
  hs.comp_quasiMeasurePreserving (multiplyTorus_preserving hN).quasiMeasurePreserving

theorem compressedTorusScalar_bound {N : ℕ} (hN : 0 < N)
    {s : Torus d → ℝ} {M : ℝ} (hM : ∀ᵐ x ∂volume, |s x| ≤ M) :
    ∀ᵐ x ∂volume, |compressedTorusScalar N s x| ≤ M :=
  (multiplyTorus_preserving hN).quasiMeasurePreserving.ae hM

theorem compressedTorusScalar_projection (N : ℕ) (s : Torus d → ℝ) (x : Space d) :
    compressedTorusScalar N s (cellProjection 1 x) = s (cellProjection 1 ((N : ℝ) • x)) := by
  rw [compressedTorusScalar, Function.comp_apply, multiplyTorus_projection]

private theorem embedFoldedCell_scalarMaterial {N : ℕ} (hN : 0 < N) (r : CellResidue d N)
    (s : Torus d → ℝ) (hs : AEMeasurable s volume) {M : ℝ} (hM : ∀ᵐ q ∂volume, |s q| ≤ M)
    (v : Electric d) :
    embedFoldedCell hN r (scalarMaterial s hs hM v) =
      scalarMaterial (compressedTorusScalar N s) (compressedTorusScalar_measurable hN hs)
        (compressedTorusScalar_bound hN hM) (embedFoldedCell hN r v) := by
  let F := cellFourier d (Fin d)
  apply F.injective
  have hfold (u : Electric d) : F (embedFoldedCell hN r u) = foldTorus hN r (F u) :=
    F.apply_symm_apply _
  apply Lp.ext
  filter_upwards [foldTorus_ae hN r (F (scalarMaterial s hs hM v)),
    (multiplyTorus_preserving hN).quasiMeasurePreserving.ae (scalarMaterial_ae s hs hM v),
    foldTorus_ae hN r (F v),
    scalarMaterial_ae (compressedTorusScalar N s) (compressedTorusScalar_measurable hN hs)
      (compressedTorusScalar_bound hN hM) (embedFoldedCell hN r v)]
    with q hleft hsub hbase hright
  change F (embedFoldedCell hN r (scalarMaterial s hs hM v)) q =
    F (scalarMaterial (compressedTorusScalar N s) (compressedTorusScalar_measurable hN hs)
       (compressedTorusScalar_bound hN hM) (embedFoldedCell hN r v)) q
  rw [hfold, hleft, hsub, hright, hfold, hbase]
  exact smul_comm _ _ _

/-- The actual compressed real multiplier restricts to the seed on every residue block. -/
theorem restrictFoldedCell_scalarMaterial {N : ℕ} (hN : 0 < N) (r : CellResidue d N)
    (s : Torus d → ℝ) (hs : AEMeasurable s volume) {M : ℝ} (hM : ∀ᵐ q ∂volume, |s q| ≤ M)
    (u : Electric d) :
    restrictFoldedCell hN r (scalarMaterial (compressedTorusScalar N s)
      (compressedTorusScalar_measurable hN hs) (compressedTorusScalar_bound hN hM) u) =
      scalarMaterial s hs hM (restrictFoldedCell hN r u) := by
  apply ext_inner_right ℂ
  intro v
  let A := scalarMaterial s hs hM
  let A_N := scalarMaterial (compressedTorusScalar N s)
    (compressedTorusScalar_measurable hN hs) (compressedTorusScalar_bound hN hM)
  have h₁ : inner ℂ (A_N u) (embedFoldedCell hN r v) =
      inner ℂ u (A_N (embedFoldedCell hN r v)) :=
    (scalarMaterial_symmetric _ (compressedTorusScalar_measurable hN hs)
      (compressedTorusScalar_bound hN hM)) _ _
  have h₂ : inner ℂ (A (restrictFoldedCell hN r u)) v =
      inner ℂ (restrictFoldedCell hN r u) (A v) :=
    (scalarMaterial_symmetric s hs hM) _ _
  have hf : embedFoldedCell hN r (A v) = A_N (embedFoldedCell hN r v) :=
    embedFoldedCell_scalarMaterial hN r s hs hM v
  change inner ℂ (restrictFoldedCell hN r (A_N u)) v = _
  rw [← inner_embedFoldedCell, h₁, ← hf, inner_embedFoldedCell, h₂]

/-- Integer compression gives the first-order gain required by collar localization. -/
theorem seedEstimate_compressedScalar {N : ℕ} (hN : 0 < N) {k : Symbol.Wavevector d}
    (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 2 * Real.pi)
    (s : Torus d → ℝ) (hs : AEMeasurable s volume) {M : ℝ} (hM : ∀ᵐ q ∂volume, |s q| ≤ M)
    {ω K : ℝ} (hK : 0 ≤ K)
    (hseed : ∀ k', (∀ i, 0 ≤ k' i ∧ k' i ≤ 2 * Real.pi) →
      SeedEstimate k' (scalarMaterial s hs hM) ω K) :
    SeedEstimate k (scalarMaterial (compressedTorusScalar N s)
      (compressedTorusScalar_measurable hN hs) (compressedTorusScalar_bound hN hM))
      ((N : ℝ) * ω) (2*K / (N : ℝ)) :=
  seedEstimate_folded hN _ _ hK (fun r => restrictFoldedCell_scalarMaterial hN r s hs hM)
    (fun r => hseed _ (foldedMomentum_mem_box hN hk r))

end MaxwellND.Cell
