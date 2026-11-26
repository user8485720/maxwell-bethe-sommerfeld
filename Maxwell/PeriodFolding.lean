import Maxwell.CellMaterial
import Maxwell.PlaneTests
import Maxwell.SeedEstimate
import Maxwell.SeedScaling
import Maxwell.BrillouinBox
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Folding the unit-cell Fourier graph of an integer-compressed periodic material -/

noncomputable section
namespace Maxwell.Fiber

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000

/-- The residue of a three-dimensional integer Fourier index modulo a positive scale. -/
abbrev CellResidue (N : ℕ) := Axis → Fin N

/-- Insert a subcell Fourier index in the specified parent-cell residue class. -/
def foldedIndex (N : ℕ) (r : CellResidue N) (n : Lattice) : Lattice :=
  fun i => (N : ℤ) * n i + (r i : ℕ)

private theorem foldedIndex_injective {N : ℕ} (hN : 0 < N) (r : CellResidue N) :
    Function.Injective (foldedIndex N r) := by
  intro n m h
  funext i
  have he := congrFun h i
  change (N : ℤ) * n i + (r i : ℕ) = (N : ℤ) * m i + (r i : ℕ) at he
  exact mul_left_cancel₀ (by exact_mod_cast hN.ne') (add_right_cancel he)

/-- Componentwise Euclidean division gives all parent-cell indices exactly once. -/
def foldedIndexEquiv {N : ℕ} (hN : 0 < N) : CellResidue N × Lattice ≃ Lattice where
  toFun p := foldedIndex N p.1 p.2
  invFun n := (fun i => ⟨(n i % (N : ℤ)).toNat, by
    have hN' : 0 < (N : ℤ) := by exact_mod_cast hN
    exact (Int.toNat_lt (Int.emod_nonneg _ hN'.ne')).2 (Int.emod_lt_of_pos _ hN')⟩, fun i => n i / (N : ℤ))
  left_inv := by
    rintro ⟨r, n⟩
    have hN' : 0 < (N : ℤ) := by exact_mod_cast hN
    have hmod (i : Axis) : foldedIndex N r n i % (N : ℤ) = (r i : ℕ) := by
      dsimp [foldedIndex]
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity)]
      exact_mod_cast (r i).isLt
    refine Prod.ext (funext fun i => Fin.ext (by simp [hmod])) (funext fun i => ?_)
    have h := Int.mul_ediv_add_emod (foldedIndex N r n i) (N : ℤ)
    rw [hmod] at h
    exact mul_left_cancel₀ hN'.ne' (add_right_cancel h)
  right_inv := by
    intro n
    funext i
    dsimp [foldedIndex]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN.ne'))]
    exact Int.mul_ediv_add_emod _ _

private theorem cellNormSq_sum (u : CellL2) : HasSum (fun n => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

/-- Restrict a parent-cell Fourier vector to one residue class and use subcell coordinates. -/
def restrictFoldedCell {N : ℕ} (hN : 0 < N) (r : CellResidue N) : CellL2 →ₗ[ℂ] CellL2 where
  toFun u := ⟨fun n => u (foldedIndex N r n), by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (cellNormSq_sum u).summable.comp_injective (foldedIndex_injective hN r)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictFoldedCell_apply {N : ℕ} (hN : 0 < N) (r : CellResidue N)
    (u : CellL2) (n : Lattice) : restrictFoldedCell hN r u n = u (foldedIndex N r n) := rfl

/-- Parseval for the orthogonal splitting into the N³ residue classes. -/
theorem norm_sq_eq_sum_restrictFoldedCell {N : ℕ} (hN : 0 < N) (u : CellL2) :
    ‖u‖ ^ 2 = ∑ r : CellResidue N, ‖restrictFoldedCell hN r u‖ ^ 2 := by
  classical
  let e := foldedIndexEquiv hN
  let f (p : CellResidue N × Lattice) := ‖u (e p)‖ ^ 2
  have hf : Summable f := (cellNormSq_sum u).summable.comp_injective e.injective
  calc
    ‖u‖ ^ 2 = ∑' n : Lattice, ‖u n‖ ^ 2 := (cellNormSq_sum u).tsum_eq.symm
    _ = ∑' p, f p := (e.tsum_eq _).symm
    _ = ∑' r : CellResidue N, ∑' n : Lattice, f (r, n) := hf.tsum_prod
    _ = ∑ r : CellResidue N, ‖restrictFoldedCell hN r u‖ ^ 2 := by
      rw [tsum_fintype]
      exact Finset.sum_congr rfl fun r _ => (cellNormSq_sum (restrictFoldedCell hN r u)).tsum_eq

/-- Subcell momentum in the coordinates obtained by dilating space by N. -/
def foldedMomentum (N : ℕ) (a : ℝ) (k : Wave) (r : CellResidue N) : Wave :=
  fun i => (k i + a * (r i : ℕ)) / (N : ℝ)

theorem wave_foldedIndex {N : ℕ} (hN : 0 < N) (a : ℝ) (k : Wave)
    (r : CellResidue N) (n : Lattice) :
    wave a k (foldedIndex N r n) = (N : ℝ) • wave a (foldedMomentum N a k r) n := by
  have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  funext i
  simp only [wave, foldedIndex, foldedMomentum, Pi.smul_apply, smul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

theorem foldedMomentum_mem_momentumBox {N : ℕ} (hN : 0 < N) {k : Wave}
    (hk : k ∈ Bloch.momentumBox 1) (r : CellResidue N) :
    foldedMomentum N (2 * Real.pi) k r ∈ Bloch.momentumBox 1 := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : 0 < 2 * Real.pi := by positivity
  refine ⟨fun i => div_nonneg (add_nonneg (hk.1 i) (by positivity)) hN'.le, fun i => ?_⟩
  simp only [foldedMomentum, div_one]
  apply (div_le_iff₀ hN').mpr
  have hr : (r i : ℕ) + 1 ≤ N := (r i).isLt
  have hr' : ((r i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hr
  have hki : k i ≤ 2 * Real.pi := by simpa using hk.2 i
  nlinarith [mul_le_mul_of_nonneg_left hr' ha.le]

private theorem curl_real_scale (t : ℝ) (q : Wave) (u : Polarization) :
    curl (t • q) u = (t : ℂ) • curl q u := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [curl, PiLp.smul_apply] <;> ring

/-- On each residue class the parent curl is N times the subcell curl. -/
theorem CellCurl.restrictFoldedCell {N : ℕ} (hN : 0 < N) (r : CellResidue N)
    {a : ℝ} {k : Wave} {u c : CellL2} (h : CellCurl a k u c) :
    CellCurl a (foldedMomentum N a k r) (restrictFoldedCell hN r u)
      ((N : ℂ)⁻¹ • restrictFoldedCell hN r c) := by
  intro n
  have hn := h (foldedIndex N r n)
  rw [wave_foldedIndex hN, curl_real_scale] at hn
  have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Complex.ofReal_natCast] at hn
  change curl _ (u (foldedIndex N r n)) = (N : ℂ)⁻¹ • c (foldedIndex N r n)
  rw [← hn, smul_smul, inv_mul_cancel₀ hNz, one_smul]

private def multiplyTorus (N : ℕ) : Bloch.BrillouinTorus →+ Bloch.BrillouinTorus where
  toFun q := N • q
  map_zero' := nsmul_zero _
  map_add' x y := nsmul_add x y N

private theorem multiplyTorus_projection (N : ℕ) (x : Bloch.Space) :
    multiplyTorus N (cellProjection 1 x) = cellProjection 1 ((N : ℝ) • x) := by
  funext i
  change N • ((x i / 1 : ℝ) : UnitAddCircle) = ((N * x i / 1 : ℝ) : UnitAddCircle)
  simp only [div_one, ← AddCircle.coe_nsmul, nsmul_eq_mul]

private theorem multiplyTorus_preserving {N : ℕ} (hN : 0 < N) :
    MeasurePreserving (multiplyTorus N) (volume : Measure Bloch.BrillouinTorus) volume := by
  let f := multiplyTorus N
  have hf : Continuous f := continuous_id.nsmul N
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := cellProjection_surjective (T := 1) one_ne_zero q
    refine ⟨cellProjection 1 ((N : ℝ)⁻¹ • x), ?_⟩
    have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [show f = multiplyTorus N from rfl, multiplyTorus_projection, smul_smul,
      mul_inv_cancel₀ hNz, one_smul]
  letI := Measure.isAddHaarMeasure_map_of_isFiniteMeasure
    (volume : Measure Bloch.BrillouinTorus) f hf hsurj
  letI := Measure.isProbabilityMeasure_map hf.measurable.aemeasurable (μ := (volume : Measure Bloch.BrillouinTorus))
  exact ⟨hf.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

private def residueIndex {N : ℕ} (r : CellResidue N) : Lattice :=
  fun i => (r i : ℕ)

private def residueCharacter {N : ℕ} (r : CellResidue N) : C(Bloch.BrillouinTorus, ℂ) :=
  UnitAddTorus.mFourier (residueIndex r)

private theorem norm_residueCharacter {N : ℕ} (r : CellResidue N) (q : Bloch.BrillouinTorus) :
    ‖residueCharacter r q‖ = 1 := by
  simp [residueCharacter, UnitAddTorus.mFourier, fourier_apply, norm_prod]

private def foldTorusMemLp {N : ℕ} (hN : 0 < N) (r : CellResidue N) (u : CellTorusL2) :
    MemLp (fun q => residueCharacter r q • u (multiplyTorus N q)) 2 volume :=
  ((Lp.memLp u).comp_measurePreserving (multiplyTorus_preserving hN)).of_le_mul
    ((residueCharacter r).continuous.aestronglyMeasurable.smul
      ((Lp.memLp u).comp_measurePreserving (multiplyTorus_preserving hN)).1)
    (c := 1) (.of_forall fun q => by simp only [norm_smul, norm_residueCharacter, one_mul,
      Function.comp_apply, le_refl])

private def foldTorus {N : ℕ} (hN : 0 < N) (r : CellResidue N) :
    CellTorusL2 →ₗᵢ[ℂ] CellTorusL2 where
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

private theorem foldTorus_ae {N : ℕ} (hN : 0 < N) (r : CellResidue N) (u : CellTorusL2) :
    ∀ᵐ q ∂volume, foldTorus hN r u q = residueCharacter r q • u (multiplyTorus N q) :=
  (foldTorusMemLp hN r u).coeFn_toLp

private def embedFoldedCell {N : ℕ} (hN : 0 < N) (r : CellResidue N) :
    CellL2 →ₗᵢ[ℂ] CellL2 :=
  cellFourier.symm.toLinearIsometry.comp ((foldTorus hN r).comp cellFourier.toLinearIsometry)

private theorem mFourier_multiplyTorus {N : ℕ} (r : CellResidue N) (n : Lattice)
    (q : Bloch.BrillouinTorus) :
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

private theorem cellFourier_single_ae (n : Lattice) (v : Polarization) :
    ∀ᵐ q ∂volume, cellFourier (lp.single 2 n v) q =
      UnitAddTorus.mFourier n q • v := by
  have he := cellCoefficients_planeVector (T := 1) one_ne_zero n v
  let hp := planeVector_periodic (T := 1) one_ne_zero n v
  let hc := fun i => (planeVector_contDiff 1 n v i (r := 0)).continuous
  have hF : cellFourier (lp.single 2 n v) = cellVector one_ne_zero hp hc := by
    rw [← he]
    exact cellFourier.apply_symm_apply _
  rw [hF]
  filter_upwards [cellVector_ae one_ne_zero hp hc] with q hq
  obtain ⟨x, rfl⟩ := cellProjection_surjective (T := 1) one_ne_zero q
  rw [hq]
  apply PiLp.ext
  intro i
  rw [PiLp.smul_apply]
  change descendCell one_ne_zero (hp i) (hc i) (cellProjection 1 x) =
    UnitAddTorus.mFourier n (cellProjection 1 x) * v i
  exact descendCell_projection _ _ _ _

private theorem embedFoldedCell_single {N : ℕ} (hN : 0 < N) (r : CellResidue N)
    (n : Lattice) (v : Polarization) :
    embedFoldedCell hN r (lp.single 2 n v) = lp.single 2 (foldedIndex N r n) v := by
  apply cellFourier.injective
  change cellFourier (cellFourier.symm (foldTorus hN r (cellFourier (lp.single 2 n v)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [foldTorus_ae hN r (cellFourier (lp.single 2 n v)),
    (multiplyTorus_preserving hN).quasiMeasurePreserving.ae (cellFourier_single_ae n v),
    cellFourier_single_ae (foldedIndex N r n) v] with q hq hn hm
  rw [hq, hn, hm, smul_smul, mFourier_multiplyTorus]

private theorem inner_embedFoldedCell {N : ℕ} (hN : 0 < N) (r : CellResidue N)
    (u v : CellL2) : inner ℂ u (embedFoldedCell hN r v) = inner ℂ (restrictFoldedCell hN r u) v := by
  classical
  have hs := lp.hasSum_single (p := 2) (by norm_num) v
  let f := (innerSL ℂ u).comp (embedFoldedCell hN r).toContinuousLinearMap
  let g := innerSL ℂ (restrictFoldedCell hN r u)
  have hF := f.hasSum hs
  have hG := g.hasSum hs
  have h (n : Lattice) : f (lp.single 2 n (v n)) = g (lp.single 2 n (v n)) := by
    change inner ℂ u (embedFoldedCell hN r (lp.single 2 n (v n))) =
      inner ℂ (restrictFoldedCell hN r u) (lp.single 2 n (v n))
    rw [embedFoldedCell_single, lp.inner_single_right, lp.inner_single_right, restrictFoldedCell_apply]
  simp_rw [h] at hF
  exact hF.unique hG

private theorem inner_cellMaterial_swap (s : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic 1 (fun x => (s x : ℂ))) (u v : CellL2) :
    inner ℂ (cellMaterial one_ne_zero s hp u) v = inner ℂ u (cellMaterial one_ne_zero s hp v) := by
  rw [← cellFourier.inner_map_map, ← cellFourier.inner_map_map u, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cellMaterial_ae one_ne_zero s hp u, cellMaterial_ae one_ne_zero s hp v]
    with q hu hv
  rw [hu, hv, inner_smul_left, inner_smul_right]
  obtain ⟨x, rfl⟩ := cellProjection_surjective (T := 1) one_ne_zero q
  rw [materialOnTorus_projection, Complex.conj_ofReal]

private theorem materialOnTorus_integerRescale (N : ℕ) (s : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic 1 (fun x => (s x : ℂ)))
    (hpN : Bloch.Periodic 1 (fun x => (integerRescale N s x : ℂ))) (q : Bloch.BrillouinTorus) :
    materialOnTorus one_ne_zero (integerRescale N s) hpN q =
      materialOnTorus one_ne_zero s hp (multiplyTorus N q) := by
  obtain ⟨x, rfl⟩ := cellProjection_surjective (T := 1) one_ne_zero q
  rw [multiplyTorus_projection, materialOnTorus_projection, materialOnTorus_projection]
  rfl

private theorem embedFoldedCell_cellMaterial {N : ℕ} (hN : 0 < N) (r : CellResidue N)
    (s : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic 1 (fun x => (s x : ℂ)))
    (hpN : Bloch.Periodic 1 (fun x => (integerRescale N s x : ℂ))) (v : CellL2) :
    embedFoldedCell hN r (cellMaterial one_ne_zero s hp v) =
      cellMaterial one_ne_zero (integerRescale N s) hpN (embedFoldedCell hN r v) := by
  apply cellFourier.injective
  have hfold (u : CellL2) : cellFourier (embedFoldedCell hN r u) =
      foldTorus hN r (cellFourier u) := cellFourier.apply_symm_apply _
  apply Lp.ext
  filter_upwards [foldTorus_ae hN r (cellFourier (cellMaterial one_ne_zero s hp v)),
    (multiplyTorus_preserving hN).quasiMeasurePreserving.ae (cellMaterial_ae one_ne_zero s hp v),
    foldTorus_ae hN r (cellFourier v),
    cellMaterial_ae one_ne_zero (integerRescale N s) hpN (embedFoldedCell hN r v)]
    with q hleft hsub hbase hright
  rw [hfold, hleft, hsub, hright, hfold, hbase, materialOnTorus_integerRescale N s hp hpN]
  exact smul_comm _ _ _

/-- Integer compression acts diagonally in the residue splitting. On each block,
the material multiplier is the same unit-cell multiplier of the unscaled seed. -/
theorem restrictFoldedCell_cellMaterial {N : ℕ} (hN : 0 < N) (r : CellResidue N)
    (s : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic 1 (fun x => (s x : ℂ)))
    (hpN : Bloch.Periodic 1 (fun x => (integerRescale N s x : ℂ))) (u : CellL2) :
    restrictFoldedCell hN r (cellMaterial one_ne_zero (integerRescale N s) hpN u) =
      cellMaterial one_ne_zero s hp (restrictFoldedCell hN r u) := by
  apply ext_inner_right ℂ
  intro v
  rw [← inner_embedFoldedCell, inner_cellMaterial_swap, ← embedFoldedCell_cellMaterial hN r s hp hpN,
    inner_embedFoldedCell, inner_cellMaterial_swap]

private theorem pair_square_le {C a b x y : ℝ} (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : a + b ≤ C * (x + y)) : a ^ 2 + b ^ 2 ≤ 2 * C ^ 2 * (x ^ 2 + y ^ 2) := by
  have hs := (sq_le_sq₀ (add_nonneg ha hb) (mul_nonneg hC (add_nonneg hx hy))).2 h
  have hxy : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  nlinarith only [hs, mul_nonneg ha hb, mul_le_mul_of_nonneg_left hxy (sq_nonneg C)]

/-- The normalized first-order pair estimate after integer compression. The
electric variable is in the seed normalization, so each parent residual has
one factor N multiplying its material or energy term. The bound is uniform in
the same reciprocal box and decays as 1/N. -/
theorem cellPairBound_integerRescale {N : ℕ} (hN : 0 < N)
    (s : Bloch.Space →ᵇ ℝ) (hp : Bloch.Periodic 1 (fun x => (s x : ℂ)))
    (hpN : Bloch.Periodic 1 (fun x => (integerRescale N s x : ℂ)))
    {z : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k ∈ Bloch.momentumBox 1,
      CellPairBound (2 * Real.pi) k (cellMaterial one_ne_zero s hp) z C)
    {k : Wave} (hk : k ∈ Bloch.momentumBox 1) {H E c d : CellL2}
    (hH : CellCurl (2 * Real.pi) k H c) (hE : CellCurl (2 * Real.pi) k E d) :
    ‖H‖ + ‖E‖ ≤ (2 * C / (N : ℝ)) *
      (‖c - (N : ℂ) • cellMaterial one_ne_zero (integerRescale N s) hpN E‖ +
        ‖d - ((N : ℂ) * z) • H‖) := by
  classical
  have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let A := cellMaterial one_ne_zero s hp
  let AN := cellMaterial one_ne_zero (integerRescale N s) hpN
  let X := (N : ℂ)⁻¹ • (c - (N : ℂ) • AN E)
  let Y := (N : ℂ)⁻¹ • (d - ((N : ℂ) * z) • H)
  have hm (r : CellResidue N) :
      ‖restrictFoldedCell hN r H‖ + ‖restrictFoldedCell hN r E‖ ≤
        C * (‖restrictFoldedCell hN r X‖ + ‖restrictFoldedCell hN r Y‖) := by
    let R := restrictFoldedCell hN r
    have hX : R X = (N : ℂ)⁻¹ • R c - A (R E) := by
      dsimp only [X]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hNz, one_smul, map_sub, map_smul]
      congr 1
      exact restrictFoldedCell_cellMaterial hN r s hp hpN E
    have hY : R Y = (N : ℂ)⁻¹ • R d - z • R H := by
      dsimp only [Y]
      rw [smul_sub, smul_smul, ← mul_assoc, inv_mul_cancel₀ hNz, one_mul, map_sub,
        map_smul, map_smul]
    change ‖R H‖ + ‖R E‖ ≤ C * (‖R X‖ + ‖R Y‖)
    rw [hX, hY]
    exact h _ (foldedMomentum_mem_momentumBox hN hk r) _ _ _ _
      (hH.restrictFoldedCell hN r) (hE.restrictFoldedCell hN r)
  have hs : ‖H‖ ^ 2 + ‖E‖ ^ 2 ≤ 2 * C ^ 2 * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
    rw [norm_sq_eq_sum_restrictFoldedCell hN H, norm_sq_eq_sum_restrictFoldedCell hN E,
      norm_sq_eq_sum_restrictFoldedCell hN X, norm_sq_eq_sum_restrictFoldedCell hN Y,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ =>
      pair_square_le hC (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hm r)
  have hwhole : ‖H‖ + ‖E‖ ≤ (2 * C) * (‖X‖ + ‖Y‖) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hh : (‖H‖ + ‖E‖) ^ 2 ≤ 2 * (‖H‖ ^ 2 + ‖E‖ ^ 2) := by
      nlinarith [sq_nonneg (‖H‖ - ‖E‖)]
    have hx : ‖X‖ ^ 2 + ‖Y‖ ^ 2 ≤ (‖X‖ + ‖Y‖) ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg X) (norm_nonneg Y)]
    nlinarith only [hh, hs, mul_le_mul_of_nonneg_left hx (sq_nonneg C)]
  have hNreal : ‖(N : ℂ)‖ = (N : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_natCast]
  dsimp only [X, Y] at hwhole
  simpa only [norm_smul, norm_inv, hNreal, ← mul_add, ← mul_assoc, ← div_eq_mul_inv]
    using hwhole

/-- A compact interval of positive excluded unit-cell energies has a single
normalized first-order constant, usable at every positive integer scale. -/
theorem uniform_cellPairBound_integerRescale (s : Bloch.Space →ᵇ ℝ)
    (hp : Bloch.Periodic 1 (fun x => (s x : ℂ))) {m : ℝ} (hm : 0 < m)
    (hmat : ∀ x, m ≤ s x) {Z : Set ℝ} (hZ : IsCompact Z) (hz : ∀ z ∈ Z, 0 < z)
    (hn : ∀ k ∈ Bloch.momentumBox 1, ∀ z ∈ Z,
      NoCellMode (2 * Real.pi) k (cellMaterial one_ne_zero s hp) (z : ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N →
      ∀ (hpN : Bloch.Periodic 1 (fun x => (integerRescale N s x : ℂ))),
      ∀ k ∈ Bloch.momentumBox 1, ∀ z ∈ Z, ∀ H E c d : CellL2,
      CellCurl (2 * Real.pi) k H c → CellCurl (2 * Real.pi) k E d →
      ‖H‖ + ‖E‖ ≤ (C / (N : ℝ)) *
        (‖c - (N : ℂ) • cellMaterial one_ne_zero (integerRescale N s) hpN E‖ +
          ‖d - ((N : ℂ) * (z : ℂ)) • H‖) := by
  obtain ⟨C, hC, hpair⟩ := uniform_pairBound_on_gap (by positivity : 0 < 2 * Real.pi)
    (cellMaterial one_ne_zero s hp) hm (cellMaterial_coercive one_ne_zero s hp hmat)
    (Bloch.isCompact_momentumBox 1) hZ hz hn
  exact ⟨2 * C, by positivity, fun N hN hpN k hk z hz H E c d hH hE =>
    cellPairBound_integerRescale hN s hp hpN hC.le (fun q hq => hpair q hq z hz) hk hH hE⟩

end Maxwell.Fiber
