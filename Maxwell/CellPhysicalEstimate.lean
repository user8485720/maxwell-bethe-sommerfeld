import Maxwell.BrillouinBox
import Maxwell.CellMaterial
import Maxwell.CellMeasure
import Maxwell.WaveShift

/-! # Transfer of cell Fourier estimates to physical Bloch pairs -/

noncomputable section
namespace Maxwell.Fiber

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal ContDiff

local instance physicalEstimateMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance physicalEstimateProbabilityMeasureUnitAddCircle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem periodic_mul {T : ℝ} {f g : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (hg : Bloch.Periodic T g) : Bloch.Periodic T (f * g) :=
  fun n x => by simp only [Pi.mul_apply, hf n x, hg n x]

private theorem periodic_material_sub {T : ℝ} {f a g : Bloch.ScalarField}
    (hf : Bloch.Periodic T f) (ha : Bloch.Periodic T a) (hg : Bloch.Periodic T g) :
    Bloch.Periodic T (f - a * g) :=
  fun n x => by simp only [Pi.sub_apply, Pi.mul_apply, hf n x, ha n x, hg n x]

private theorem cellVector_sub {T : ℝ} (hT : T ≠ 0) {F G : Bloch.VectorField}
    (hFp : ∀ i, Bloch.Periodic T (F i)) (hFc : ∀ i, Continuous (F i))
    (hGp : ∀ i, Bloch.Periodic T (G i)) (hGc : ∀ i, Continuous (G i)) :
    cellVector (F := fun i => F i - G i) hT
      (fun i n x => by simp only [Pi.sub_apply, hFp i n x, hGp i n x])
      (fun i => (hFc i).sub (hGc i)) = cellVector hT hFp hFc - cellVector hT hGp hGc := by
  apply Lp.ext
  filter_upwards [cellVector_ae hT (F := fun i => F i - G i)
      (fun i n x => by simp only [Pi.sub_apply, hFp i n x, hGp i n x])
      (fun i => (hFc i).sub (hGc i)),
    cellVector_ae hT hFp hFc, cellVector_ae hT hGp hGc,
    Lp.coeFn_sub (cellVector hT hFp hFc) (cellVector hT hGp hGc)] with q hsub hF hG h
  have hh := h
  change (cellVector hT hFp hFc - cellVector hT hGp hGc) q =
    cellVector hT hFp hFc q - cellVector hT hGp hGc q at hh
  rw [hsub, hh, hF, hG]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  apply PiLp.ext
  intro i
  simp only [PiLp.sub_apply, descendCell_projection, Pi.sub_apply]

private theorem cellVector_smul {T : ℝ} (hT : T ≠ 0) (a : ℂ) {F : Bloch.VectorField}
    (hFp : ∀ i, Bloch.Periodic T (F i)) (hFc : ∀ i, Continuous (F i)) :
    cellVector (F := fun i x => a * F i x) hT
      (fun i n x => congrArg (a * ·) (hFp i n x))
      (fun i => continuous_const.mul (hFc i)) = a • cellVector hT hFp hFc := by
  apply Lp.ext
  filter_upwards [cellVector_ae hT (F := fun i x => a * F i x)
      (fun i n x => congrArg (a * ·) (hFp i n x)) (fun i => continuous_const.mul (hFc i)),
    cellVector_ae hT hFp hFc, Lp.coeFn_smul a (cellVector hT hFp hFc)] with q hm hF h
  have hh := h
  change (a • cellVector hT hFp hFc) q = a • cellVector hT hFp hFc q at hh
  rw [hm, hh, hF]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  apply PiLp.ext
  intro i
  simp only [PiLp.smul_apply, descendCell_projection, smul_eq_mul]

private theorem periodicGauge_pairDefect {k : Wave} (a : Bloch.ScalarField)
    {U V : Bloch.VectorField} (hU : ∀ i, ContDiff ℝ 2 (U i)) :
    periodicGauge k (Bloch.pairDefect a U V) =
      fun i => Bloch.covCurl k (periodicGauge k U) i - a * periodicGauge k V i := by
  have hc := periodicGauge_curl (k := k) hU
  funext i x
  have h := congrFun (congrFun hc i) x
  change Bloch.curl U i x / Bloch.phase k x =
    Bloch.covCurl k (periodicGauge k U) i x at h
  change (Bloch.curl U i x - a x * V i x) / Bloch.phase k x =
    Bloch.covCurl k (periodicGauge k U) i x - a x * (V i x / Bloch.phase k x)
  rw [sub_div, mul_div_assoc, h]

private theorem cellMass_fourier_of_gauge {T : ℝ} (hT : 0 < T) {k : Wave}
    {U F : Bloch.VectorField} (hUF : periodicGauge k U = F)
    (hFp : ∀ i, Bloch.Periodic T (F i)) (hFc : ∀ i, Continuous (F i)) :
    Bloch.cellMass T U = ENNReal.ofReal (T ^ 3) *
      ENNReal.ofReal (‖cellFourier.symm (cellVector hT.ne' hFp hFc)‖ ^ 2) := by
  rw [← cellMass_ungauge T k U]
  change Bloch.cellMass T (periodicGauge k U) = _
  rw [hUF, cellMass_cellVector hT hFp hFc, cellFourier.symm.norm_map]

private theorem mass_pair_of_norm_pair (v : ℝ≥0∞) (C : ℝ≥0) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (h : a ≤ (C : ℝ) * (b + d)) :
    v * ENNReal.ofReal (a ^ 2) ≤ ((2 * C : ℝ≥0) : ℝ≥0∞) ^ 2 *
      (v * ENNReal.ofReal (b ^ 2) + v * ENNReal.ofReal (d ^ 2)) := by
  have hh : (b + d) ^ 2 ≤ 4 * (b ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (b - d), sq_nonneg b, sq_nonneg d]
  have hs : a ^ 2 ≤ ((2 : ℝ) * C) ^ 2 * (b ^ 2 + d ^ 2) := calc
    _ ≤ ((C : ℝ) * (b + d)) ^ 2 := (sq_le_sq₀ ha (mul_nonneg C.prop (add_nonneg hb hd))).mpr h
    _ = (C : ℝ) ^ 2 * (b + d) ^ 2 := mul_pow _ _ _
    _ ≤ (C : ℝ) ^ 2 * (4 * (b ^ 2 + d ^ 2)) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = ((2 : ℝ) * C) ^ 2 * (b ^ 2 + d ^ 2) := by ring
  rw [← mul_add, mul_left_comm]
  apply mul_le_mul_right
  have he := ENNReal.ofReal_le_ofReal hs
  rw [ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at he
  have hC : ((2 : ℝ) * C) ^ 2 = (((2 * C : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) := by norm_cast
  rwa [hC, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow] at he

/-- A uniform Fourier pair bound on the reciprocal box gives the physical
Bloch-cell estimate for every smooth quasiperiodic pair. -/
theorem uniformPairEstimate_of_cellPairBound {T : ℝ} (hT : 0 < T)
    (ε : Maxwell.Space →ᵇ ℝ) (hp : Bloch.Periodic T (fun x => (ε x : ℂ))) (z : ℝ) (C : ℝ≥0)
    (h : ∀ k ∈ Bloch.momentumBox T,
      CellPairBound (2 * Real.pi / T) k (cellMaterial hT.ne' ε hp) (z : ℂ) C) :
    Bloch.UniformPairEstimate T ε z (2 * C) := by
  apply Bloch.uniformPairEstimate_of_momentumBox hT ε z (2 * C)
  intro k hk U V hU₀ hV₀ hUp hVp
  have hU : ∀ i, ContDiff ℝ 2 (U i) := fun i => (hU₀ i).of_le (WithTop.coe_le_coe.mpr le_top)
  have hV : ∀ i, ContDiff ℝ 2 (V i) := fun i => (hV₀ i).of_le (WithTop.coe_le_coe.mpr le_top)
  let F := periodicGauge k U
  let G := periodicGauge k V
  let X := Bloch.covCurl k F
  let Y := Bloch.covCurl k G
  have hFp : ∀ i, Bloch.Periodic T (F i) := periodicGauge_periodic hUp
  have hGp : ∀ i, Bloch.Periodic T (G i) := periodicGauge_periodic hVp
  have hFc : ∀ i, ContDiff ℝ 2 (F i) := periodicGauge_contDiff hU
  have hGc : ∀ i, ContDiff ℝ 2 (G i) := periodicGauge_contDiff hV
  have hXp : ∀ i, Bloch.Periodic T (X i) := Bloch.periodic_covCurl hFp k
  have hYp : ∀ i, Bloch.Periodic T (Y i) := Bloch.periodic_covCurl hGp k
  have hXc : ∀ i, Continuous (X i) := fun i => (Bloch.contDiff_covCurl k hFc i).continuous
  have hYc : ∀ i, Continuous (Y i) := fun i => (Bloch.contDiff_covCurl k hGc i).continuous
  let f := cellFourier.symm (cellVector hT.ne' hFp (fun i => (hFc i).continuous))
  let g := cellFourier.symm (cellVector hT.ne' hGp (fun i => (hGc i).continuous))
  let c := cellFourier.symm (cellVector hT.ne' hXp hXc)
  let d := cellFourier.symm (cellVector hT.ne' hYp hYc)
  have hFcurl (n : Lattice) : curl (wave (2 * Real.pi / T) k n) (f n) = c n :=
    (cellFourier_covCurl hT.ne' hFp hFc k n).symm
  have hGcurl (n : Lattice) : curl (wave (2 * Real.pi / T) k n) (g n) = d n :=
    (cellFourier_covCurl hT.ne' hGp hGc k n).symm
  let a : Bloch.ScalarField := fun x => (ε x : ℂ)
  let t : Bloch.ScalarField := fun _ => (z : ℂ)
  let P : Bloch.VectorField := fun i => X i - a * G i
  let Q : Bloch.VectorField := fun i => Y i - t * F i
  have hPp : ∀ i, Bloch.Periodic T (P i) :=
    fun i => periodic_material_sub (hXp i) hp (hGp i)
  have hQp : ∀ i, Bloch.Periodic T (Q i) :=
    fun i => periodic_material_sub (hYp i) (fun _ _ => rfl) (hFp i)
  have hPc : ∀ i, Continuous (P i) := fun i =>
    (hXc i).sub ((Complex.continuous_ofReal.comp ε.continuous).mul (hGc i).continuous)
  have hQc : ∀ i, Continuous (Q i) :=
    fun i => (hYc i).sub (continuous_const.mul (hFc i).continuous)
  have hP : cellFourier.symm (cellVector hT.ne' hPp hPc) =
      c - cellMaterial hT.ne' ε hp g := by
    rw [cellMaterial_cellVector hT.ne' ε hp]
    have hv := cellVector_sub hT.ne' hXp hXc
      (fun i => periodic_mul hp (hGp i))
      (fun i => (Complex.continuous_ofReal.comp ε.continuous).mul (hGc i).continuous)
    change cellFourier.symm (cellVector hT.ne' hPp hPc) = _
    rw [hv, map_sub]
  have hQ : cellFourier.symm (cellVector hT.ne' hQp hQc) = d - (z : ℂ) • f := by
    have hv := cellVector_sub hT.ne' hYp hYc
      (fun i => periodic_mul (fun _ _ => rfl : Bloch.Periodic T t) (hFp i))
      (fun i => continuous_const.mul (hFc i).continuous)
    rw [hv, map_sub, cellVector_smul hT.ne' (z : ℂ), map_smul]
  rw [cellMass_fourier_of_gauge hT (rfl : periodicGauge k U = F)
      hFp (fun i => (hFc i).continuous),
    cellMass_fourier_of_gauge hT (periodicGauge_pairDefect a hU) hPp hPc,
    cellMass_fourier_of_gauge hT (periodicGauge_pairDefect t hV) hQp hQc, hP, hQ]
  apply mass_pair_of_norm_pair _ C (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  exact (le_add_of_nonneg_right (norm_nonneg g)).trans (h k hk f g c d hFcurl hGcurl)

end Maxwell.Fiber
