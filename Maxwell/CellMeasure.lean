import Maxwell.CellExclusion
import Maxwell.CellFourier

/-! # Lebesgue measure on the physical cell and Haar measure on the torus -/

noncomputable section
namespace Maxwell.Fiber

open MeasureTheory Set
open scoped ENNReal

local instance physicalCellMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance physicalCellProbabilityMeasure : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem measurable_cellProjection (T : ℝ) : Measurable (cellProjection T) :=
  (continuous_pi fun i => QuotientAddGroup.continuous_mk.comp
    ((continuous_apply i : Continuous fun x : Bloch.Space => x i).div_const T)).measurable

private def unitProjection (x : Bloch.Space) : Bloch.BrillouinTorus :=
  fun i => (x i : UnitAddCircle)

private theorem cell_zero_eq_box {T : ℝ} (hT : 0 < T) :
    Bloch.cellAt T 0 = Set.univ.pi (fun _ : Bloch.Axis => Set.Ico 0 T) := by
  ext x
  simpa only [Set.mem_univ_pi, Set.mem_Ico] using Bloch.mem_cell_zero_iff hT x

private theorem unitProjection_preserving :
    MeasurePreserving unitProjection
      ((volume : Measure Bloch.Space).restrict (Bloch.cellAt 1 0)) volume := by
  have hc : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      ((volume : Measure ℝ).restrict (Set.Ico 0 1)) volume := by
    have h := @AddCircle.measurePreserving_mk 1 (by infer_instance) 0
    simpa only [zero_add, restrict_Ico_eq_restrict_Ioc, AddCircle.volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one, one_smul] using h
  rw [cell_zero_eq_box (by norm_num : (0 : ℝ) < 1)]
  change MeasurePreserving unitProjection
    ((Measure.pi fun _ : Bloch.Axis => (volume : Measure ℝ)).restrict _) _
  rw [Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun _ : Bloch.Axis => hc)

/-- Reduction modulo the cell lattice sends physical Lebesgue measure to normalized Haar
with total mass equal to the volume of the physical cell. -/
theorem map_cellProjection {T : ℝ} (hT : 0 < T) :
    Measure.map (cellProjection T) ((volume : Measure Bloch.Space).restrict (Bloch.cellAt T 0)) =
      ENNReal.ofReal (T ^ 3) • (volume : Measure Bloch.BrillouinTorus) := by
  let scale : Bloch.Space → Bloch.Space := fun x => T⁻¹ • x
  have hs : Measurable scale := measurable_const_smul _
  have hpre : scale ⁻¹' Bloch.cellAt 1 0 = Bloch.cellAt T 0 := by
    ext x
    change scale x ∈ Bloch.cellAt 1 0 ↔ x ∈ Bloch.cellAt T 0
    rw [Bloch.mem_cell_zero_iff (by norm_num : (0 : ℝ) < 1), Bloch.mem_cell_zero_iff hT]
    simp only [scale, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hT,
      div_lt_iff₀ hT, zero_mul, one_mul]
  have hscale :
      Measure.map scale ((volume : Measure Bloch.Space).restrict (Bloch.cellAt T 0)) =
        ENNReal.ofReal (T ^ 3) • (volume : Measure Bloch.Space).restrict (Bloch.cellAt 1 0) := by
    rw [← hpre, ← Measure.restrict_map hs (Bloch.measurableSet_cellAt 1 0)]
    change (Measure.map (T⁻¹ • ·) (volume : Measure Bloch.Space)).restrict _ = _
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hT.ne'), Measure.restrict_smul]
    simp [Bloch.Space, Bloch.Axis, Module.finrank_fintype_fun_eq_card, inv_pow,
      abs_of_pos (pow_pos hT 3)]
  have hcomp : cellProjection T = unitProjection ∘ scale := by
    funext x i
    simp [cellProjection, unitProjection, scale, div_eq_inv_mul]
  rw [hcomp, ← Measure.map_map unitProjection_preserving.measurable hs, hscale,
    Measure.map_smul, unitProjection_preserving.map_eq]

private theorem ofReal_cellTorus_norm_sq (u : CellTorusL2) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ q, ENNReal.ofReal (‖u q‖ ^ 2) := by
  rw [cellTorus_norm_sq u]
  exact ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u))
    (.of_forall fun _ => sq_nonneg _)

/-- The physical squared cell norm is the Haar squared norm times the physical cell volume. -/
theorem cellMass_cellVector {T : ℝ} (hT : 0 < T) {F : Bloch.VectorField}
    (hp : ∀ i, Bloch.Periodic T (F i)) (hc : ∀ i, Continuous (F i)) :
    Bloch.cellMass T F = ENNReal.ofReal (T ^ 3) * ENNReal.ofReal (‖cellVector hT.ne' hp hc‖ ^ 2) := by
  let g (i : Bloch.Axis) (q : Bloch.BrillouinTorus) :=
    ENNReal.ofReal (‖descendCell hT.ne' (hp i) (hc i) q‖ ^ 2)
  have hg (i : Bloch.Axis) : Measurable (g i) :=
    ((descendCell hT.ne' (hp i) (hc i)).continuous.norm.pow 2).measurable.ennreal_ofReal
  have hpush (i : Bloch.Axis) : (∫⁻ x in Bloch.cellAt T 0, ENNReal.ofReal (‖F i x‖ ^ 2)) =
      ENNReal.ofReal (T ^ 3) * ∫⁻ q, g i q := by
    calc
      _ = ∫⁻ x in Bloch.cellAt T 0, g i (cellProjection T x) := by
        simp only [g, descendCell_projection]
      _ = ∫⁻ q, g i q ∂Measure.map (cellProjection T) (volume.restrict (Bloch.cellAt T 0)) :=
        (lintegral_map (hg i) (measurable_cellProjection T)).symm
      _ = _ := by rw [map_cellProjection hT, lintegral_smul_measure, smul_eq_mul]
  have hvalue : ENNReal.ofReal (‖cellVector hT.ne' hp hc‖ ^ 2) =
      ∑ i, ∫⁻ q, g i q := by
    rw [ofReal_cellTorus_norm_sq, ← lintegral_finset_sum _ (fun i _ => hg i)]
    apply lintegral_congr_ae
    filter_upwards [cellVector_ae hT.ne' hp hc] with q hq
    rw [hq, PiLp.norm_sq_eq_of_L2]
    exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)
  simp only [Bloch.cellMass, hpush, hvalue, Finset.mul_sum]

/-- Multiplication by the Bloch phase preserves the physical squared cell norm. -/
@[simp] theorem cellMass_vectorGauge (T : ℝ) (k : Bloch.Space) (F : Bloch.VectorField) :
    Bloch.cellMass T (Bloch.vectorGauge k F) = Bloch.cellMass T F := by
  simp [Bloch.cellMass, Bloch.vectorGauge, Bloch.gauge]

/-- Dividing by the Bloch phase preserves the physical squared cell norm. -/
@[simp] theorem cellMass_ungauge (T : ℝ) (k : Bloch.Space) (F : Bloch.VectorField) :
    Bloch.cellMass T (fun i => Bloch.ungauge k (F i)) = Bloch.cellMass T F := by
  simp [Bloch.cellMass, Bloch.ungauge]

end Maxwell.Fiber
