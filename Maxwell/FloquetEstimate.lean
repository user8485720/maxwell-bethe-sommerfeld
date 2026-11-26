import Maxwell.FloquetTests
import Maxwell.Operator

/-! # Integrating Bloch-fiber bounds on physical tests -/
noncomputable section
namespace Maxwell.Bloch
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem continuous_floquetAt {T : ℝ} (hT : 0 < T) {f : ScalarField}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (fun p : Space × BrillouinTorus => floquetAt T p.2 f p.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨S, hS⟩ := finite_nearby_cells hT p.1 hc
  let A (n : Lattice) (p : Space × BrillouinTorus) :=
    samples T f p.1 n * UnitAddTorus.mFourier n p.2
  have he : (fun p : Space × BrillouinTorus => floquetAt T p.2 f p.1) =ᶠ[𝓝 p]
      (fun p => ∑ n ∈ S, A n p) := by
    filter_upwards [(continuous_fst.tendsto p) (Metric.ball_mem_nhds p.1 (zero_lt_one : (0:ℝ)<1))]
      with y hy
    apply tsum_eq_sum
    intro n hn
    change f (y.1 - latticeVector T n) * _ = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => hn (hS y.1 hy n h)), zero_mul]
  apply ContinuousAt.congr_of_eventuallyEq _ he
  apply Continuous.continuousAt
  apply continuous_finset_sum
  intro n _
  exact (hf.comp (continuous_fst.sub continuous_const)).mul
    ((UnitAddTorus.mFourier n).continuous.comp continuous_snd)

/-- The cell energy of the physical test at one reciprocal-torus parameter. -/
def fiberEnergy (T : ℝ) (q : BrillouinTorus) (f : ScalarField) : ℝ≥0∞ :=
  ∫⁻ x in cellAt T 0, ENNReal.ofReal (‖floquetAt T q f x‖ ^ 2)

/-- Tonelli puts the Bloch parameter on the outside, so a uniform fiber
estimate can be integrated without selecting a wavevector. -/
theorem energy_eq_integral_fibers {T : ℝ} (hT : 0 < T) {f : ScalarField}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫⁻ x : Space, ENNReal.ofReal (‖f x‖ ^ 2)) = ∫⁻ q, fiberEnergy T q f := by
  rw [wholeSpace_parseval_tests hT hf hc]
  have hcont := continuous_floquetAt hT hf hc
  calc
    _ = ∫⁻ x in cellAt T 0, ∫⁻ q : BrillouinTorus, ENNReal.ofReal (‖floquetAt T q f x‖ ^ 2) := by
      apply lintegral_congr
      intro x
      have hq : Continuous (fun q : BrillouinTorus => floquetAt T q f x) :=
        hcont.comp ((continuous_const (y := x)).prodMk continuous_id)
      have hI : Integrable (fun q : BrillouinTorus => ‖floquetAt T q f x‖ ^ 2) :=
        (hq.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ => sq_nonneg _)
    _ = _ := lintegral_lintegral_swap ((hcont.norm.pow 2).measurable.ennreal_ofReal.aemeasurable)

/-- A common cell estimate implies the same whole-space squared-norm
estimate with precisely the same constant. -/
theorem integrated_fiber_bound {T : ℝ} (hT : 0 < T) {u r : ScalarField}
    (hu : Continuous u) (huc : HasCompactSupport u) (hr : Continuous r) (hrc : HasCompactSupport r)
    (C : ℝ≥0) (bound : ∀ᵐ q, fiberEnergy T q u ≤ (C : ℝ≥0∞) * fiberEnergy T q r) :
    (∫⁻ x : Space, ENNReal.ofReal (‖u x‖ ^ 2)) ≤
      (C : ℝ≥0∞) * ∫⁻ x : Space, ENNReal.ofReal (‖r x‖ ^ 2) := by
  rw [energy_eq_integral_fibers hT hu huc, energy_eq_integral_fibers hT hr hrc]
  calc
    _ ≤ ∫⁻ q, (C : ℝ≥0∞) * fiberEnergy T q r := lintegral_mono_ae bound
    _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top

end Maxwell.Bloch
