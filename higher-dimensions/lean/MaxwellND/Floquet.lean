import MaxwellND.Operator
import Mathlib

/-! Whole-space Floquet periodization and Parseval in finite dimension. -/
noncomputable section
namespace MaxwellND.Floquet
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff
abbrev ScalarField (dim : ℕ) := Space dim → ℂ
abbrev Lattice (dim : ℕ) := Fin dim → ℤ
abbrev BrillouinTorus (dim : ℕ) := UnitAddTorus (Fin dim)
abbrev LatticeL2 (dim : ℕ) := lp (fun _ : Lattice dim => ℂ) 2
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
abbrev BrillouinL2 (dim : ℕ) := Lp ℂ 2 (volume : Measure (BrillouinTorus dim))
variable {dim : ℕ}

def axisVector (j : (Fin dim)) : (Space dim) := Pi.single j 1

def waveVector (k : (Space dim)) : (Space dim) →L[ℝ] ℝ :=
  ∑ j, k j • ContinuousLinearMap.proj j

def exponent (k : (Space dim)) : (Space dim) →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp (waveVector k)

def phase (k x : (Space dim)) : ℂ := Complex.exp (exponent k x)

theorem waveVector_apply (k x : (Space dim)) :
    waveVector k x = ∑ j, k j * x j := by
  simp [waveVector, ContinuousLinearMap.sum_apply, smul_eq_mul]

theorem exponent_apply (k x : (Space dim)) :
    exponent k x = Complex.I * (∑ j, k j * x j : ℝ) := by
  simp [exponent, waveVector_apply]

theorem exponent_axisVector (k : (Space dim)) (j : (Fin dim)) :
    exponent k (axisVector j) = Complex.I * (k j : ℂ) := by
  rw [exponent_apply]
  congr 2
  rw [Finset.sum_eq_single j]
  · simp [axisVector]
  · intro i _ hij
    simp [axisVector, Pi.single_eq_of_ne hij]
  · simp

@[simp] theorem phase_ne_zero (k x : (Space dim)) : phase k x ≠ 0 :=
  Complex.exp_ne_zero _

@[simp] theorem norm_phase (k x : (Space dim)) : ‖phase k x‖ = 1 := by
  simp [phase, Complex.norm_exp, exponent_apply]

theorem phase_add (k x a : (Space dim)) : phase k (x + a) = phase k x * phase k a := by
  simp [phase, Complex.exp_add]

def latticeVector (T : ℝ) (n : (Fin dim) → ℤ) : (Space dim) := fun i => T * (n i : ℝ)

def Periodic (T : ℝ) (f : (ScalarField dim)) : Prop :=
  ∀ n x, f (x + latticeVector T n) = f x

def Quasiperiodic (T : ℝ) (k : (Space dim)) (f : (ScalarField dim)) : Prop :=
  ∀ n x, f (x + latticeVector T n) = phase k (latticeVector T n) * f x

def gauge (k : (Space dim)) (f : (ScalarField dim)) : (ScalarField dim) := fun x => phase k x * f x

def ungauge (k : (Space dim)) (f : (ScalarField dim)) : (ScalarField dim) := fun x => f x / phase k x

@[simp] theorem gauge_ungauge (k : (Space dim)) (f : (ScalarField dim)) : gauge k (ungauge k f) = f := by
  funext x
  simp [gauge, ungauge, mul_div_cancel₀, phase_ne_zero]

@[simp] theorem ungauge_gauge (k : (Space dim)) (f : (ScalarField dim)) : ungauge k (gauge k f) = f := by
  funext x
  simp [gauge, ungauge, phase_ne_zero]

theorem quasiperiodic_gauge_iff (T : ℝ) (k : (Space dim)) (f : (ScalarField dim)) :
    Quasiperiodic T k (gauge k f) ↔ Periodic T f := by
  constructor
  · intro h n x
    have hx := h n x
    simp only [gauge, phase_add] at hx
    rw [← mul_assoc, mul_comm (phase k (latticeVector T n)) (phase k x)] at hx
    exact mul_left_cancel₀ (mul_ne_zero (phase_ne_zero _ _) (phase_ne_zero _ _)) hx
  · intro h n x
    simp only [gauge, phase_add, h n x]
    ring

/-- Multiplication by the Bloch exponential identifies the two boundary conditions. -/
def gaugeEquiv (T : ℝ) (k : (Space dim)) :
    {f : (ScalarField dim) // Periodic T f} ≃ {f : (ScalarField dim) // Quasiperiodic T k f} where
  toFun f := ⟨gauge k f.1, (quasiperiodic_gauge_iff T k f.1).2 f.2⟩
  invFun f := ⟨ungauge k f.1, (quasiperiodic_gauge_iff T k _).1 (by simpa using f.2)⟩
  left_inv f := Subtype.ext (ungauge_gauge k f.1)
  right_inv f := Subtype.ext (gauge_ungauge k f.1)

def partialD (j : (Fin dim)) (f : (ScalarField dim)) : (ScalarField dim) :=
  fun x => fderiv ℝ f x (axisVector j)

/-- The constant-coefficient derivative in periodic gauge. -/
def covD (k : (Space dim)) (j : (Fin dim)) (f : (ScalarField dim)) : (ScalarField dim) :=
  fun x => partialD j f x + (Complex.I * (k j : ℂ)) * f x

theorem hasFDerivAt_phase (k x : (Space dim)) :
    HasFDerivAt (phase k) (phase k x • exponent k) x :=
  (exponent k).hasFDerivAt.cexp

theorem partialD_gauge (k : (Space dim)) (j : (Fin dim)) {f : (ScalarField dim)}
    (hf : Differentiable ℝ f) : partialD j (gauge k f) = gauge k (covD k j f) := by
  funext x
  have h := (hasFDerivAt_phase k x).mul (hf x).hasFDerivAt
  change (fderiv ℝ (phase k * f) x) (axisVector j) = _
  rw [h.fderiv]
  simp only [partialD, gauge, covD, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, exponent_axisVector]
  ring

open MeasureTheory
open scoped ENNReal









/-- The Fourier synthesis map in the lattice index, with positive exponential convention. -/
def latticeFourier : (LatticeL2 dim) ≃ₗᵢ[ℂ] (BrillouinL2 dim) :=
  (UnitAddTorus.mFourierBasis (d := (Fin dim))).repr.symm

theorem latticeFourier_coeff (c : (LatticeL2 dim)) (n : (Lattice dim)) :
    UnitAddTorus.mFourierCoeff (latticeFourier c) n = c n := by
  rw [← UnitAddTorus.mFourierBasis_repr]
  change ((UnitAddTorus.mFourierBasis (d := (Fin dim))).repr
    ((UnitAddTorus.mFourierBasis (d := (Fin dim))).repr.symm c)) n = _
  simp

/-- Plancherel in the lattice directions with normalized Haar measure. -/
theorem latticeFourier_parseval (c : (LatticeL2 dim)) :
    HasSum (fun n => ‖c n‖ ^ 2) (∫ q : (BrillouinTorus dim), ‖latticeFourier c q‖ ^ 2) := by
  simpa only [latticeFourier_coeff] using UnitAddTorus.hasSum_sq_mFourierCoeff (latticeFourier c)

theorem latticeFourier_series (c : (LatticeL2 dim)) :
    HasSum (fun n => c n • UnitAddTorus.mFourierLp 2 n) (latticeFourier c) := by
  simpa only [latticeFourier_coeff] using UnitAddTorus.hasSum_mFourier_series_L2 (latticeFourier c)

/-- Fractional reciprocal-lattice coordinates of a physical quasimomentum. -/
def reducedMomentum (T : ℝ) (k : (Space dim)) : (BrillouinTorus dim) :=
  fun j => ((T * k j / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem lattice_character (T : ℝ) (k : (Space dim)) (n : (Lattice dim)) :
    UnitAddTorus.mFourier n (reducedMomentum T k) = phase k (latticeVector T n) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, reducedMomentum, fourier_coe_apply,
    phase, exponent_apply, latticeVector, ← Complex.exp_sum, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  field_simp [Real.pi_ne_zero]

theorem latticeVector_add (T : ℝ) (n m : (Lattice dim)) :
    latticeVector T (n + m) = latticeVector T n + latticeVector T m := by
  funext i
  simp [latticeVector, mul_add]

/-- The pointwise Floquet series for translated field values.
For absolutely summable samples this is the ordinary convergent series. -/
def floquetSeries (T : ℝ) (k : (Space dim)) (f : (ScalarField dim)) : (ScalarField dim) :=
  fun x => ∑' n : (Lattice dim), phase k (latticeVector T n) * f (x - latticeVector T n)

theorem quasiperiodic_floquetSeries (T : ℝ) (k : (Space dim)) (f : (ScalarField dim)) :
    Quasiperiodic T k (floquetSeries T k f) := by
  intro m x
  unfold floquetSeries
  rw [← (Equiv.addRight m).tsum_eq (f := fun n =>
    phase k (latticeVector T n) * f (x + latticeVector T m - latticeVector T n)), ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [Equiv.coe_addRight, latticeVector_add, phase_add]
  rw [show x + latticeVector T m - (latticeVector T n + latticeVector T m) =
    x - latticeVector T n by abel]
  ring

/-- Translating a physical scalar field across cells gives the lattice coefficients at `x`. -/
def samples (T : ℝ) (f : (ScalarField dim)) (x : (Space dim)) (n : (Lattice dim)) : ℂ :=
  f (x - latticeVector T n)

def sampleTransform (T : ℝ) (f : (ScalarField dim)) (x : (Space dim)) (hx : Memℓp (samples T f x) 2) :
    (BrillouinL2 dim) := latticeFourier ⟨samples T f x, hx⟩

theorem sampleTransform_parseval (T : ℝ) (f : (ScalarField dim)) (x : (Space dim))
    (hx : Memℓp (samples T f x) 2) :
    HasSum (fun n : (Lattice dim) => ‖f (x - latticeVector T n)‖ ^ 2)
      (∫ q : (BrillouinTorus dim), ‖sampleTransform T f x hx q‖ ^ 2) :=
  latticeFourier_parseval ⟨samples T f x, hx⟩

/-- Inverting the transform at lattice index zero recovers the original field value. -/
theorem sampleTransform_recovers (T : ℝ) (f : (ScalarField dim)) (x : (Space dim))
    (hx : Memℓp (samples T f x) 2) :
    UnitAddTorus.mFourierCoeff (sampleTransform T f x hx) 0 = f x := by
  change UnitAddTorus.mFourierCoeff (latticeFourier (⟨samples T f x, hx⟩ : (LatticeL2 dim))) 0 = _
  rw [latticeFourier_coeff]
  change f (x - latticeVector T 0) = f x
  have hz : latticeVector T (0 : Lattice dim) = 0 := by funext i; simp [latticeVector]
  rw [hz, sub_zero]


/-- Integer coordinates of the half-open cubic cell containing a point. -/
def cellIndex (T : ℝ) (x : (Space dim)) : (Lattice dim) := fun i => ⌊x i / T⌋

/-- The translate of the basic cell by `-T n`, matching the sample convention. -/
def cellAt (T : ℝ) (n : (Lattice dim)) : Set (Space dim) := {x | cellIndex T x = -n}

theorem mem_cell_zero_iff {T : ℝ} (hT : 0 < T) (x : (Space dim)) :
    x ∈ cellAt T 0 ↔ ∀ i, 0 ≤ x i ∧ x i < T := by
  simp only [cellAt, Set.mem_setOf_eq, neg_zero, funext_iff, cellIndex, Pi.zero_apply,
    Int.floor_eq_zero_iff, Set.mem_Ico, le_div_iff₀ hT, div_lt_iff₀ hT, zero_mul, one_mul]

theorem cellIndex_sub {T : ℝ} (hT : T ≠ 0) (x : (Space dim)) (n : (Lattice dim)) :
    cellIndex T (x - latticeVector T n) = cellIndex T x - n := by
  funext i
  dsimp [cellIndex, latticeVector]
  have h : (x i - T * (n i : ℝ)) / T = x i / T - (n i : ℝ) := by field_simp
  rw [h, Int.floor_sub_intCast]

theorem measurableSet_cellAt (T : ℝ) (n : (Lattice dim)) : MeasurableSet (cellAt T n) := by
  have h : Measurable (cellIndex (dim := dim) T) := by unfold cellIndex; fun_prop
  exact h (measurableSet_singleton (-n))

theorem iUnion_cellAt (T : ℝ) : (⋃ n : (Lattice dim), cellAt T n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨-cellIndex T x, by simp [cellAt]⟩

theorem disjoint_cellAt (T : ℝ) : Pairwise (Function.onFun Disjoint (cellAt (dim := dim) T)) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro x hxn hxm
  exact hnm (neg_injective (hxn.symm.trans hxm))

/-- Integration over whole space by summing the translated samples on the basic cell. -/
theorem lintegral_cells {T : ℝ} (hT : 0 < T) {g : (Space dim) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x : (Space dim), g x) =
      ∫⁻ x in cellAt T 0, ∑' n : (Lattice dim), g (x - latticeVector T n) := by
  have hmap (n : (Lattice dim)) :
      (fun x : (Space dim) => x + -latticeVector T n) ⁻¹' cellAt T n = cellAt T 0 := by
    ext x
    change (cellIndex T (x - latticeVector T n) = -n) ↔ cellIndex T x = -0
    rw [cellIndex_sub hT.ne']
    simp
  have hone (n : (Lattice dim)) : (∫⁻ x in cellAt T n, g x) =
      ∫⁻ x in cellAt T 0, g (x - latticeVector T n) := by
    have hs := (measurePreserving_add_right (volume : Measure (Space dim)) (-latticeVector T n)
      ).setLIntegral_comp_preimage (measurableSet_cellAt T n) hg
    rw [hmap n] at hs
    exact hs.symm
  calc
    _ = ∫⁻ x in ⋃ n : (Lattice dim), cellAt T n, g x := by rw [iUnion_cellAt, Measure.restrict_univ]
    _ = ∑' n : (Lattice dim), ∫⁻ x in cellAt T n, g x :=
      lintegral_iUnion (measurableSet_cellAt T) (disjoint_cellAt T) _
    _ = ∑' n : (Lattice dim), ∫⁻ x in cellAt T 0, g (x - latticeVector T n) := tsum_congr hone
    _ = _ := (lintegral_tsum (fun n => (hg.comp (measurable_id.sub measurable_const)).aemeasurable)).symm

theorem ae_squareSummable_samples {T : ℝ} (hT : 0 < T) {f : (ScalarField dim)}
    (hf : Measurable f) (hL2 : MemLp f 2) :
    ∀ᵐ x ∂(volume.restrict (cellAt T 0)), Memℓp (samples T f x) 2 := by
  let g : (Space dim) → ℝ≥0∞ := fun x => ENNReal.ofReal (‖f x‖ ^ 2)
  have hg : Measurable g := (hf.norm.pow_const 2).ennreal_ofReal
  have hint := (memLp_two_iff_integrable_sq_norm hL2.1).mp hL2
  have hfinite : (∫⁻ x, g x) ≠ ⊤ := by
    change (∫⁻ x, ENNReal.ofReal ((fun y => ‖f y‖ ^ 2) x)) ≠ ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun x => sq_nonneg _))]
    exact ENNReal.ofReal_ne_top
  rw [lintegral_cells hT hg] at hfinite
  have hsample : ∀ᵐ x ∂(volume.restrict (cellAt T 0)),
      (∑' n : (Lattice dim), g (x - latticeVector T n)) < ⊤ :=
    ae_lt_top (Measurable.ennreal_tsum (fun n => hg.comp (measurable_id.sub measurable_const))) hfinite
  filter_upwards [hsample] with x hx
  have hs := ENNReal.summable_toReal hx.ne
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa [samples, g, ENNReal.toReal_ofReal (sq_nonneg _), Real.rpow_two] using hs

/-- Define Fourier synthesis from translated samples almost everywhere for square-integrable
fields. Its value on the exceptional set is zero. -/
def floquetL2 (T : ℝ) (f : (ScalarField dim)) (x : (Space dim)) : (BrillouinL2 dim) := by
  classical
  exact if hx : Memℓp (samples T f x) 2 then sampleTransform T f x hx else 0

/-- Whole-space Plancherel, with Lebesgue measure on space and normalized Haar
measure on the Brillouin torus. -/
theorem wholeSpace_parseval {T : ℝ} (hT : 0 < T) {f : (ScalarField dim)}
    (hf : Measurable f) (hL2 : MemLp f 2) :
    (∫⁻ x : (Space dim), ENNReal.ofReal (‖f x‖ ^ 2)) =
      ∫⁻ x in cellAt T 0, ENNReal.ofReal (∫ q : (BrillouinTorus dim), ‖floquetL2 T f x q‖ ^ 2) := by
  rw [lintegral_cells hT ((hf.norm.pow_const 2).ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards [ae_squareSummable_samples hT hf hL2] with x hx
  have hs := sampleTransform_parseval T f x hx
  rw [floquetL2, dif_pos hx, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hs.summable]



theorem finite_nearby_cells {T : ℝ} (hT : 0 < T) (x : (Space dim)) {C : Set (Space dim)}
    (hC : IsCompact C) :
    ∃ s : Finset (Lattice dim), ∀ y ∈ Metric.ball x 1, ∀ n : (Lattice dim),
      y - latticeVector T n ∈ C → n ∈ s := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hC.isBounded
  let N : ℤ := ⌈(1 + ‖x‖ + B) / T⌉
  refine ⟨Finset.Icc (fun _ => -N) (fun _ => N), ?_⟩
  intro y hy n hn
  have hy' : ‖y - x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hle : ‖y‖ ≤ 1 + ‖x‖ := calc
    ‖y‖ = ‖(y-x)+x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y-x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ _ := by linarith
  have hq : ‖latticeVector T n‖ ≤ 1 + ‖x‖ + B := calc
    _ = ‖y - (y - latticeVector T n)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖y‖ + ‖y - latticeVector T n‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hle (hB _ hn)
  have coord (j : (Fin dim)) : -(N : ℝ) ≤ (n j : ℝ) ∧ (n j : ℝ) ≤ N := by
    have hh := (norm_le_pi_norm (latticeVector T n) j).trans hq
    change ‖T * (n j : ℝ)‖ ≤ _ at hh
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hT, mul_comm] at hh
    have habs : |(n j : ℝ)| ≤ (N : ℝ) :=
      ((le_div_iff₀ hT).2 hh).trans (Int.le_ceil _)
    exact abs_le.mp habs
  exact Finset.mem_Icc.mpr ⟨fun j => by exact_mod_cast (coord j).1,
    fun j => by exact_mod_cast (coord j).2⟩

/-- A periodic material factor passes pointwise through the full Floquet sum. -/
theorem floquetSeries_periodic_mul (T : ℝ) (k : (Space dim)) {b : (ScalarField dim)} (hb : Periodic T b)
    (f : (ScalarField dim)) : floquetSeries T k (b * f) = b * floquetSeries T k f := by
  funext x
  change (∑' n : (Lattice dim), phase k (latticeVector T n) * (b (x-latticeVector T n) * f (x-latticeVector T n))) =
    b x * ∑' n : (Lattice dim), phase k (latticeVector T n) * f (x-latticeVector T n)
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have h := hb n (x-latticeVector T n)
  rw [sub_add_cancel] at h
  rw [←h]
  ring


private theorem translate_zero_near {T : ℝ} (k : (Space dim)) {f : (ScalarField dim)} {x : (Space dim)}
    {S : Finset (Lattice dim)} (hS : ∀ y ∈ Metric.ball x 1, ∀ n, y - latticeVector T n ∈ tsupport f → n ∈ S)
    {n : (Lattice dim)} (hn : n ∉ S) : (fun y => phase k (latticeVector T n) *
    f (y - latticeVector T n)) =ᶠ[𝓝 x] 0 := by
  filter_upwards [Metric.ball_mem_nhds x (zero_lt_one : (0:ℝ)<1)] with y hy
  change _ = 0
  have hout : y - latticeVector T n ∉ tsupport f := fun h => hn (hS y hy n h)
  rw [image_eq_zero_of_notMem_tsupport hout, mul_zero]

private theorem sum_near {T : ℝ} (k : (Space dim)) {f : (ScalarField dim)} {x : (Space dim)}
    {S : Finset (Lattice dim)} (hS : ∀ y ∈ Metric.ball x 1, ∀ n, y - latticeVector T n ∈ tsupport f → n ∈ S) :
    floquetSeries T k f =ᶠ[𝓝 x]
      (fun y => ∑ n ∈ S, phase k (latticeVector T n) * f (y-latticeVector T n)) := by
  filter_upwards [Metric.ball_mem_nhds x (zero_lt_one : (0:ℝ)<1)] with y hy
  apply tsum_eq_sum
  intro n hn
  have hout : y - latticeVector T n ∉ tsupport f := fun h => hn (hS y hy n h)
  rw [image_eq_zero_of_notMem_tsupport hout, mul_zero]

/-- Compactly supported smooth physical tests give smooth quasiperiodic sums. -/
theorem contDiff_floquetSeries {T : ℝ} (hT : 0 < T) (k : (Space dim)) {f : (ScalarField dim)}
    {d : WithTop ℕ∞} (hf : ContDiff ℝ d f) (hc : HasCompactSupport f) :
    ContDiff ℝ d (floquetSeries T k f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨S, hS⟩ := finite_nearby_cells hT x hc
  apply ContDiffAt.congr_of_eventuallyEq _ (sum_near k hS)
  apply ContDiff.contDiffAt
  exact ContDiff.sum fun n _ => contDiff_const.mul (hf.comp (contDiff_id.sub contDiff_const))

/-- A physical weak-operator core calculation: differentiation commutes with
Floquet periodization for compactly supported differentiable scalar fields. -/
theorem partialD_floquetSeries {T : ℝ} (hT : 0 < T) (k : (Space dim)) {f : (ScalarField dim)}
    (hf : Differentiable ℝ f) (hc : HasCompactSupport f) (j : (Fin dim)) :
    partialD j (floquetSeries T k f) = floquetSeries T k (partialD j f) := by
  funext x
  obtain ⟨S, hS⟩ := finite_nearby_cells hT x hc
  let A (n : (Lattice dim)) (y : (Space dim)) := phase k (latticeVector T n) * f (y - latticeVector T n)
  have hdiff (n : (Lattice dim)) : DifferentiableAt ℝ (A n) x :=
    ((differentiableAt_comp_sub (latticeVector T n)).2 (hf _)).const_mul _
  have hpartial (n : (Lattice dim)) : (fderiv ℝ (A n) x) (axisVector j) =
      phase k (latticeVector T n) * partialD j f (x-latticeVector T n) := by
    dsimp [A]
    rw [fderiv_const_mul ((differentiableAt_comp_sub (latticeVector T n)).2 (hf _)),
      fderiv_comp_sub]
    rfl
  change (fderiv ℝ (floquetSeries T k f) x) (axisVector j) = ∑' n : (Lattice dim), _
  rw [(sum_near k hS).fderiv_eq (𝕜 := ℝ)]
  change (fderiv ℝ (fun y => ∑ n ∈ S, A n y) x) (axisVector j) = _
  rw [fderiv_fun_sum (fun n _ => hdiff n), ContinuousLinearMap.sum_apply]
  simp_rw [hpartial]
  symm
  apply tsum_eq_sum
  intro n hn
  rw [← hpartial]
  have h := (translate_zero_near k hS hn).fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (A n) x = fderiv ℝ (fun _ : (Space dim) => (0:ℂ)) x at h
  rw [h, fderiv_fun_const]
  rfl


theorem summable_floquet_test {T : ℝ} (hT : 0 < T) (k x : (Space dim)) {f : (ScalarField dim)}
    (hc : HasCompactSupport f) :
    Summable (fun n : (Lattice dim) => phase k (latticeVector T n) * f (x-latticeVector T n)) := by
  obtain ⟨S, hS⟩ := finite_nearby_cells hT x hc
  apply summable_of_ne_finset_zero (s := S)
  intro n hn
  exact (translate_zero_near k hS hn).eq_of_nhds

theorem floquetSeries_sub {T : ℝ} (hT : 0 < T) (k : (Space dim)) {f g : (ScalarField dim)}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    floquetSeries T k (f-g) = floquetSeries T k f - floquetSeries T k g := by
  funext x
  simp only [floquetSeries, Pi.sub_apply, mul_sub]
  exact (summable_floquet_test hT k x hf).tsum_sub (summable_floquet_test hT k x hg)

section Plancherel
open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Pointwise Floquet series at a reciprocal-torus parameter. -/
def floquetAt (T : ℝ) (q : (BrillouinTorus dim)) (f : (ScalarField dim)) (x : (Space dim)) : ℂ :=
  ∑' n : (Lattice dim), samples T f x n * UnitAddTorus.mFourier n q

theorem floquetAt_reduced (T : ℝ) (k : (Space dim)) (f : (ScalarField dim)) :
    floquetAt T (reducedMomentum T k) f = floquetSeries T k f := by
  funext x
  apply tsum_congr
  intro n
  rw [lattice_character, mul_comm]
  rfl

/-- For every x the L² lattice transform of a compactly supported field
agrees almost everywhere in reciprocal space with its explicit finite series. -/
theorem floquetL2_eq_floquetAt {T : ℝ} (hT : 0 < T) {f : (ScalarField dim)}
    (hc : HasCompactSupport f) (x : (Space dim)) :
    floquetL2 T f x =ᵐ[volume] (fun q : (BrillouinTorus dim) => floquetAt T q f x) := by
  classical
  obtain ⟨S, hS⟩ := finite_nearby_cells hT x hc
  have hz {n : (Lattice dim)} (hn : n ∉ S) : samples T f x n = 0 := by
    change f (x - latticeVector T n) = 0
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hn (hS x (Metric.mem_ball_self zero_lt_one) n h)
  have hm : Memℓp (samples T f x) 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    apply summable_of_ne_finset_zero (s := S)
    intro n hn
    simp [hz hn]
  let P : C((BrillouinTorus dim), ℂ) := ∑ n ∈ S, samples T f x n • UnitAddTorus.mFourier n
  have he : floquetL2 T f x = ContinuousMap.toLp (E := ℂ) 2 volume ℂ P := by
    rw [floquetL2, dif_pos hm]
    change latticeFourier ⟨samples T f x, hm⟩ = _
    rw [← (latticeFourier_series ⟨samples T f x, hm⟩).tsum_eq]
    rw [tsum_eq_sum (s := S) (fun n hn => by
      change samples T f x n • UnitAddTorus.mFourierLp 2 n = 0
      rw [hz hn, zero_smul])]
    simp [P, UnitAddTorus.mFourierLp]
  rw [he]
  apply (ContinuousMap.coeFn_toLp volume P).trans
  filter_upwards with q
  change P q = _
  simp only [P, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact (tsum_eq_sum (s := S) (fun n hn => by
    change samples T f x n * UnitAddTorus.mFourier n q = 0
    rw [hz hn, zero_mul])).symm

/-- Whole-space energy of a compactly supported smooth test equals its integrated
cell energy computed from the same pointwise Floquet transform that intertwines the exterior derivative. -/
theorem wholeSpace_parseval_tests {T : ℝ} (hT : 0 < T) {f : (ScalarField dim)}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫⁻ x : (Space dim), ENNReal.ofReal (‖f x‖ ^ 2)) =
      ∫⁻ x in cellAt T 0, ENNReal.ofReal (∫ q : (BrillouinTorus dim), ‖floquetAt T q f x‖ ^ 2) := by
  rw [wholeSpace_parseval hT hf.measurable (hf.memLp_of_hasCompactSupport hc)]
  apply lintegral_congr
  intro x
  congr 1
  apply integral_congr_ae
  filter_upwards [floquetL2_eq_floquetAt hT hc x] with q hq
  rw [hq]

theorem continuous_floquetAt {T : ℝ} (hT : 0 < T) {f : (ScalarField dim)}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (fun p : (Space dim) × (BrillouinTorus dim) => floquetAt T p.2 f p.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨S, hS⟩ := finite_nearby_cells hT p.1 hc
  let A (n : (Lattice dim)) (p : (Space dim) × (BrillouinTorus dim)) :=
    samples T f p.1 n * UnitAddTorus.mFourier n p.2
  have he : (fun p : (Space dim) × (BrillouinTorus dim) => floquetAt T p.2 f p.1) =ᶠ[𝓝 p]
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
def fiberEnergy (T : ℝ) (q : (BrillouinTorus dim)) (f : (ScalarField dim)) : ℝ≥0∞ :=
  ∫⁻ x in cellAt T 0, ENNReal.ofReal (‖floquetAt T q f x‖ ^ 2)

/-- Tonelli puts the Bloch parameter on the outside, so a uniform fiber
estimate can be integrated without selecting a wavevector. -/
theorem energy_eq_integral_fibers {T : ℝ} (hT : 0 < T) {f : (ScalarField dim)}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫⁻ x : (Space dim), ENNReal.ofReal (‖f x‖ ^ 2)) = ∫⁻ q, fiberEnergy T q f := by
  rw [wholeSpace_parseval_tests hT hf hc]
  have hcont := continuous_floquetAt hT hf hc
  calc
    _ = ∫⁻ x in cellAt T 0, ∫⁻ q : (BrillouinTorus dim), ENNReal.ofReal (‖floquetAt T q f x‖ ^ 2) := by
      apply lintegral_congr
      intro x
      have hq : Continuous (fun q : (BrillouinTorus dim) => floquetAt T q f x) :=
        hcont.comp ((continuous_const (y := x)).prodMk continuous_id)
      have hI : Integrable (fun q : (BrillouinTorus dim) => ‖floquetAt T q f x‖ ^ 2) :=
        (hq.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun _ => sq_nonneg _)
    _ = _ := lintegral_lintegral_swap ((hcont.norm.pow 2).measurable.ennreal_ofReal.aemeasurable)

/-- A common cell estimate implies the same whole-space squared-norm
estimate with precisely the same constant. -/
theorem integrated_fiber_bound {T : ℝ} (hT : 0 < T) {u r : (ScalarField dim)}
    (hu : Continuous u) (huc : HasCompactSupport u) (hr : Continuous r) (hrc : HasCompactSupport r)
    (C : ℝ≥0) (bound : ∀ᵐ q, fiberEnergy T q u ≤ (C : ℝ≥0∞) * fiberEnergy T q r) :
    (∫⁻ x : (Space dim), ENNReal.ofReal (‖u x‖ ^ 2)) ≤
      (C : ℝ≥0∞) * ∫⁻ x : (Space dim), ENNReal.ofReal (‖r x‖ ^ 2) := by
  rw [energy_eq_integral_fibers hT hu huc, energy_eq_integral_fibers hT hr hrc]
  calc
    _ ≤ ∫⁻ q, (C : ℝ≥0∞) * fiberEnergy T q r := lintegral_mono_ae bound
    _ = _ := lintegral_const_mul' _ _ ENNReal.coe_ne_top


end Plancherel


end MaxwellND.Floquet
