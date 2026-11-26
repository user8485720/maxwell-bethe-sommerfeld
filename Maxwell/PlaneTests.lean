import Maxwell.CellFourier
import Maxwell.FiberModes

/-! # Physical periodic tests in cell Fourier coordinates -/

noncomputable section
namespace Maxwell.Fiber

open MeasureTheory
open scoped Topology ContDiff

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The positive-exponential scalar plane wave on a physical period cell. -/
def planeScalar (T : ℝ) (n : Lattice) : Bloch.ScalarField :=
  UnitAddTorus.mFourier n ∘ cellProjection T

theorem planeScalar_eq_phase (T : ℝ) (n : Lattice) (x : Bloch.Space) :
    planeScalar T n x = Bloch.phase (wave (2 * Real.pi / T) 0 n) x := by
  simp only [planeScalar, Function.comp_apply, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    cellProjection, fourier_coe_apply, Bloch.phase, Bloch.exponent_apply, wave, Pi.zero_apply,
    add_zero, ← Complex.exp_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem planeScalar_contDiff (T : ℝ) (n : Lattice) {r : WithTop ℕ∞} :
    ContDiff ℝ r (planeScalar T n) := by
  have h : planeScalar T n = Bloch.phase (wave (2 * Real.pi / T) 0 n) :=
    funext (planeScalar_eq_phase T n)
  rw [h]
  exact Bloch.contDiff_phase (wave (2 * Real.pi / T) 0 n)

@[simp] theorem norm_planeScalar (T : ℝ) (n : Lattice) (x : Bloch.Space) :
    ‖planeScalar T n x‖ = 1 := by
  rw [planeScalar_eq_phase, Bloch.norm_phase]

theorem partialD_planeScalar (T : ℝ) (n : Lattice) (j : Axis) (x : Bloch.Space) :
    Bloch.partialD j (planeScalar T n) x =
      (Complex.I * (wave (2 * Real.pi / T) 0 n j : ℂ)) * planeScalar T n x := by
  let p := wave (2 * Real.pi / T) 0 n
  have hg : planeScalar T n = Bloch.gauge p (fun _ => 1) := by
    funext y
    rw [planeScalar_eq_phase]
    simp [Bloch.gauge, p]
  rw [hg, Bloch.partialD_gauge p j (differentiable_const (1 : ℂ))]
  simp [Bloch.gauge, Bloch.covD, Bloch.partialD, p, mul_comm]

theorem planeScalar_periodic {T : ℝ} (hT : T ≠ 0) (n : Lattice) :
    Bloch.Periodic T (planeScalar T n) := by
  intro m x
  change UnitAddTorus.mFourier n (cellProjection T (x + Bloch.latticeVector T m)) =
    UnitAddTorus.mFourier n (cellProjection T x)
  apply congrArg (fun q => UnitAddTorus.mFourier n q)
  funext i
  simp only [cellProjection, Pi.add_apply, Bloch.latticeVector, add_div, AddCircle.coe_add,
    mul_div_cancel_left₀ _ hT]
  rw [show ((m i : ℝ) : UnitAddCircle) = 0 from
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨m i, by simp [zsmul_eq_mul]⟩, add_zero]

/-- A plane wave with a constant vector polarization. -/
def planeVector (T : ℝ) (n : Lattice) (v : Polarization) : Bloch.VectorField :=
  fun i x => planeScalar T n x * v i

theorem planeVector_periodic {T : ℝ} (hT : T ≠ 0) (n : Lattice) (v : Polarization) (i : Axis) :
    Bloch.Periodic T (planeVector T n v i) := by
  intro m x
  simp only [planeVector, planeScalar_periodic hT n m x]

theorem planeVector_contDiff (T : ℝ) (n : Lattice) (v : Polarization) (i : Axis) {r : WithTop ℕ∞} :
    ContDiff ℝ r (planeVector T n v i) :=
  (planeScalar_contDiff T n).mul contDiff_const

/-- Encode a periodic vector by its `ℓ²` Fourier coefficients. -/
def cellCoefficients {T : ℝ} (hT : T ≠ 0) {F : Bloch.VectorField}
    (hp : ∀ i, Bloch.Periodic T (F i)) (hc : ∀ i, Continuous (F i)) : CellL2 :=
  cellFourier.symm (cellVector hT hp hc)

theorem cellCoefficients_apply {T : ℝ} (hT : T ≠ 0) {F : Bloch.VectorField}
    (hp : ∀ i, Bloch.Periodic T (F i)) (hc : ∀ i, Continuous (F i)) (n : Lattice) (i : Axis) :
    cellCoefficients hT hp hc n i = cellCoefficient hT (hp i) (hc i) n :=
  cellFourier_symm_cellVector hT hp hc n i

/-- The physical periodic plane wave represents exactly the corresponding single mode. -/
theorem cellCoefficients_planeVector {T : ℝ} (hT : T ≠ 0) (n : Lattice) (v : Polarization) :
    cellCoefficients hT (planeVector_periodic hT n v)
      (fun i => (planeVector_contDiff T n v i (r := 0)).continuous) = lp.single 2 n v := by
  classical
  apply Subtype.ext
  funext m
  apply PiLp.ext
  intro i
  let f : C(Bloch.BrillouinTorus, ℂ) := v i • UnitAddTorus.mFourier n
  rw [cellCoefficients_apply]
  have hdesc : descendCell hT (planeVector_periodic hT n v i)
      (planeVector_contDiff T n v i (r := 0)).continuous = f := by
    ext q
    obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
    rw [descendCell_projection]
    change UnitAddTorus.mFourier n (cellProjection T x) * v i =
      v i * UnitAddTorus.mFourier n (cellProjection T x)
    exact mul_comm _ _
  unfold cellCoefficient
  rw [hdesc, ← UnitAddTorus.mFourierCoeff_toLp, ← UnitAddTorus.mFourierBasis_repr]
  change (UnitAddTorus.mFourierBasis (d := Axis)).repr
    ((ContinuousMap.toLp 2 volume ℂ) (v i • UnitAddTorus.mFourier n)) m = _
  rw [map_smul]
  have hbas : (ContinuousMap.toLp 2 volume ℂ) (UnitAddTorus.mFourier n) =
      UnitAddTorus.mFourierBasis n := by
    rw [UnitAddTorus.coe_mFourierBasis]
  rw [hbas, map_smul, HilbertBasis.repr_self]
  by_cases h : m = n
  · subst m
    simp [lp.coeFn_smul]
  · simp [lp.coeFn_smul, Pi.single_eq_of_ne h]

/-- Fourier coefficients of a classical covariant curl belong to the full
cell curl graph, with the original periodic vector as the argument. -/
theorem cellCurl_covCurl {T : ℝ} (hT : T ≠ 0) {F : Bloch.VectorField}
    (hp : ∀ i, Bloch.Periodic T (F i)) (hc : ∀ i, ContDiff ℝ 2 (F i)) (k : Wave) :
    CellCurl (2 * Real.pi / T) k (cellCoefficients hT hp (fun i => (hc i).continuous))
      (cellCoefficients hT (Bloch.periodic_covCurl hp k)
        (fun i => (Bloch.contDiff_covCurl k hc i).continuous)) :=
  fun n => (cellFourier_covCurl hT hp hc k n).symm

theorem periodic_covGrad {T : ℝ} {Q : Bloch.ScalarField} (hp : Bloch.Periodic T Q)
    (k : Wave) (i : Axis) : Bloch.Periodic T (Bloch.covGrad k Q i) :=
  hp.covD k i

theorem contDiff_covGrad {Q : Bloch.ScalarField} (hc : ContDiff ℝ 3 Q)
    (k : Wave) (i : Axis) : ContDiff ℝ 2 (Bloch.covGrad k Q i) := by
  exact ((hc.contDiff_fderiv_apply (m := 2) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)).add
    (contDiff_const.mul (hc.of_le (by norm_num)))

private theorem cellCoefficients_eq_zero {T : ℝ} (hT : T ≠ 0) {F : Bloch.VectorField}
    (hp : ∀ i, Bloch.Periodic T (F i)) (hc : ∀ i, Continuous (F i)) (hzero : F = 0) :
    cellCoefficients hT hp hc = 0 := by
  have hv : cellVector hT hp hc = 0 := by
    apply Lp.ext
    filter_upwards [cellVector_ae hT hp hc, Lp.coeFn_zero (E := Polarization) (p := 2)
      (μ := (volume : Measure Bloch.BrillouinTorus))] with q hq h0
    rw [hq, h0]
    apply PiLp.ext
    intro i
    obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
    change descendCell hT (hp i) (hc i) (cellProjection T x) = 0
    rw [descendCell_projection, hzero]
    rfl
  simp [cellCoefficients, hv]

/-- Every sufficiently smooth periodic scalar potential yields a curl-free
electric correction in cell Fourier coordinates. -/
theorem cellCurl_covGrad {T : ℝ} (hT : T ≠ 0) {Q : Bloch.ScalarField}
    (hp : Bloch.Periodic T Q) (hc : ContDiff ℝ 3 Q) (k : Wave) :
    CellCurl (2 * Real.pi / T) k
      (cellCoefficients hT (periodic_covGrad hp k) (fun i => (contDiff_covGrad hc k i).continuous)) 0 := by
  have h := cellCurl_covCurl hT (periodic_covGrad hp k) (contDiff_covGrad hc k) k
  have hzero := Bloch.covCurl_covGrad k (hc.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
  rw [cellCoefficients_eq_zero hT _ _ hzero] at h
  exact h

/-- Haar probability bounds the squared Fourier norm by the sum of the
squared uniform bounds on the physical components. -/
theorem cellCoefficients_norm_sq_le {T : ℝ} (hT : T ≠ 0) {F : Bloch.VectorField}
    (hp : ∀ i, Bloch.Periodic T (F i)) (hc : ∀ i, Continuous (F i))
    (B : Axis → ℝ) (hB : ∀ i x, ‖F i x‖ ≤ B i) :
    ‖cellCoefficients hT hp hc‖ ^ 2 ≤ ∑ i, (B i)^2 := by
  rw [cellCoefficients, LinearIsometryEquiv.norm_map, cellTorus_norm_sq]
  have hval : Integrable (fun q => ‖cellVector hT hp hc q‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (cellVector hT hp hc)).1).mp
      (Lp.memLp (cellVector hT hp hc))
  calc
    _ ≤ ∫ _ : Bloch.BrillouinTorus, ∑ i, (B i)^2 := by
      refine integral_mono_ae hval (integrable_const _) ?_
      filter_upwards [cellVector_ae hT hp hc] with q hq
      rw [hq, EuclideanSpace.norm_sq_eq]
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
      simpa only [PiLp.toLp_apply, descendCell_projection] using
        pow_le_pow_left₀ (norm_nonneg _) (hB i x) 2
    _ = _ := by simp

/-- A common component sup bound gives a vector Fourier norm bound with the
Euclidean factor for three components. -/
theorem cellCoefficients_norm_le {T : ℝ} (hT : T ≠ 0) {F : Bloch.VectorField}
    (hp : ∀ i, Bloch.Periodic T (F i)) (hc : ∀ i, Continuous (F i))
    {B : ℝ} (hB : ∀ i x, ‖F i x‖ ≤ B) :
    ‖cellCoefficients hT hp hc‖ ≤ Real.sqrt 3 * B := by
  have hB₀ := (norm_nonneg _).trans (hB 0 0)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB₀)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simpa using cellCoefficients_norm_sq_le hT hp hc (fun _ => B) hB

end Maxwell.Fiber
