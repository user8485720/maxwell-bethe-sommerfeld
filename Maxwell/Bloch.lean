import Mathlib

/-!
# Classical Bloch gauge for Maxwell fields in three dimensions

The quasimomentum is in radians per unit length. Translation by a period vector
`a` gives the multiplier `exp (I * (k · a))`. All derivatives are real
Fréchet derivatives of complex-valued functions on three-dimensional space.
-/

noncomputable section

namespace Maxwell.Bloch

abbrev Axis := Fin 3
abbrev Space := Axis → ℝ
abbrev ScalarField := Space → ℂ
abbrev VectorField := Axis → ScalarField

def axisVector (j : Axis) : Space := Pi.single j 1

def waveVector (k : Space) : Space →L[ℝ] ℝ :=
  ∑ j, k j • ContinuousLinearMap.proj j

def exponent (k : Space) : Space →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp (waveVector k)

def phase (k x : Space) : ℂ := Complex.exp (exponent k x)

theorem waveVector_apply (k x : Space) :
    waveVector k x = ∑ j, k j * x j := by
  simp [waveVector, ContinuousLinearMap.sum_apply, smul_eq_mul]

theorem exponent_apply (k x : Space) :
    exponent k x = Complex.I * (∑ j, k j * x j : ℝ) := by
  simp [exponent, waveVector_apply]

theorem exponent_axisVector (k : Space) (j : Axis) :
    exponent k (axisVector j) = Complex.I * (k j : ℂ) := by
  rw [exponent_apply]
  congr 2
  rw [Finset.sum_eq_single j]
  · simp [axisVector]
  · intro i _ hij
    simp [axisVector, Pi.single_eq_of_ne hij]
  · simp

@[simp] theorem phase_ne_zero (k x : Space) : phase k x ≠ 0 :=
  Complex.exp_ne_zero _

@[simp] theorem norm_phase (k x : Space) : ‖phase k x‖ = 1 := by
  simp [phase, Complex.norm_exp, exponent_apply]

theorem phase_add (k x a : Space) : phase k (x + a) = phase k x * phase k a := by
  simp [phase, Complex.exp_add]

def latticeVector (T : ℝ) (n : Axis → ℤ) : Space := fun i => T * (n i : ℝ)

def Periodic (T : ℝ) (f : ScalarField) : Prop :=
  ∀ n x, f (x + latticeVector T n) = f x

def Quasiperiodic (T : ℝ) (k : Space) (f : ScalarField) : Prop :=
  ∀ n x, f (x + latticeVector T n) = phase k (latticeVector T n) * f x

def gauge (k : Space) (f : ScalarField) : ScalarField := fun x => phase k x * f x

def ungauge (k : Space) (f : ScalarField) : ScalarField := fun x => f x / phase k x

@[simp] theorem gauge_ungauge (k : Space) (f : ScalarField) : gauge k (ungauge k f) = f := by
  funext x
  simp [gauge, ungauge, mul_div_cancel₀, phase_ne_zero]

@[simp] theorem ungauge_gauge (k : Space) (f : ScalarField) : ungauge k (gauge k f) = f := by
  funext x
  simp [gauge, ungauge, phase_ne_zero]

theorem quasiperiodic_gauge_iff (T : ℝ) (k : Space) (f : ScalarField) :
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
def gaugeEquiv (T : ℝ) (k : Space) :
    {f : ScalarField // Periodic T f} ≃ {f : ScalarField // Quasiperiodic T k f} where
  toFun f := ⟨gauge k f.1, (quasiperiodic_gauge_iff T k f.1).2 f.2⟩
  invFun f := ⟨ungauge k f.1, (quasiperiodic_gauge_iff T k _).1 (by simpa using f.2)⟩
  left_inv f := Subtype.ext (ungauge_gauge k f.1)
  right_inv f := Subtype.ext (gauge_ungauge k f.1)

def partialD (j : Axis) (f : ScalarField) : ScalarField :=
  fun x => fderiv ℝ f x (axisVector j)

/-- The constant-coefficient derivative in periodic gauge. -/
def covD (k : Space) (j : Axis) (f : ScalarField) : ScalarField :=
  fun x => partialD j f x + (Complex.I * (k j : ℂ)) * f x

theorem hasFDerivAt_phase (k x : Space) :
    HasFDerivAt (phase k) (phase k x • exponent k) x :=
  (exponent k).hasFDerivAt.cexp

theorem partialD_gauge (k : Space) (j : Axis) {f : ScalarField}
    (hf : Differentiable ℝ f) : partialD j (gauge k f) = gauge k (covD k j f) := by
  funext x
  have h := (hasFDerivAt_phase k x).mul (hf x).hasFDerivAt
  change (fderiv ℝ (phase k * f) x) (axisVector j) = _
  rw [h.fderiv]
  simp only [partialD, gauge, covD, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, exponent_axisVector]
  ring

def grad (f : ScalarField) : VectorField := fun j => partialD j f

def covGrad (k : Space) (f : ScalarField) : VectorField := fun j => covD k j f

def vectorGauge (k : Space) (F : VectorField) : VectorField := fun j => gauge k (F j)

def divWith (D : Axis → ScalarField → ScalarField) (F : VectorField) : ScalarField :=
  ∑ j, D j (F j)

def curlWith (D : Axis → ScalarField → ScalarField) (F : VectorField) : VectorField :=
  ![D 1 (F 2) - D 2 (F 1), D 2 (F 0) - D 0 (F 2), D 0 (F 1) - D 1 (F 0)]

abbrev div := divWith partialD
abbrev curl := curlWith partialD
abbrev covDiv (k : Space) := divWith (covD k)
abbrev covCurl (k : Space) := curlWith (covD k)

theorem grad_gauge (k : Space) {f : ScalarField} (hf : Differentiable ℝ f) :
    grad (gauge k f) = vectorGauge k (covGrad k f) := funext (fun j => partialD_gauge k j hf)

theorem div_gauge (k : Space) {F : VectorField} (hF : ∀ j, Differentiable ℝ (F j)) :
    div (vectorGauge k F) = gauge k (covDiv k F) := by
  funext x
  simp [divWith, vectorGauge, partialD_gauge _ _ (hF _), gauge, Finset.mul_sum]

theorem curl_gauge (k : Space) {F : VectorField} (hF : ∀ j, Differentiable ℝ (F j)) :
    curl (vectorGauge k F) = vectorGauge k (covCurl k F) := by
  funext j x
  fin_cases j <;> simp [curlWith, vectorGauge, partialD_gauge _ _ (hF _), gauge, mul_sub]

/-- Coordinate derivatives preserve periodicity, including for the totalized derivative. -/
theorem Periodic.partialD {T : ℝ} {f : ScalarField} (hf : Periodic T f) (j : Axis) :
    Periodic T (partialD j f) := by
  intro n x
  have heq : (fun y => f (y + latticeVector T n)) = f := funext (hf n)
  simp only [Maxwell.Bloch.partialD, ← fderiv_comp_add_right (latticeVector T n), heq]

theorem Periodic.covD {T : ℝ} {f : ScalarField} (hf : Periodic T f) (k : Space) (j : Axis) :
    Periodic T (covD k j f) := by
  intro n x
  simp [Maxwell.Bloch.covD, hf.partialD j n x, hf n x]

theorem periodic_covCurl {T : ℝ} {F : VectorField}
    (hF : ∀ j, Periodic T (F j)) (k : Space) (j : Axis) :
    Periodic T (covCurl k F j) := by
  intro n x
  fin_cases j <;> simp [curlWith, (hF _).covD k _ n x]

theorem contDiff_phase (k : Space) {n : WithTop ℕ∞} : ContDiff ℝ n (phase k) :=
  (exponent k).contDiff.cexp

theorem contDiff_partialD (j : Axis) {f : ScalarField} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialD j f) := by
  exact (hf.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)

theorem contDiff_covD (k : Space) (j : Axis) {f : ScalarField} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (covD k j f) := by
  exact (contDiff_partialD j hf).add (contDiff_const.mul (hf.of_le (by norm_num)))

theorem contDiff_covCurl (k : Space) {F : VectorField} (hF : ∀ j, ContDiff ℝ 2 (F j))
    (j : Axis) : ContDiff ℝ 1 (covCurl k F j) := by
  fin_cases j <;> apply ContDiff.sub <;> exact contDiff_covD k _ (hF _)

/-- The twice-applied physical curl is conjugate to the periodic-gauge curl--curl. -/
theorem curlCurl_gauge (k : Space) {F : VectorField} (hF : ∀ j, ContDiff ℝ 2 (F j)) :
    curl (curl (vectorGauge k F)) = vectorGauge k (covCurl k (covCurl k F)) := by
  rw [curl_gauge k (fun j => (hF j).differentiable (by norm_num)),
      curl_gauge k (fun j => (contDiff_covCurl k hF j).differentiable (by simp))]

/-- Pointwise multiplication by a general complex-valued material tensor. -/
def material (A : Axis → Axis → ScalarField) (F : VectorField) : VectorField :=
  fun i x => ∑ j, A i j x * F j x

theorem material_vectorGauge (k : Space) (A : Axis → Axis → ScalarField) (F : VectorField) :
    material A (vectorGauge k F) = vectorGauge k (material A F) := by
  funext i x
  simp only [material, vectorGauge, gauge, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem vectorGauge_injective (k : Space) : Function.Injective (vectorGauge k) := by
  intro F G h
  funext j x
  exact mul_left_cancel₀ (phase_ne_zero k x) (congrFun (congrFun h j) x)

/-- Maxwell's classical electric-field equation has equivalent periodic and Bloch forms.
The pointwise tensor can already include the energy factor. -/
theorem electric_equation_iff (k : Space) (A : Axis → Axis → ScalarField) {F : VectorField}
    (hF : ∀ j, ContDiff ℝ 2 (F j)) :
    curl (curl (vectorGauge k F)) = material A (vectorGauge k F) ↔
      covCurl k (covCurl k F) = material A F := by
  rw [curlCurl_gauge k hF, material_vectorGauge]
  exact (vectorGauge_injective k).eq_iff



theorem faceMultiplier {T : ℝ} {k : Space} {f : ScalarField} (hf : Quasiperiodic T k f)
    (i : Axis) (y : Fin 2 → ℝ) :
    f (i.insertNth T y) = phase k (latticeVector T (Pi.single i 1)) * f (i.insertNth 0 y) := by
  rw [← hf]
  congr 1
  funext j
  induction j using i.succAboveCases with
  | x => simp [latticeVector]
  | p j => simp [latticeVector]

theorem partialD_quasiperiodic {T : ℝ} {k : Space} {f : ScalarField}
    (hQ : Quasiperiodic T k f) (hf : Differentiable ℝ f) (j : Axis) :
    Quasiperiodic T k (partialD j f) := by
  intro n x
  have heq : (fun y => f (y + latticeVector T n)) =
      fun y => phase k (latticeVector T n) * f y := funext (hQ n)
  simp only [partialD, ← fderiv_comp_add_right (latticeVector T n), heq,
    fderiv_const_mul (hf x), ContinuousLinearMap.smul_apply, smul_eq_mul]

private theorem eval_partialD₂ (i j : Axis) {f : ScalarField} (hf : ContDiff ℝ 2 f) (x : Space) :
    partialD i (partialD j f) x = fderiv ℝ (fderiv ℝ f) x (axisVector i) (axisVector j) := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold partialD
  rw [fderiv_clm_apply (h x) (differentiableAt_const (axisVector j))]
  simp

theorem partialD_comm (i j : Axis) {f : ScalarField} (hf : ContDiff ℝ 2 f) :
    partialD i (partialD j f) = partialD j (partialD i f) := by
  funext x
  rw [eval_partialD₂ i j hf, eval_partialD₂ j i hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem gauge_injective (k : Space) : Function.Injective (gauge k) :=
  Function.LeftInverse.injective (ungauge_gauge k)

/-- Covariant partials commute because the Bloch connection is conjugate to ordinary
differentiation on Euclidean space. -/
theorem covD_comm (k : Space) (i j : Axis) {f : ScalarField} (hf : ContDiff ℝ 2 f) :
    covD k i (covD k j f) = covD k j (covD k i f) := by
  apply gauge_injective k
  have hg : ContDiff ℝ 2 (gauge k f) := (contDiff_phase k).mul hf
  have hf' := hf.differentiable (by norm_num)
  have hc a := (contDiff_covD k a hf).differentiable (by norm_num)
  rw [← partialD_gauge k i (hc j), ← partialD_gauge k j (hc i),
      ← partialD_gauge k j hf', ← partialD_gauge k i hf']
  exact partialD_comm i j hg

theorem covCurl_covGrad (k : Space) {f : ScalarField} (hf : ContDiff ℝ 2 f) :
    covCurl k (covGrad k f) = 0 := by
  funext j
  fin_cases j <;> exact sub_eq_zero.mpr (covD_comm k _ _ hf)

theorem covD_sub (k : Space) (j : Axis) {f g : ScalarField} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : covD k j (f - g) = covD k j f - covD k j g := by
  funext x
  simp only [covD, partialD, fderiv_sub (hf x) (hg x), ContinuousLinearMap.sub_apply, Pi.sub_apply]
  ring

theorem covDiv_covCurl (k : Space) {F : VectorField} (hF : ∀ j, ContDiff ℝ 2 (F j)) :
    covDiv k (covCurl k F) = 0 := by
  have hd i j := (contDiff_covD k i (hF j)).differentiable (by norm_num)
  simp [divWith, curlWith, Fin.sum_univ_three, covD_sub k _ (hd _ _) (hd _ _),
    covD_comm k _ _ (hF _)]

section LatticeFourier

open MeasureTheory
open scoped ENNReal

abbrev Lattice := Axis → ℤ
abbrev BrillouinTorus := UnitAddTorus Axis
abbrev LatticeL2 := lp (fun _ : Lattice => ℂ) 2

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev BrillouinL2 := Lp ℂ 2 (volume : Measure BrillouinTorus)

/-- The Fourier synthesis map in the lattice index, with positive exponential convention. -/
def latticeFourier : LatticeL2 ≃ₗᵢ[ℂ] BrillouinL2 :=
  (UnitAddTorus.mFourierBasis (d := Axis)).repr.symm

theorem latticeFourier_coeff (c : LatticeL2) (n : Lattice) :
    UnitAddTorus.mFourierCoeff (latticeFourier c) n = c n := by
  rw [← UnitAddTorus.mFourierBasis_repr]
  change ((UnitAddTorus.mFourierBasis (d := Axis)).repr
    ((UnitAddTorus.mFourierBasis (d := Axis)).repr.symm c)) n = _
  simp

/-- Plancherel in the three lattice directions with normalized Haar measure. -/
theorem latticeFourier_parseval (c : LatticeL2) :
    HasSum (fun n => ‖c n‖ ^ 2) (∫ q : BrillouinTorus, ‖latticeFourier c q‖ ^ 2) := by
  simpa only [latticeFourier_coeff] using UnitAddTorus.hasSum_sq_mFourierCoeff (latticeFourier c)

theorem latticeFourier_series (c : LatticeL2) :
    HasSum (fun n => c n • UnitAddTorus.mFourierLp 2 n) (latticeFourier c) := by
  simpa only [latticeFourier_coeff] using UnitAddTorus.hasSum_mFourier_series_L2 (latticeFourier c)

/-- Fractional reciprocal-lattice coordinates of a physical quasimomentum. -/
def reducedMomentum (T : ℝ) (k : Space) : BrillouinTorus :=
  fun j => ((T * k j / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem lattice_character (T : ℝ) (k : Space) (n : Lattice) :
    UnitAddTorus.mFourier n (reducedMomentum T k) = phase k (latticeVector T n) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, reducedMomentum, fourier_coe_apply,
    phase, exponent_apply, latticeVector, ← Complex.exp_sum, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  field_simp [Real.pi_ne_zero]

theorem latticeVector_add (T : ℝ) (n m : Lattice) :
    latticeVector T (n + m) = latticeVector T n + latticeVector T m := by
  funext i
  simp [latticeVector, mul_add]

/-- The pointwise Floquet series for translated field values.
For absolutely summable samples this is the ordinary convergent series. -/
def floquetSeries (T : ℝ) (k : Space) (f : ScalarField) : ScalarField :=
  fun x => ∑' n : Lattice, phase k (latticeVector T n) * f (x - latticeVector T n)

theorem quasiperiodic_floquetSeries (T : ℝ) (k : Space) (f : ScalarField) :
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
def samples (T : ℝ) (f : ScalarField) (x : Space) (n : Lattice) : ℂ :=
  f (x - latticeVector T n)

def sampleTransform (T : ℝ) (f : ScalarField) (x : Space) (hx : Memℓp (samples T f x) 2) :
    BrillouinL2 := latticeFourier ⟨samples T f x, hx⟩

theorem sampleTransform_parseval (T : ℝ) (f : ScalarField) (x : Space)
    (hx : Memℓp (samples T f x) 2) :
    HasSum (fun n : Lattice => ‖f (x - latticeVector T n)‖ ^ 2)
      (∫ q : BrillouinTorus, ‖sampleTransform T f x hx q‖ ^ 2) :=
  latticeFourier_parseval ⟨samples T f x, hx⟩

/-- Inverting the transform at lattice index zero recovers the original field value. -/
theorem sampleTransform_recovers (T : ℝ) (f : ScalarField) (x : Space)
    (hx : Memℓp (samples T f x) 2) :
    UnitAddTorus.mFourierCoeff (sampleTransform T f x hx) 0 = f x := by
  change UnitAddTorus.mFourierCoeff (latticeFourier (⟨samples T f x, hx⟩ : LatticeL2)) 0 = _
  rw [latticeFourier_coeff]
  change f (x - latticeVector T 0) = f x
  have hz : latticeVector T 0 = 0 := by funext i; simp [latticeVector]
  rw [hz, sub_zero]


/-- Integer coordinates of the half-open cubic cell containing a point. -/
def cellIndex (T : ℝ) (x : Space) : Lattice := fun i => ⌊x i / T⌋

/-- The translate of the basic cell by `-T n`, matching the sample convention. -/
def cellAt (T : ℝ) (n : Lattice) : Set Space := {x | cellIndex T x = -n}

theorem mem_cell_zero_iff {T : ℝ} (hT : 0 < T) (x : Space) :
    x ∈ cellAt T 0 ↔ ∀ i, 0 ≤ x i ∧ x i < T := by
  simp only [cellAt, Set.mem_setOf_eq, neg_zero, funext_iff, cellIndex, Pi.zero_apply,
    Int.floor_eq_zero_iff, Set.mem_Ico, le_div_iff₀ hT, div_lt_iff₀ hT, zero_mul, one_mul]

theorem cellIndex_sub {T : ℝ} (hT : T ≠ 0) (x : Space) (n : Lattice) :
    cellIndex T (x - latticeVector T n) = cellIndex T x - n := by
  funext i
  dsimp [cellIndex, latticeVector]
  have h : (x i - T * (n i : ℝ)) / T = x i / T - (n i : ℝ) := by field_simp
  rw [h, Int.floor_sub_intCast]

theorem measurableSet_cellAt (T : ℝ) (n : Lattice) : MeasurableSet (cellAt T n) := by
  have h : Measurable (cellIndex T) := by unfold cellIndex; fun_prop
  exact h (measurableSet_singleton (-n))

theorem iUnion_cellAt (T : ℝ) : (⋃ n : Lattice, cellAt T n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨-cellIndex T x, by simp [cellAt]⟩

theorem disjoint_cellAt (T : ℝ) : Pairwise (Function.onFun Disjoint (cellAt T)) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro x hxn hxm
  exact hnm (neg_injective (hxn.symm.trans hxm))

/-- Integration over whole space by summing the translated samples on the basic cell. -/
theorem lintegral_cells {T : ℝ} (hT : 0 < T) {g : Space → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x : Space, g x) =
      ∫⁻ x in cellAt T 0, ∑' n : Lattice, g (x - latticeVector T n) := by
  have hmap (n : Lattice) :
      (fun x : Space => x + -latticeVector T n) ⁻¹' cellAt T n = cellAt T 0 := by
    ext x
    change (cellIndex T (x - latticeVector T n) = -n) ↔ cellIndex T x = -0
    rw [cellIndex_sub hT.ne']
    simp
  have hone (n : Lattice) : (∫⁻ x in cellAt T n, g x) =
      ∫⁻ x in cellAt T 0, g (x - latticeVector T n) := by
    have hs := (measurePreserving_add_right (volume : Measure Space) (-latticeVector T n)
      ).setLIntegral_comp_preimage (measurableSet_cellAt T n) hg
    rw [hmap n] at hs
    exact hs.symm
  calc
    _ = ∫⁻ x in ⋃ n : Lattice, cellAt T n, g x := by rw [iUnion_cellAt, Measure.restrict_univ]
    _ = ∑' n : Lattice, ∫⁻ x in cellAt T n, g x :=
      lintegral_iUnion (measurableSet_cellAt T) (disjoint_cellAt T) _
    _ = ∑' n : Lattice, ∫⁻ x in cellAt T 0, g (x - latticeVector T n) := tsum_congr hone
    _ = _ := (lintegral_tsum (fun n => (hg.comp (measurable_id.sub measurable_const)).aemeasurable)).symm

theorem ae_squareSummable_samples {T : ℝ} (hT : 0 < T) {f : ScalarField}
    (hf : Measurable f) (hL2 : MemLp f 2) :
    ∀ᵐ x ∂(volume.restrict (cellAt T 0)), Memℓp (samples T f x) 2 := by
  let g : Space → ℝ≥0∞ := fun x => ENNReal.ofReal (‖f x‖ ^ 2)
  have hg : Measurable g := (hf.norm.pow_const 2).ennreal_ofReal
  have hint := (memLp_two_iff_integrable_sq_norm hL2.1).mp hL2
  have hfinite : (∫⁻ x, g x) ≠ ⊤ := by
    change (∫⁻ x, ENNReal.ofReal ((fun y => ‖f y‖ ^ 2) x)) ≠ ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun x => sq_nonneg _))]
    exact ENNReal.ofReal_ne_top
  rw [lintegral_cells hT hg] at hfinite
  have hsample : ∀ᵐ x ∂(volume.restrict (cellAt T 0)),
      (∑' n : Lattice, g (x - latticeVector T n)) < ⊤ :=
    ae_lt_top (Measurable.ennreal_tsum (fun n => hg.comp (measurable_id.sub measurable_const))) hfinite
  filter_upwards [hsample] with x hx
  have hs := ENNReal.summable_toReal hx.ne
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simpa [samples, g, ENNReal.toReal_ofReal (sq_nonneg _), Real.rpow_two] using hs

/-- Define Fourier synthesis from translated samples almost everywhere for square-integrable
fields. Its value on the exceptional set is zero. -/
def floquetL2 (T : ℝ) (f : ScalarField) (x : Space) : BrillouinL2 := by
  classical
  exact if hx : Memℓp (samples T f x) 2 then sampleTransform T f x hx else 0

/-- Whole-space Plancherel, with Lebesgue measure on space and normalized Haar
measure on the three-dimensional Brillouin torus. -/
theorem wholeSpace_parseval {T : ℝ} (hT : 0 < T) {f : ScalarField}
    (hf : Measurable f) (hL2 : MemLp f 2) :
    (∫⁻ x : Space, ENNReal.ofReal (‖f x‖ ^ 2)) =
      ∫⁻ x in cellAt T 0, ENNReal.ofReal (∫ q : BrillouinTorus, ‖floquetL2 T f x q‖ ^ 2) := by
  rw [lintegral_cells hT ((hf.norm.pow_const 2).ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards [ae_squareSummable_samples hT hf hL2] with x hx
  have hs := sampleTransform_parseval T f x hx
  rw [floquetL2, dif_pos hx, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hs.summable]

end LatticeFourier

end Maxwell.Bloch
