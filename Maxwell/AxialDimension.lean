import Maxwell.BlochCharacter
import Maxwell.CellCount
import Maxwell.CellFourier

/-! # A finite Fourier cutoff for the smooth scalar Bloch energy space -/

noncomputable section
namespace Maxwell.Separation.Smooth

open MeasureTheory
open scoped ContDiff ENNReal

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

local instance axialDimensionMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance axialDimensionProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance axialDimensionOpenPosMeasureUnitAddCircle :
    (volume : Measure UnitAddCircle).IsOpenPosMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsOpenPosMeasure

local instance axialDimensionOpenPosMeasureTorus :
    (volume : Measure Bloch.BrillouinTorus).IsOpenPosMeasure := by
  change (Measure.pi (fun _ : Bloch.Axis => AddCircle.haarAddCircle)).IsOpenPosMeasure
  infer_instance

private abbrev PhaseSpace (P : ℝ) (k : X) := ↥(blochSpace P (coordinateCharacter P k))

private theorem ungauge_periodic {P : ℝ} {k : X} (u : PhaseSpace P k) :
    Bloch.Periodic P (Bloch.ungauge k u.val.val) :=
  (Bloch.quasiperiodic_gauge_iff P k _).mp (by
    simpa only [Bloch.gauge_ungauge] using mem_blochSpace_coordinateCharacter_iff.mp u.property)

private def torusUngauge {P : ℝ} (hP : P ≠ 0) (k : X) :
    PhaseSpace P k →ₗ[ℝ] C(Bloch.BrillouinTorus, ℂ) where
  toFun u := Fiber.descendCell hP (ungauge_periodic u) (contDiff_ungauge k u.val).continuous
  map_add' u v := by
    ext q
    obtain ⟨x, rfl⟩ := Fiber.cellProjection_surjective hP q
    change Fiber.descendCell hP (ungauge_periodic (u + v)) _ (Fiber.cellProjection P x) =
      Fiber.descendCell hP (ungauge_periodic u) _ (Fiber.cellProjection P x) +
      Fiber.descendCell hP (ungauge_periodic v) _ (Fiber.cellProjection P x)
    simp only [Fiber.descendCell_projection]
    exact add_div _ _ _
  map_smul' r u := by
    ext q
    obtain ⟨x, rfl⟩ := Fiber.cellProjection_surjective hP q
    change Fiber.descendCell hP (ungauge_periodic (r • u)) _ (Fiber.cellProjection P x) =
      (r : ℂ) * Fiber.descendCell hP (ungauge_periodic u) _ (Fiber.cellProjection P x)
    simp only [Fiber.descendCell_projection]
    change ((r : ℂ) * u.val.val x) / Bloch.phase k x =
      (r : ℂ) * (u.val.val x / Bloch.phase k x)
    exact mul_div_assoc _ _ _

private theorem torusUngauge_projection {P : ℝ} (hP : P ≠ 0) (k : X)
    (u : PhaseSpace P k) (x : X) :
    torusUngauge hP k u (Fiber.cellProjection P x) = u.val.val x / Bloch.phase k x :=
  Fiber.descendCell_projection hP (ungauge_periodic u) (contDiff_ungauge k u.val).continuous x

private theorem torusUngauge_injective {P : ℝ} (hP : P ≠ 0) (k : X) :
    Function.Injective (torusUngauge hP k) := by
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have hx := congrArg (fun f : C(Bloch.BrillouinTorus, ℂ) => f (Fiber.cellProjection P x)) h
  simp only [torusUngauge_projection] at hx
  exact (div_left_inj' (Bloch.phase_ne_zero k x)).mp hx

private def torusLp : C(Bloch.BrillouinTorus, ℂ) →L[ℂ] Bloch.BrillouinL2 :=
  ContinuousMap.toLp 2 volume ℂ

private def axialFourier {P : ℝ} (hP : P ≠ 0) (k : X) :
    PhaseSpace P k →ₗ[ℝ] Bloch.LatticeL2 :=
  (Bloch.latticeFourier.symm.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp
    ((torusLp.toLinearMap.restrictScalars ℝ).comp (torusUngauge hP k))

private theorem axialFourier_injective {P : ℝ} (hP : P ≠ 0) (k : X) :
    Function.Injective (axialFourier hP k) :=
  Bloch.latticeFourier.symm.injective.comp
    ((ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ)
      (volume : Measure Bloch.BrillouinTorus)).comp (torusUngauge_injective hP k))

private theorem axialFourier_apply {P : ℝ} (hP : P ≠ 0) (k : X)
    (u : PhaseSpace P k) (n : Bloch.Lattice) :
    axialFourier hP k u n = Fiber.cellCoefficient hP (ungauge_periodic u)
      (contDiff_ungauge k u.val).continuous n := by
  let f := torusUngauge hP k u
  change Bloch.latticeFourier.symm (torusLp f) n = UnitAddTorus.mFourierCoeff f n
  rw [← Bloch.latticeFourier_coeff (Bloch.latticeFourier.symm (torusLp f)) n,
    LinearIsometryEquiv.apply_symm_apply]
  exact UnitAddTorus.mFourierCoeff_toLp f n

private def phasePartial {P : ℝ} {k : X} (i : Axis) (u : PhaseSpace P k) : PhaseSpace P k :=
  ⟨partialDer i u.val, partialDer_mem_blochSpace u.property i⟩

private theorem coefficient_congr {P : ℝ} (hP : P ≠ 0) {f g : Bloch.ScalarField}
    (h : f = g) (hfp : Bloch.Periodic P f) (hgp : Bloch.Periodic P g)
    (hfc : Continuous f) (hgc : Continuous g) (n : Bloch.Lattice) :
    Fiber.cellCoefficient hP hfp hfc n = Fiber.cellCoefficient hP hgp hgc n := by
  subst g
  rfl

private theorem axialFourier_partial {P : ℝ} (hP : P ≠ 0) (k : X)
    (u : PhaseSpace P k) (i : Axis) (n : Bloch.Lattice) :
    axialFourier hP k (phasePartial i u) n =
      (Complex.I * (Fiber.wave (2 * Real.pi / P) k n i : ℂ)) * axialFourier hP k u n := by
  have hs : ContDiff ℝ 2 (Bloch.ungauge k u.val.val) :=
    (contDiff_ungauge k u.val).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [axialFourier_apply, axialFourier_apply]
  exact (coefficient_congr hP (ungauge_partialDer u.val i) _ ((ungauge_periodic u).covD k i) _
      (Bloch.contDiff_covD k i hs).continuous n).trans
    (Fiber.cellCoefficient_covD hP (ungauge_periodic u) hs k i n)

private def kinetic {P : ℝ} {k : X} (u : PhaseSpace P k) : PhaseSpace P k :=
  -∑ i, phasePartial i (phasePartial i u)

private theorem axialFourier_kinetic {P : ℝ} (hP : P ≠ 0) (k : X)
    (u : PhaseSpace P k) (n : Bloch.Lattice) :
    axialFourier hP k (kinetic u) n = (Fiber.energy (Fiber.wave (2 * Real.pi / P) k n) : ℂ) *
      axialFourier hP k u n := by
  classical
  let q := Fiber.wave (2 * Real.pi / P) k n
  let f := axialFourier hP k u n
  have hi (j : Axis) :
      -(axialFourier hP k (phasePartial j (phasePartial j u)) n) = ((q j : ℂ) ^ 2) * f := by
    rw [axialFourier_partial, axialFourier_partial]
    change -((Complex.I * (q j : ℂ)) * ((Complex.I * (q j : ℂ)) * f)) = _
    rw [show (Complex.I * (q j : ℂ)) * ((Complex.I * (q j : ℂ)) * f) =
      (Complex.I * Complex.I) * ((q j : ℂ)^2 * f) by ring, Complex.I_mul_I]
    ring
  have he :
      axialFourier hP k (kinetic u) n =
        ∑ j : Axis, -(axialFourier hP k (phasePartial j (phasePartial j u)) n) := by
    let eval : Bloch.LatticeL2 →ₗ[ℝ] ℂ :=
      { toFun := fun z => z n
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let F := eval.comp (axialFourier hP k)
    change F (kinetic u) = ∑ j : Axis, -F (phasePartial j (phasePartial j u))
    rw [kinetic, map_neg F, map_sum F, Finset.sum_neg_distrib]
  rw [he]
  simp only [hi, ← Finset.sum_mul, Fiber.energy, Complex.ofReal_sum, Complex.ofReal_pow, q, f]

private def evalSmooth (x : X) : A →ₐ[ℝ] ℂ where
  toFun f := f.val x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def axialPotential (V : Vector A) (l : Vector ℝ) (t b : ℝ) (x : X) : ℂ :=
  (b : ℂ) + ∑ i, ((t - l i : ℝ) : ℂ) * (V i).val x

private theorem norm_axialPotential_le (V : Vector A) (l : Vector ℝ) (t b : ℝ)
    (B : Axis → ℝ) (hB : ∀ i x, ‖(V i).val x‖ ≤ B i) (x : X) :
    ‖axialPotential V l t b x‖ ≤ |b| + ∑ i, |t - l i| * B i := by
  unfold axialPotential
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [Complex.norm_real, Real.norm_eq_abs]
  · exact Finset.sum_le_sum fun i _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB i x) (abs_nonneg _)

private theorem kinetic_eq_potential {P : ℝ} {k : X} (V : Vector A) (l : Vector ℝ) (t b : ℝ)
    (u : PhaseSpace P k)
    (hu : u.val ∈ Separation.axialEnergySpace calculus V l t b (blochSpace P (coordinateCharacter P k)))
    (x : X) :
    (kinetic u).val.val x = axialPotential V l t b x * u.val.val x := by
  let ev := evalSmooth x
  have he := congrArg ev (Separation.mem_axialEnergySpace.mp hu).2
  simp only [map_sum, map_smul, axialOperator, map_sub, map_neg, map_mul,
    c, AlgHom.commutes] at he
  have hk : (kinetic u).val.val x = -∑ i, ev (partialDer i (partialDer i u.val)) := by
    change ev ((kinetic u).val) = _
    rfl
  rw [hk, axialPotential, add_mul, Finset.sum_mul]
  change _ = _ + ∑ i, (((t - l i : ℝ) : ℂ) * ev (V i)) * ev u.val
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Algebra.smul_def] at he
  simp only [Complex.ofReal_sub]
  change -∑ i, ev (partialDer i (partialDer i u.val)) -
      ∑ i, (((t : ℂ) - (l i : ℂ)) * ev (V i)) * ev u.val = (b : ℂ) * ev u.val at he
  exact sub_eq_iff_eq_add.mp he

private theorem axialFourier_kinetic_norm_le {P : ℝ} (hP : P ≠ 0) (k : X)
    (V : Vector A) (l : Vector ℝ) (t b : ℝ)
    (B : Axis → ℝ) (hB : ∀ i x, ‖(V i).val x‖ ≤ B i)
    (u : PhaseSpace P k)
    (hu : u.val ∈ Separation.axialEnergySpace calculus V l t b (blochSpace P (coordinateCharacter P k))) :
    ‖axialFourier hP k (kinetic u)‖ ≤
      (|b| + ∑ i, |t - l i| * B i) * ‖axialFourier hP k u‖ := by
  rw [← Bloch.latticeFourier.norm_map (axialFourier hP k (kinetic u)),
    ← Bloch.latticeFourier.norm_map (axialFourier hP k u)]
  change ‖Bloch.latticeFourier (Bloch.latticeFourier.symm (torusLp (torusUngauge hP k (kinetic u))))‖ ≤
    _ * ‖Bloch.latticeFourier (Bloch.latticeFourier.symm (torusLp (torusUngauge hP k u)))‖
  simp only [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (torusUngauge hP k (kinetic u)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (torusUngauge hP k u)] with q hd hf
  change torusLp (torusUngauge hP k (kinetic u)) q = torusUngauge hP k (kinetic u) q at hd
  change torusLp (torusUngauge hP k u) q = torusUngauge hP k u q at hf
  rw [hd, hf]
  obtain ⟨x, rfl⟩ := Fiber.cellProjection_surjective hP q
  rw [torusUngauge_projection, torusUngauge_projection, kinetic_eq_potential V l t b u hu,
    mul_div_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_axialPotential_le V l t b B hB x) (norm_nonneg _)

private theorem axialFourier_low_zero {P : ℝ} (hP : 0 < P) (k : X) (M : ℝ) (hM : 0 ≤ M)
    (u : PhaseSpace P k) (henergy : ‖axialFourier hP.ne' k (kinetic u)‖ ≤ M * ‖axialFourier hP.ne' k u‖)
    (hzero : ∀ n ∈ Fiber.lowModes (by positivity : 0 < 2 * Real.pi / P) k (M + 1),
      axialFourier hP.ne' k u n = 0) : u = 0 := by
  let f := axialFourier hP.ne' k u
  let g := axialFourier hP.ne' k (kinetic u)
  let a := 2 * Real.pi / P
  have ha : 0 < a := by positivity
  have hpoint (n : Bloch.Lattice) : (M + 1)^2 * ‖f n‖ ^ 2 ≤ ‖g n‖ ^ 2 := by
    by_cases hn : n ∈ Fiber.lowModes ha k (M + 1)
    · simp only [show f n = 0 from hzero n hn, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sq_nonneg]
    · have hn' : M + 1 ≤ Fiber.energy (Fiber.wave a k n) :=
        le_of_lt (lt_of_not_ge (by simpa only [Fiber.mem_lowModes] using hn))
      have hg : g n = (Fiber.energy (Fiber.wave a k n) : ℂ) * f n :=
        axialFourier_kinetic hP.ne' k u n
      rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Fiber.energy_nonneg _), mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn' 2) (sq_nonneg _)
  have hn (c : Bloch.LatticeL2) : HasSum (fun n => ‖c n‖ ^ 2) (‖c‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) c
  have hh := hasSum_le hpoint ((hn f).mul_left ((M + 1)^2)) (hn g)
  have hupper : ‖g‖ ^ 2 ≤ M ^ 2 * ‖f‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) henergy 2
  apply axialFourier_injective hP.ne' k
  rw [map_zero]
  by_contra hf
  have hf' : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  have hsq : M ^ 2 < (M + 1) ^ 2 := by nlinarith
  exact not_lt_of_ge (hh.trans hupper) (mul_lt_mul_of_pos_right hsq hf')

/-- The actual smooth scalar energy space with physical Bloch multipliers is
finite dimensional over the reals. Its gauged Fourier coefficients on a finite
ball determine the entire field. -/
theorem finiteDimensional_axialEnergySpace {P : ℝ} (hP : 0 < P) (k : X)
    (V : Vector A) (l : Vector ℝ) (t b : ℝ)
    (B : Axis → ℝ) (hB : ∀ i x, ‖(V i).val x‖ ≤ B i) :
    FiniteDimensional ℝ
      (Separation.axialEnergySpace calculus V l t b (blochSpace P (coordinateCharacter P k))) := by
  let S := Separation.axialEnergySpace calculus V l t b (blochSpace P (coordinateCharacter P k))
  let M := |b| + ∑ i, |t - l i| * B i
  have hM : 0 ≤ M := by
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hB i 0)))
  let D := ↥(Fiber.lowModes (by positivity : 0 < 2 * Real.pi / P) k (M + 1))
  let incl : S →ₗ[ℝ] PhaseSpace P k :=
    Submodule.inclusion (show S ≤ blochSpace P (coordinateCharacter P k) from inf_le_left)
  let restrict : S →ₗ[ℝ] (D → ℂ) :=
    { toFun := fun u n => axialFourier hP.ne' k (incl u) n.val
      map_add' := by intro u v; ext n; simp only [map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := by intro r u; ext n; simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }
  apply FiniteDimensional.of_injective restrict
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.2
  intro u hu
  have hzero (n : Bloch.Lattice) (hn : n ∈ Fiber.lowModes (by positivity : 0 < 2 * Real.pi / P) k (M + 1)) :
      axialFourier hP.ne' k (incl u) n = 0 :=
    congrFun hu (⟨n, hn⟩ : D)
  have hc := axialFourier_low_zero hP k M hM (incl u)
    (axialFourier_kinetic_norm_le hP.ne' k V l t b B hB (incl u) u.property) hzero
  have hu0 : u.val = 0 := congrArg (fun w : PhaseSpace P k => w.val) hc
  exact Subtype.ext hu0

end Maxwell.Separation.Smooth
