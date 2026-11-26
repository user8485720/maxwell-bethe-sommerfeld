import MaxwellND.SpatialFourier

/-! Finite Fourier cutoff on the smooth scalar energy space. -/

noncomputable section
namespace MaxwellND.Smooth

open MeasureTheory Set Filter Topology
open MaxwellND.Floquet
open scoped ContDiff ENNReal Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {d : ℕ}

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


def coordinateCharacter (P : ℝ) (k : (X d)) (i : (Fin d)) : ℂ :=
  phase k (latticeVector P (Pi.single i 1))

theorem latticeVector_axis (P : ℝ) (i : (Fin d)) :
    latticeVector P (Pi.single i 1) = P • dir i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [latticeVector, dir]
  · simp [latticeVector, dir, Pi.single_eq_of_ne h]

theorem coordinateCharacter_eq (P : ℝ) (k : (X d)) (i : (Fin d)) :
    coordinateCharacter P k i = Complex.exp (((P * k i : ℝ) : ℂ) * Complex.I) := by
  rw [coordinateCharacter, latticeVector_axis, phase, map_smul,
    show dir i = axisVector i from rfl, exponent_axisVector]
  congr 1
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

theorem coordinateCharacter_unit (P : ℝ) (k : (X d)) (i : (Fin d)) :
    star (coordinateCharacter P k i) * coordinateCharacter P k i = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    coordinateCharacter, norm_phase]
  norm_num

/-- Periodicity on the coordinate generators is equivalent to periodicity on all lattice
translations, including lattice points with negative coordinates. -/
theorem periodic_of_axis {P : ℝ} {f : (X d) → ℂ}
    (hf : ∀ i, Function.Periodic f (P • dir i)) : Periodic P f := by
  intro m
  change Function.Periodic f (latticeVector P m)
  have hfin (a : Finset (Fin d)) :
      Function.Periodic f (∑ i ∈ a, m i • (P • dir i)) := by
    induction a using Finset.induction_on with
    | empty => simp [Function.Periodic]
    | insert i a hi ih =>
      rw [Finset.sum_insert hi]
      exact (((hf i).zsmul (m i)).add_period ih)
  have he : latticeVector P m = ∑ i : (Fin d), m i • (P • dir i) := by
    funext j
    simp [latticeVector, dir, Finset.sum_apply, Pi.single_apply, zsmul_eq_mul, mul_ite, mul_comm]
  rw [he]
  exact hfin Finset.univ

theorem mem_blochSpace_coordinateCharacter_iff {P : ℝ} {k : (X d)} {g : (A d)} :
    g ∈ blochSpace P (coordinateCharacter P k) ↔ Quasiperiodic P k g.val := by
  constructor
  · intro hg
    rw [← gauge_ungauge k g.val]
    apply (quasiperiodic_gauge_iff P k _).mpr
    apply periodic_of_axis
    intro i x
    simp only [ungauge, hg i, phase_add, coordinateCharacter, latticeVector_axis]
    field_simp
  · intro hg i x
    have h : g.val (x + latticeVector P (Pi.single i 1)) =
        phase k (latticeVector P (Pi.single i 1)) * g.val x := hg (Pi.single i 1) x
    simpa only [coordinateCharacter, latticeVector_axis] using h

theorem contDiff_ungauge (k : (X d)) (g : (A d)) : ContDiff ℝ ∞ (ungauge k g.val) := by
  simpa only [ungauge, div_eq_mul_inv] using
    (smooth g).mul ((contDiff_phase k).inv (phase_ne_zero k))

theorem ungauge_partialDer {k : (X d)} (g : (A d)) (i : (Fin d)) :
    ungauge k (partialDer i g).val = covD k i (ungauge k g.val) := by
  apply (gauge_injective k)
  rw [gauge_ungauge, ← partialD_gauge k i ((contDiff_ungauge k g).differentiable (by simp)),
    gauge_ungauge]
  rfl



local instance axialDimensionOpenPosMeasureUnitAddCircle :
    (volume : Measure UnitAddCircle).IsOpenPosMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsOpenPosMeasure

local instance axialDimensionOpenPosMeasureTorus :
    (volume : Measure (BrillouinTorus d)).IsOpenPosMeasure := by
  change (Measure.pi (fun _ : (Fin d) => AddCircle.haarAddCircle)).IsOpenPosMeasure
  infer_instance

abbrev PhaseSpace (P : ℝ) (k : (X d)) := ↥(blochSpace P (coordinateCharacter P k))

private theorem ungauge_periodic {P : ℝ} {k : (X d)} (u : PhaseSpace P k) :
    Periodic P (ungauge k u.val.val) :=
  (quasiperiodic_gauge_iff P k _).mp (by
    simpa only [gauge_ungauge] using mem_blochSpace_coordinateCharacter_iff.mp u.property)

def torusUngauge {P : ℝ} (hP : P ≠ 0) (k : (X d)) :
    PhaseSpace P k →ₗ[ℝ] C((BrillouinTorus d), ℂ) where
  toFun u := descendCell hP (ungauge_periodic u) (contDiff_ungauge k u.val).continuous
  map_add' u v := by
    ext q
    obtain ⟨x, rfl⟩ := cellProjection_surjective hP q
    change descendCell hP (ungauge_periodic (u + v)) _ (cellProjection P x) =
      descendCell hP (ungauge_periodic u) _ (cellProjection P x) +
      descendCell hP (ungauge_periodic v) _ (cellProjection P x)
    simp only [descendCell_projection]
    exact add_div _ _ _
  map_smul' r u := by
    ext q
    obtain ⟨x, rfl⟩ := cellProjection_surjective hP q
    change descendCell hP (ungauge_periodic (r • u)) _ (cellProjection P x) =
      (r : ℂ) * descendCell hP (ungauge_periodic u) _ (cellProjection P x)
    simp only [descendCell_projection]
    change ((r : ℂ) * u.val.val x) / phase k x =
      (r : ℂ) * (u.val.val x / phase k x)
    exact mul_div_assoc _ _ _

theorem torusUngauge_projection {P : ℝ} (hP : P ≠ 0) (k : (X d))
    (u : PhaseSpace P k) (x : (X d)) :
    torusUngauge hP k u (cellProjection P x) = u.val.val x / phase k x :=
  descendCell_projection hP (ungauge_periodic u) (contDiff_ungauge k u.val).continuous x

private theorem torusUngauge_injective {P : ℝ} (hP : P ≠ 0) (k : (X d)) :
    Function.Injective (torusUngauge hP k) := by
  intro u v h
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have hx := congrArg (fun f : C((BrillouinTorus d), ℂ) => f (cellProjection P x)) h
  simp only [torusUngauge_projection] at hx
  exact (div_left_inj' (phase_ne_zero k x)).mp hx

def torusLp : C((BrillouinTorus d), ℂ) →L[ℂ] (BrillouinL2 d) :=
  ContinuousMap.toLp 2 volume ℂ

def axialFourier {P : ℝ} (hP : P ≠ 0) (k : (X d)) :
    PhaseSpace P k →ₗ[ℝ] (LatticeL2 d) :=
  (latticeFourier.symm.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp
    ((torusLp.toLinearMap.restrictScalars ℝ).comp (torusUngauge hP k))

theorem axialFourier_injective {P : ℝ} (hP : P ≠ 0) (k : (X d)) :
    Function.Injective (axialFourier hP k) :=
  latticeFourier.symm.injective.comp
    ((ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ)
      (volume : Measure (BrillouinTorus d))).comp (torusUngauge_injective hP k))

private theorem axialFourier_apply {P : ℝ} (hP : P ≠ 0) (k : (X d))
    (u : PhaseSpace P k) (n : (Lattice d)) :
    axialFourier hP k u n = cellCoefficient hP (ungauge_periodic u)
      (contDiff_ungauge k u.val).continuous n := by
  let f := torusUngauge hP k u
  change latticeFourier.symm (torusLp f) n = UnitAddTorus.mFourierCoeff f n
  rw [← latticeFourier_coeff (latticeFourier.symm (torusLp f)) n,
    LinearIsometryEquiv.apply_symm_apply]
  exact UnitAddTorus.mFourierCoeff_toLp f n

def phasePartial {P : ℝ} {k : (X d)} (i : (Fin d)) (u : PhaseSpace P k) : PhaseSpace P k :=
  ⟨partialDer i u.val, partialDer_mem_blochSpace u.property i⟩

private theorem coefficient_congr {P : ℝ} (hP : P ≠ 0) {f g : (X d → ℂ)}
    (h : f = g) (hfp : Periodic P f) (hgp : Periodic P g)
    (hfc : Continuous f) (hgc : Continuous g) (n : (Lattice d)) :
    cellCoefficient hP hfp hfc n = cellCoefficient hP hgp hgc n := by
  subst g
  rfl

theorem axialFourier_partial {P : ℝ} (hP : P ≠ 0) (k : (X d))
    (u : PhaseSpace P k) (i : (Fin d)) (n : (Lattice d)) :
    axialFourier hP k (phasePartial i u) n =
      (Complex.I * (wave (2 * Real.pi / P) k n i : ℂ)) * axialFourier hP k u n := by
  have hs : ContDiff ℝ 2 (ungauge k u.val.val) :=
    (contDiff_ungauge k u.val).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [axialFourier_apply, axialFourier_apply]
  exact (coefficient_congr hP (ungauge_partialDer u.val i) _ ((ungauge_periodic u).covD k i) _
      (contDiff_covD k i hs).continuous n).trans
    (cellCoefficient_covD hP (ungauge_periodic u) hs k i n)

private def kinetic {P : ℝ} {k : (X d)} (u : PhaseSpace P k) : PhaseSpace P k :=
  -∑ i, phasePartial i (phasePartial i u)

private theorem axialFourier_kinetic {P : ℝ} (hP : P ≠ 0) (k : (X d))
    (u : PhaseSpace P k) (n : (Lattice d)) :
    axialFourier hP k (kinetic u) n = (energy (wave (2 * Real.pi / P) k n) : ℂ) *
      axialFourier hP k u n := by
  classical
  let q := wave (2 * Real.pi / P) k n
  let f := axialFourier hP k u n
  have hi (j : (Fin d)) :
      -(axialFourier hP k (phasePartial j (phasePartial j u)) n) = ((q j : ℂ) ^ 2) * f := by
    rw [axialFourier_partial, axialFourier_partial]
    change -((Complex.I * (q j : ℂ)) * ((Complex.I * (q j : ℂ)) * f)) = _
    rw [show (Complex.I * (q j : ℂ)) * ((Complex.I * (q j : ℂ)) * f) =
      (Complex.I * Complex.I) * ((q j : ℂ)^2 * f) by ring, Complex.I_mul_I]
    ring
  have he :
      axialFourier hP k (kinetic u) n =
        ∑ j : (Fin d), -(axialFourier hP k (phasePartial j (phasePartial j u)) n) := by
    let eval : (LatticeL2 d) →ₗ[ℝ] ℂ :=
      { toFun := fun z => z n
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let F := eval.comp (axialFourier hP k)
    change F (kinetic u) = ∑ j : (Fin d), -F (phasePartial j (phasePartial j u))
    rw [kinetic, map_neg F, map_sum F, Finset.sum_neg_distrib]
  rw [he]
  simp only [hi, ← Finset.sum_mul, energy, Complex.ofReal_sum, Complex.ofReal_pow, q, f]

private def evalSmooth (x : (X d)) : (A d) →ₐ[ℝ] ℂ where
  toFun f := f.val x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def axialPotential (V : Vector d (A d)) (l : Vector d ℝ) (t b : ℝ) (x : (X d)) : ℂ :=
  (b : ℂ) + ∑ i, ((t - l i : ℝ) : ℂ) * (V i).val x

private theorem norm_axialPotential_le (V : Vector d (A d)) (l : Vector d ℝ) (t b : ℝ)
    (B : (Fin d) → ℝ) (hB : ∀ i x, ‖(V i).val x‖ ≤ B i) (x : (X d)) :
    ‖axialPotential V l t b x‖ ≤ |b| + ∑ i, |t - l i| * B i := by
  unfold axialPotential
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [Complex.norm_real, Real.norm_eq_abs]
  · exact Finset.sum_le_sum fun i _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB i x) (abs_nonneg _)

private theorem kinetic_eq_potential {P : ℝ} {k : (X d)} (V : Vector d (A d)) (l : Vector d ℝ) (t b : ℝ)
    (u : PhaseSpace P k)
    (hu : (∑ i, axialOperator (calculus d) V l t i u.val) = c b * u.val)
    (x : (X d)) :
    (kinetic u).val.val x = axialPotential V l t b x * u.val.val x := by
  let ev := evalSmooth x
  have he := congrArg ev hu
  simp only [map_sum, axialOperator, map_sub, map_neg, map_mul,
    c, AlgHom.commutes] at he
  have hk : (kinetic u).val.val x = -∑ i, ev (partialDer i (partialDer i u.val)) := by
    let J : PhaseSpace P k →ₗ[ℝ] A d := (blochSpace P (coordinateCharacter P k)).subtype
    let E : PhaseSpace P k →ₗ[ℝ] ℂ := ev.toLinearMap.comp J
    change E (kinetic u) = _
    calc
      _ = -∑ i, E (phasePartial i (phasePartial i u)) := by rw [kinetic, map_neg E, map_sum E]
      _ = _ := rfl
  rw [hk, axialPotential, add_mul, Finset.sum_mul]
  change _ = _ + ∑ i, (((t - l i : ℝ) : ℂ) * ev (V i)) * ev u.val
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at he
  simp only [Complex.ofReal_sub]
  change -∑ i, ev (partialDer i (partialDer i u.val)) -
      ∑ i, (((t : ℂ) - (l i : ℂ)) * ev (V i)) * ev u.val = (b : ℂ) * ev u.val at he
  exact sub_eq_iff_eq_add.mp he

private theorem axialFourier_kinetic_norm_le {P : ℝ} (hP : P ≠ 0) (k : (X d))
    (V : Vector d (A d)) (l : Vector d ℝ) (t b : ℝ)
    (B : (Fin d) → ℝ) (hB : ∀ i x, ‖(V i).val x‖ ≤ B i)
    (u : PhaseSpace P k)
    (hu : (∑ i, axialOperator (calculus d) V l t i u.val) = c b * u.val) :
    ‖axialFourier hP k (kinetic u)‖ ≤
      (|b| + ∑ i, |t - l i| * B i) * ‖axialFourier hP k u‖ := by
  rw [← latticeFourier.norm_map (axialFourier hP k (kinetic u)),
    ← latticeFourier.norm_map (axialFourier hP k u)]
  change ‖latticeFourier (latticeFourier.symm (torusLp (torusUngauge hP k (kinetic u))))‖ ≤
    _ * ‖latticeFourier (latticeFourier.symm (torusLp (torusUngauge hP k u)))‖
  simp only [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (torusUngauge hP k (kinetic u)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (torusUngauge hP k u)] with q hd hf
  change torusLp (torusUngauge hP k (kinetic u)) q = torusUngauge hP k (kinetic u) q at hd
  change torusLp (torusUngauge hP k u) q = torusUngauge hP k u q at hf
  rw [hd, hf]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hP q
  rw [torusUngauge_projection, torusUngauge_projection, kinetic_eq_potential V l t b u hu,
    mul_div_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_axialPotential_le V l t b B hB x) (norm_nonneg _)

private theorem axialFourier_low_zero {P : ℝ} (hP : 0 < P) (k : (X d)) (M : ℝ) (hM : 0 ≤ M)
    (u : PhaseSpace P k) (henergy : ‖axialFourier hP.ne' k (kinetic u)‖ ≤ M * ‖axialFourier hP.ne' k u‖)
    (hzero : ∀ n ∈ lowModes (by positivity : 0 < 2 * Real.pi / P) k (M + 1),
      axialFourier hP.ne' k u n = 0) : u = 0 := by
  let f := axialFourier hP.ne' k u
  let g := axialFourier hP.ne' k (kinetic u)
  let a := 2 * Real.pi / P
  have ha : 0 < a := by positivity
  have hpoint (n : (Lattice d)) : (M + 1)^2 * ‖f n‖ ^ 2 ≤ ‖g n‖ ^ 2 := by
    by_cases hn : n ∈ lowModes ha k (M + 1)
    · simp only [show f n = 0 from hzero n hn, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sq_nonneg]
    · have hn' : M + 1 ≤ energy (wave a k n) :=
        le_of_lt (lt_of_not_ge (by simpa only [mem_lowModes] using hn))
      have hg : g n = (energy (wave a k n) : ℂ) * f n :=
        axialFourier_kinetic hP.ne' k u n
      rw [hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (energy_nonneg _), mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn' 2) (sq_nonneg _)
  have hn (c : (LatticeL2 d)) : HasSum (fun n => ‖c n‖ ^ 2) (‖c‖ ^ 2) := by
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
theorem finiteDimensional_of_axial_equation {P : ℝ} (hP : 0 < P) (k : (X d))
    (V : Vector d (A d)) (l : Vector d ℝ) (t b : ℝ)
    (B : (Fin d) → ℝ) (hB : ∀ i x, ‖(V i).val x‖ ≤ B i)
    (S : Submodule ℝ (A d)) (hS : S ≤ blochSpace P (coordinateCharacter P k))
    (heq : ∀ u ∈ S, (∑ i, axialOperator (calculus d) V l t i u) = c b * u) :
    FiniteDimensional ℝ S := by
  let M := |b| + ∑ i, |t - l i| * B i
  have hM : 0 ≤ M := by
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hB i 0)))
  let D := ↥(lowModes (by positivity : 0 < 2 * Real.pi / P) k (M + 1))
  let incl : S →ₗ[ℝ] PhaseSpace P k :=
    Submodule.inclusion hS
  let restrict : S →ₗ[ℝ] (D → ℂ) :=
    { toFun := fun u n => axialFourier hP.ne' k (incl u) n.val
      map_add' := by intro u v; ext n; simp only [map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := by intro r u; ext n; simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }
  letI : Fintype D := by
    change Fintype ↥(lowModes (by positivity : 0 < 2 * Real.pi / P) k (M + 1))
    infer_instance
  refine FiniteDimensional.of_injective restrict ?_
  intro u v huv
  apply sub_eq_zero.mp
  let w := u-v
  change w = 0
  have hw : restrict w = 0 := by
    change restrict (u-v) = 0
    rw [map_sub restrict, huv, sub_self]
  have hzero (n : Lattice d) (hn : n ∈ lowModes (by positivity : 0 < 2 * Real.pi / P) k (M + 1)) :
      axialFourier hP.ne' k (incl w) n = 0 :=
    congrFun hw (⟨n, hn⟩ : D)
  have hc := axialFourier_low_zero hP k M hM (incl w)
    (axialFourier_kinetic_norm_le hP.ne' k V l t b B hB (incl w) (heq w.val w.property)) hzero
  have hw0 : w.val = 0 := congrArg (fun y : PhaseSpace P k => y.val) hc
  exact Subtype.ext hw0



end MaxwellND.Smooth
