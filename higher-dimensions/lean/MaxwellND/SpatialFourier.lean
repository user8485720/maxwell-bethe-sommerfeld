import MaxwellND.BlochSeparation
import MaxwellND.Floquet

/-! Physical-cell descent and Fourier differentiation in finite dimension. -/

noncomputable section
namespace MaxwellND.Smooth

open MeasureTheory Set Filter Topology
open MaxwellND.Floquet
open scoped ContDiff ENNReal Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {d : ℕ}

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def wave (a : ℝ) (k : X d) (m : Fin d → ℤ) : X d := fun j => a * (m j : ℝ) + k j

def energy (q : X d) : ℝ := ∑ j, q j ^ 2

theorem energy_nonneg (q : X d) : 0 ≤ energy q := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem finite_energy_sublevel {a : ℝ} (ha : 0 < a) (k : X d) (R : ℝ) :
    {n : Fin d → ℤ | energy (wave a k n) ≤ R}.Finite := by
  let lo : Fin d → ℤ := fun j => ⌈(-Real.sqrt R - k j) / a⌉
  let hi : Fin d → ℤ := fun j => ⌊(Real.sqrt R - k j) / a⌋
  refine (Set.Finite.pi' (fun j => Set.finite_Icc (lo j) (hi j))).subset ?_
  intro n hn j
  change energy (wave a k n) ≤ R at hn
  have hR := (energy_nonneg (wave a k n)).trans hn
  have hq : (wave a k n j) ^ 2 ≤ R :=
    (Finset.single_le_sum (s := Finset.univ) (f := fun i => (wave a k n i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hn
  have hb := Real.sq_sqrt hR
  have hs := Real.sqrt_nonneg R
  have habs : |wave a k n j| ≤ Real.sqrt R := by
    rw [← sq_le_sq₀ (abs_nonneg _) hs, sq_abs]
    linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  unfold wave at hlo hhi
  exact ⟨Int.ceil_le.mpr ((div_le_iff₀ ha).2 (by linarith)),
    Int.le_floor.mpr ((le_div_iff₀ ha).2 (by linarith))⟩

def lowModes {a : ℝ} (ha : 0 < a) (k : X d) (R : ℝ) : Finset (Fin d → ℤ) :=
  (finite_energy_sublevel ha k R).toFinset

theorem mem_lowModes {a : ℝ} (ha : 0 < a) (k : X d) (R : ℝ) (m : Fin d → ℤ) :
    m ∈ lowModes ha k R ↔ energy (wave a k m) ≤ R := Set.Finite.mem_toFinset _

theorem gauge_injective (k : X d) : Function.Injective (gauge k) := by
  intro f g h
  funext x
  exact mul_left_cancel₀ (phase_ne_zero k x) (congrFun h x)

/-- Coordinate derivatives preserve periodicity, including for the totalized derivative. -/
theorem _root_.MaxwellND.Floquet.Periodic.partialD {T : ℝ} {f : (X d → ℂ)} (hf : Periodic T f) (j : (Fin d)) :
    Periodic T (partialD j f) := by
  intro n x
  change Floquet.partialD j f (x + latticeVector T n) = Floquet.partialD j f x
  have heq : (fun y => f (y + latticeVector T n)) = f := funext (hf n)
  simp only [Floquet.partialD, ← fderiv_comp_add_right (latticeVector T n), heq]

theorem _root_.MaxwellND.Floquet.Periodic.covD {T : ℝ} {f : (X d → ℂ)} (hf : Periodic T f) (k : (X d)) (j : (Fin d)) :
    Periodic T (covD k j f) := by
  intro n x
  change Floquet.covD k j f (x + latticeVector T n) = Floquet.covD k j f x
  have hd : Floquet.partialD j f (x + latticeVector T n) = Floquet.partialD j f x := hf.partialD j n x
  have hp : f (x + latticeVector T n) = f x := hf n x
  simp only [Floquet.covD, hd, hp]

theorem contDiff_phase (k : (X d)) {n : WithTop ℕ∞} : ContDiff ℝ n (phase k) :=
  (exponent k).contDiff.cexp

theorem contDiff_partialD (j : (Fin d)) {f : (X d → ℂ)} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (partialD j f) := by
  exact (hf.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)

theorem contDiff_covD (k : (X d)) (j : (Fin d)) {f : (X d → ℂ)} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (covD k j f) := by
  exact (contDiff_partialD j hf).add (contDiff_const.mul (hf.of_le (by norm_num)))



/-- Fractional physical coordinates on the unit torus for a cell of side length `T`. -/
def cellProjection (T : ℝ) (x : (X d)) : (BrillouinTorus d) :=
  fun i => ((x i / T : ℝ) : UnitAddCircle)

private theorem cellProjection_add (T : ℝ) (x y : (X d)) :
    cellProjection T (x + y) = cellProjection T x + cellProjection T y := by
  funext i
  simp only [cellProjection, Pi.add_apply, add_div, AddCircle.coe_add]

private theorem quotient_cellProjection {T : ℝ} (hT : T ≠ 0) :
    IsQuotientMap (cellProjection (d := d) T) := by
  let q : (X d) → (BrillouinTorus d) := fun x i => (x i : UnitAddCircle)
  have hq : IsOpenQuotientMap q :=
    ⟨fun y => by
      have hx (i : (Fin d)) : ∃ x : ℝ, (x : UnitAddCircle) = y i :=
        QuotientAddGroup.mk_surjective (y i)
      choose x hx using hx
      exact ⟨x, funext hx⟩,
     continuous_pi (fun _ => QuotientAddGroup.continuous_mk.comp (continuous_apply _)),
     IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
       (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)⟩
  let e : (X d) ≃ₜ (X d) := Homeomorph.smulOfNeZero T⁻¹ (inv_ne_zero hT)
  have h : cellProjection T = q ∘ e := by
    funext x i
    change ((x i / T : ℝ) : UnitAddCircle) = ((T⁻¹ * x i : ℝ) : UnitAddCircle)
    rw [div_eq_inv_mul]
  rw [h]
  exact hq.isQuotientMap.comp e.isQuotientMap

theorem cellProjection_surjective {T : ℝ} (hT : T ≠ 0) : Function.Surjective (cellProjection (d := d) T) :=
  (quotient_cellProjection hT).surjective

private theorem periodic_of_projection_eq {T : ℝ} (hT : T ≠ 0) {f : (X d → ℂ)}
    (hf : Periodic T f) {x y : (X d)} (h : cellProjection T x = cellProjection T y) :
    f x = f y := by
  have hsub (i : (Fin d)) : (((y i - x i) / T : ℝ) : UnitAddCircle) = 0 := by
    have hi := congrFun h i
    change ((x i / T : ℝ) : UnitAddCircle) = ((y i / T : ℝ) : UnitAddCircle) at hi
    rw [sub_div, AddCircle.coe_sub, ← hi, sub_self]
  choose n hn using fun i => ((AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp (hsub i))
  have he : x + latticeVector T n = y := by
    funext i
    have hni := hn i
    simp only [zsmul_eq_mul, mul_one] at hni
    rw [eq_div_iff hT] at hni
    simp only [Pi.add_apply, latticeVector]
    linarith [hni]
  exact ((congrArg f he).symm.trans (hf n x)).symm

private def cellRepresentative {T : ℝ} (hT : T ≠ 0) : (BrillouinTorus d) → (X d) :=
  Function.surjInv (quotient_cellProjection hT).surjective

private theorem cellProjection_representative {T : ℝ} (hT : T ≠ 0) (x : (BrillouinTorus d)) :
    cellProjection T (cellRepresentative hT x) = x :=
  Function.rightInverse_surjInv (quotient_cellProjection hT).surjective x

/-- The continuous torus function associated with a continuous periodic scalar. -/
def descendCell {T : ℝ} (hT : T ≠ 0) {f : (X d → ℂ)}
    (hf : Periodic T f) (hc : Continuous f) : C((BrillouinTorus d), ℂ) where
  toFun x := f (cellRepresentative hT x)
  continuous_toFun := (quotient_cellProjection hT).continuous_iff.mpr <|
    hc.congr fun _ => periodic_of_projection_eq hT hf (cellProjection_representative hT _).symm

@[simp] theorem descendCell_projection {T : ℝ} (hT : T ≠ 0) {f : (X d → ℂ)}
    (hf : Periodic T f) (hc : Continuous f) (x : (X d)) :
    descendCell hT hf hc (cellProjection T x) = f x := by
  change f (cellRepresentative hT (cellProjection T x)) = f x
  exact periodic_of_projection_eq hT hf (cellProjection_representative hT _)

/-- The Haar mean of a periodic coordinate derivative vanishes. -/
theorem integral_descendCell_partialD {T : ℝ} (hT : T ≠ 0) {f : (X d → ℂ)}
    (hf : Periodic T f) (hc : ContDiff ℝ 2 f) (j : (Fin d)) :
    ∫ x, descendCell hT (hf.partialD j) (contDiff_partialD j hc).continuous x = 0 := by
  let g := descendCell hT hf hc.continuous
  let g' := descendCell hT (hf.partialD j) (contDiff_partialD j hc).continuous
  let s (t : ℝ) := cellProjection T (t • axisVector j)
  let F (t : ℝ) (x : (BrillouinTorus d)) : ℂ := g (x + s t)
  let D (t : ℝ) (x : (BrillouinTorus d)) : ℂ := g' (x + s t)
  have hF (t : ℝ) : Continuous (F t) := g.continuous.comp (continuous_id.add continuous_const)
  have hD (t : ℝ) : Continuous (D t) := g'.continuous.comp (continuous_id.add continuous_const)
  have hzero : s 0 = 0 := by ext i; simp [s, cellProjection]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn g'.continuous.continuousOn
  have hd (x : (BrillouinTorus d)) (t : ℝ) : HasDerivAt (fun v => F v x) (D t x) t := by
    obtain ⟨y, rfl⟩ := (quotient_cellProjection hT).surjective x
    have heq (v : ℝ) : cellProjection T y + s v = cellProjection T (y + v • axisVector j) :=
      (cellProjection_add _ _ _).symm
    simp only [F, D, heq, g, g', descendCell_projection]
    have ht : HasDerivAt (fun v : ℝ => y + v • axisVector j) (axisVector j) t := by
      simpa only [id_eq, one_smul] using
        (((hasDerivAt_id t).smul_const (axisVector j)).const_add y)
    exact ((hc.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t ht
  have hIntegral := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (BrillouinTorus d))) (F := F) (F' := D) (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun _ => C) univ_mem
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hD 0).aestronglyMeasurable (ae_of_all _ fun x t _ => hC (x + s t) (Set.mem_univ _))
    (integrable_const C) (ae_of_all _ fun x t _ => hd x t)).2
  have hconst : (fun t : ℝ => ∫ x, F t x) = fun _ => ∫ x, g x := by
    funext t
    exact integral_add_right_eq_self (fun x => g x) (s t)
  rw [hconst] at hIntegral
  have hz := hIntegral.unique (hasDerivAt_const (0 : ℝ) (∫ x, g x))
  simpa only [D, hzero, add_zero] using hz

theorem mFourier_cellProjection (T : ℝ) (n : (Lattice d)) (x : (X d)) :
    UnitAddTorus.mFourier n (cellProjection T x) =
      phase (wave (2 * Real.pi / T) 0 n) x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, cellProjection, fourier_coe_apply,
    phase, exponent_apply, wave, Pi.zero_apply, add_zero, ← Complex.exp_sum,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

/-- Fourier coefficient of a continuous periodic scalar on its physical cell. -/
def cellCoefficient {T : ℝ} (hT : T ≠ 0) {f : (X d → ℂ)}
    (hf : Periodic T f) (hc : Continuous f) (n : (Lattice d)) : ℂ :=
  UnitAddTorus.mFourierCoeff (descendCell hT hf hc) n

/-- The Fourier coefficient of a periodic partial derivative is the
corresponding reciprocal wavevector component times `i`. -/
theorem cellCoefficient_partialD {T : ℝ} (hT : T ≠ 0) {f : (X d → ℂ)}
    (hf : Periodic T f) (hc : ContDiff ℝ 2 f) (j : (Fin d)) (n : (Lattice d)) :
    cellCoefficient hT (hf.partialD j) (contDiff_partialD j hc).continuous n =
      (Complex.I * (wave (2 * Real.pi / T) 0 n j : ℂ)) *
        cellCoefficient hT hf hc.continuous n := by
  let p := wave (2 * Real.pi / T) 0 (-n)
  let w := phase p
  have hw (x : (X d)) : w x = UnitAddTorus.mFourier (-n) (cellProjection T x) :=
    (mFourier_cellProjection T (-n) x).symm
  have hperw : Periodic T w := by
    intro m x
    have hlat : cellProjection T (latticeVector T m) = 0 := by
      funext i
      change (((T * (m i : ℝ)) / T : ℝ) : UnitAddCircle) = 0
      rw [mul_div_cancel_left₀ _ hT]
      exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨m i, by simp [zsmul_eq_mul]⟩
    change w (x + latticeVector T m) = w x
    rw [hw, hw, cellProjection_add, hlat, add_zero]
  have hprod : Periodic T (w * f) := fun m x => by simp [Pi.mul_apply, hperw m x, hf m x]
  have hs : ContDiff ℝ 2 (w * f) := (contDiff_phase p).mul hc
  have hder := integral_descendCell_partialD hT hprod hs j
  let a : ℂ := Complex.I * (wave (2 * Real.pi / T) 0 n j : ℂ)
  let g₁ := descendCell hT (hf.partialD j) (contDiff_partialD j hc).continuous
  let g₀ := descendCell hT hf hc.continuous
  let b := UnitAddTorus.mFourier (-n)
  have hfun (q : (BrillouinTorus d)) :
      descendCell hT (hprod.partialD j) (contDiff_partialD j hs).continuous q =
        b q * g₁ q - a * (b q * g₀ q) := by
    obtain ⟨x, rfl⟩ := (quotient_cellProjection hT).surjective q
    simp only [g₁, g₀, b, descendCell_projection]
    rw [← hw]
    have hd := congrFun (partialD_gauge p j (hc.differentiable (by norm_num))) x
    change partialD j (gauge p f) x =
      phase p x * partialD j f x - a * (phase p x * f x)
    rw [hd]
    simp [Floquet.gauge, Floquet.covD, a, p, wave]
    ring
  have hb₀ : Integrable (fun q => b q * g₀ q) := (b.continuous.mul g₀.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hb₁ : Integrable (fun q => b q * g₁ q) := (b.continuous.mul g₁.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  simp only [hfun, integral_sub hb₁ (hb₀.const_mul a), integral_const_mul] at hder
  exact sub_eq_zero.mp hder

/-- The Fourier coefficient of a periodic covariant derivative includes the
physical Bloch wavevector shift. -/
theorem cellCoefficient_covD {T : ℝ} (hT : T ≠ 0) {f : (X d → ℂ)}
    (hf : Periodic T f) (hc : ContDiff ℝ 2 f) (k : (X d)) (j : (Fin d)) (n : (Lattice d)) :
    cellCoefficient hT (hf.covD k j) (contDiff_covD k j hc).continuous n =
      (Complex.I * (wave (2 * Real.pi / T) k n j : ℂ)) *
        cellCoefficient hT hf hc.continuous n := by
  let c : ℂ := Complex.I * (k j : ℂ)
  let g₁ := descendCell hT (hf.partialD j) (contDiff_partialD j hc).continuous
  let g₀ := descendCell hT hf hc.continuous
  let b := UnitAddTorus.mFourier (-n)
  have hg (x : (BrillouinTorus d)) :
      descendCell hT (hf.covD k j) (contDiff_covD k j hc).continuous x =
        g₁ x + c * g₀ x := by
    obtain ⟨y, rfl⟩ := cellProjection_surjective hT x
    simp only [g₁, g₀, descendCell_projection]
    rfl
  have hb₀ : Integrable (fun q => b q * g₀ q) := (b.continuous.mul g₀.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hb₁ : Integrable (fun q => b q * g₁ q) := (b.continuous.mul g₁.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hmul (q : (BrillouinTorus d)) : b q * (g₁ q + c * g₀ q) =
      b q * g₁ q + c * (b q * g₀ q) := by ring
  change (∫ q, b q * descendCell hT (hf.covD k j) (contDiff_covD k j hc).continuous q) = _
  simp only [hg, hmul, integral_add hb₁ (hb₀.const_mul c), integral_const_mul]
  change cellCoefficient hT (hf.partialD j) (contDiff_partialD j hc).continuous n +
    c * cellCoefficient hT hf hc.continuous n = _
  rw [cellCoefficient_partialD hT hf hc j n]
  simp [c, wave]
  ring

end MaxwellND.Smooth
