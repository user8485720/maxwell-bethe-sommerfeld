import Maxwell.HillFiber
import Mathlib.Analysis.PSeries

/-! # Classical realization of the maximal Fourier Hill equation -/

noncomputable section
namespace Maxwell.Hill

open MeasureTheory
open scoped BoundedContinuousFunction Interval ENNReal

private theorem sum_modeSquares (u : FourierL2) :
    Summable (fun n : ℤ => ‖u n‖ ^ 2) := by
  simpa using (lp.hasSum_norm (p := 2) (by norm_num) u).summable

private theorem summable_of_fourierEigen {a k E : ℝ} (ha : 0 < a)
    {W : FourierL2 →L[ℂ] FourierL2} {u : FourierL2} (hu : FourierEigen a k W E u) :
    Summable (fun n => u n) ∧ Summable (fun n : ℤ => (n : ℂ) * u n) := by
  let w : FourierL2 := (E : ℂ) • u - W u
  have hw (n : ℤ) : w n = (modeEnergy a k n : ℂ) * u n := by
    have h := hu n
    change ((0 + modeEnergy a k n : ℝ) : ℂ) * u n + W u n = (E : ℂ) * u n at h
    simp only [zero_add] at h
    change (E : ℂ) * u n - W u n = _
    linear_combination -h
  have ha₂ : 0 < a ^ 2 := pow_pos ha _
  let A := 2 / a^2
  let B := (2 * k^2) / a^2
  have hweighted (n : ℤ) : ‖(n : ℂ)^2 * u n‖ ≤ A * ‖w n‖ + B * ‖u n‖ := by
    have hz : (n : ℝ)^2 ≤ (2 * modeEnergy a k n + 2 * k^2) / a^2 := by
      apply (le_div_iff₀ ha₂).2
      unfold modeEnergy
      nlinarith [sq_nonneg (a*(n:ℝ) + 2*k)]
    have hmode : 0 ≤ modeEnergy a k n := by unfold modeEnergy; positivity
    rw [norm_mul, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmode]
    calc
      (n : ℝ)^2 * ‖u n‖ ≤ ((2 * modeEnergy a k n + 2 * k^2) / a^2) * ‖u n‖ :=
        mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      _ = _ := by dsimp [A, B]; ring
  have hsquare : Summable (fun n : ℤ => ‖(n : ℂ)^2 * u n‖ ^ 2) := by
    have hsum := ((sum_modeSquares w).mul_left (2 * A^2)).add
      ((sum_modeSquares u).mul_left (2 * B^2))
    refine hsum.of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hs := (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (mul_nonneg hA (norm_nonneg _)) (mul_nonneg hB (norm_nonneg _)))).2 (hweighted n)
    dsimp
    nlinarith [sq_nonneg (A * ‖w n‖ - B * ‖u n‖)]
  have hsInv : Summable (fun n : ℤ => ‖(n : ℂ)⁻¹‖ ^ 2) := by
    have h := Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)
    simpa only [norm_inv, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
      inv_pow, sq_abs, one_div] using h
  have hlinNorm : Summable (fun n : ℤ => ‖(n : ℂ) * u n‖) := by
    refine ((hsquare.add hsInv).mul_left (1/2)).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    have hf : (n : ℂ) * u n = (n : ℂ)⁻¹ * ((n : ℂ)^2 * u n) := by
      by_cases hn : n = 0
      · simp [hn]
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      rw [← mul_assoc, pow_two, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
    rw [hf, norm_mul]
    dsimp
    nlinarith [sq_nonneg (‖(n : ℂ)⁻¹‖ - ‖(n : ℂ)^2 * u n‖)]
  refine ⟨Summable.of_norm ?_, Summable.of_norm hlinNorm⟩
  let z (n : ℤ) := if n = 0 then ‖u 0‖ else 0
  have hz : Summable z := summable_of_ne_finset_zero (s := {0}) fun n hn => by
    simp only [Finset.mem_singleton] at hn
    simp [z, hn]
  refine (hlinNorm.add hz).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  by_cases hn : n = 0
  · simp [hn, z]
  have hna : 1 ≤ n.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hn)
  have hnr : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hna
  rw [Nat.cast_natAbs, Int.cast_abs] at hnr
  simp only [z, hn, if_false, add_zero, norm_mul, ← Complex.ofReal_intCast,
    Complex.norm_real, Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnr (norm_nonneg (u n))

section Classical

variable {P : ℝ} [Fact (0 < P)]

set_option maxHeartbeats 500000 in
private theorem synthesize_continuous_coefficients (a : ℤ → ℂ) (ha : Summable (fun n => ‖a n‖)) :
    ∃ (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f P),
      ∀ n, periodicFourier hf hp n = a n := by
  let c : C(AddCircle P, ℂ) := ∑' n : ℤ, a n • fourier n
  have hc : HasSum (fun n : ℤ => a n • (fourier n : C(AddCircle P, ℂ))) c := by
    refine (Summable.of_norm ?_).hasSum
    simpa only [norm_smul, fourier_norm, mul_one] using ha
  have hm1 : Memℓp a 1 := (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).2 (by simpa using ha)
  let u : FourierL2 := ⟨a, hm1.of_exponent_ge (by norm_num)⟩
  let C := ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := P)) ℂ
  have hC : HasSum (fun n : ℤ => a n • (fourierLp 2 n : CircleL2 P)) (C c) := by
    simpa only [C, map_smul] using C.hasSum hc
  have hFourier : HasSum (fun n : ℤ => a n • (fourierLp 2 n : CircleL2 P)) (circleFourier P u) := by
    have h := (fourierBasis (T := P)).hasSum_repr (circleFourier P u)
    simpa only [circleFourier, LinearIsometryEquiv.apply_symm_apply, coe_fourierBasis, u] using h
  have he : C c = circleFourier P u := hC.unique hFourier
  let f (x : ℝ) := c (x : AddCircle P)
  have hf : Continuous f := c.continuous.comp (AddCircle.continuous_mk' P)
  have hp : Function.Periodic f P := by
    intro x
    exact congrArg (fun q : AddCircle P => c q) (AddCircle.coe_add_period P x)
  have hc' : periodicCircle hf hp = c := by
    ext q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
    exact liftIco_periodic_coe hp x
  refine ⟨f, hf, hp, fun n => ?_⟩
  have hu : periodicFourier hf hp = u := by
    unfold periodicFourier
    rw [hc', show C c = _ from he, LinearIsometryEquiv.symm_apply_apply]
  exact congrArg (fun x : FourierL2 => x n) hu

private theorem periodicFourier_sub_const_mul {f g : ℝ → ℂ} (z : ℂ)
    (hf : Continuous f) (hg : Continuous g)
    (hfp : Function.Periodic f P) (hgp : Function.Periodic g P) (n : ℤ) :
    periodicFourier (P := P) (g := fun x => f x - z * g x)
      (hf.sub (continuous_const.mul hg)) (fun x => by simp only [hfp x, hgp x]) n =
      periodicFourier hf hfp n - z * periodicFourier hg hgp n := by
  have he : periodicCircle (P := P) (g := fun x => f x - z * g x)
      (hf.sub (continuous_const.mul hg)) (fun x => by simp only [hfp x, hgp x]) =
      periodicCircle hf hfp - z • periodicCircle hg hgp := by
    ext q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [periodicCircle, ContinuousMap.coe_mk, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, liftIco_periodic_coe hfp, liftIco_periodic_coe hgp]
    exact liftIco_periodic_coe (f := fun x => f x - z * g x)
      (fun x => by simp only [hfp x, hgp x]) x
  simp only [periodicFourier, he, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

private theorem periodicFourier_zero_index {g : ℝ → ℂ} (hg : Continuous g)
    (hp : Function.Periodic g P) :
    periodicFourier hg hp 0 = (1 / P) • ∫ x in 0..P, g x := by
  simp only [periodicFourier_apply, neg_zero, fourier_zero, one_mul]

private theorem periodicFourier_add_const_zero {g : ℝ → ℂ} (hg : Continuous g)
    (hp : Function.Periodic g P) (c : ℂ) :
    periodicFourier (P := P) (g := fun x => g x + c) (hg.add continuous_const)
      (fun x => by simp only [hp x]) 0 = periodicFourier hg hp 0 + c := by
  rw [periodicFourier_zero_index, periodicFourier_zero_index,
    intervalIntegral.integral_add (hg.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_add, smul_smul, one_div,
    inv_mul_cancel₀ (Fact.out : 0 < P).ne', one_smul]

private theorem periodic_eq_of_coefficients {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfp : Function.Periodic f P) (hgp : Function.Periodic g P)
    (h : ∀ n, periodicFourier hf hfp n = periodicFourier hg hgp n) : f = g := by
  have h' : periodicFourier hf hfp = periodicFourier hg hgp := lp.ext (funext h)
  have hlp := (circleFourier P).symm.injective h'
  have he := (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ)
    (AddCircle.haarAddCircle (T := P))) hlp
  funext x
  have hx := congrArg (fun c : C(AddCircle P, ℂ) => c (x : AddCircle P)) he
  simpa only [periodicCircle, ContinuousMap.coe_mk, liftIco_periodic_coe hfp,
    liftIco_periodic_coe hgp] using hx

/-- A continuous periodic function whose Fourier derivative is represented
by a continuous function is differentiable with that classical derivative. -/
theorem hasDerivAt_of_periodicFourier_derivative {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfp : Function.Periodic f P) (hgp : Function.Periodic g P)
    (h : ∀ n, periodicFourier hg hgp n = (Complex.I * (((2 * Real.pi / P) * (n : ℝ) : ℝ) : ℂ)) *
      periodicFourier hf hfp n) :
    ∀ x, HasDerivAt f (g x) x := by
  have hG : (∫ x in 0..P, g x) = 0 := by
    have hh := h 0
    rw [periodicFourier_zero_index] at hh
    have hn : 1 / P ≠ 0 := div_ne_zero one_ne_zero (Fact.out : 0 < P).ne'
    apply smul_right_injective ℂ hn
    simpa using hh
  let F (x : ℝ) := ∫ t in 0..x, g t
  have hFd (x : ℝ) : HasDerivAt F (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hFC : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hFd x).continuousAt)
  have hFp : Function.Periodic F P := by
    intro x
    change (∫ t in 0..x+P, g t) = ∫ t in 0..x, g t
    rw [hgp.intervalIntegral_add_eq_add 0 x (fun a b => hg.intervalIntegrable a b), zero_add, hG, add_zero]
  let c := periodicFourier hf hfp 0 - periodicFourier hFC hFp 0
  let G (x : ℝ) := F x + c
  have hGC : Continuous G := hFC.add continuous_const
  have hGp : Function.Periodic G P := fun x => by simp only [G, hFp x]
  have hGd (x : ℝ) : HasDerivAt G (g x) x := (hFd x).add_const c
  have heq : f = G := periodic_eq_of_coefficients hf hGC hfp hGp (fun n => by
    by_cases hn : n = 0
    · subst n
      rw [show periodicFourier hGC hGp 0 = periodicFourier hFC hFp 0 + c from
        periodicFourier_add_const_zero hFC hFp c]
      dsimp [c]
      abel
    have ht : ∀ x, HasDerivAt G (g x - (Complex.I * ((0 : ℝ) : ℂ)) * G x) x := by
      simpa using hGd
    have hh := periodicFourier_shiftedDerivative 0 hGC hg hGp hgp ht n
    simp only [add_zero] at hh
    rw [h n] at hh
    apply mul_left_cancel₀ _ hh
    refine mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
    have hpos : 0 < 2 * Real.pi / P := by positivity [Fact.out (p := 0 < P)]
    exact mul_ne_zero hpos.ne' (by exact_mod_cast hn))
  intro x
  rw [heq]
  exact hGd x

/-- Realize a concrete Fourier eigenvector by a classical Bloch Hill solution.
Both value and derivative carry the physical momentum phase. -/
theorem classical_of_fourierEigen (k : ℝ) (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (E : ℝ)
    (u : FourierL2) (hu : u ≠ 0)
    (he : FourierEigen (2 * Real.pi / P) k (fourierPotential (descendPotential V hV)) E u) :
    ∃ y : Solution (fun x => V x - E), y.state 0 ≠ 0 ∧
      ∀ x, y.state (x+P) = Complex.exp (((P*k : ℝ) : ℂ)*Complex.I) • y.state x := by
  let a := 2 * Real.pi / P
  let t (n : ℤ) : ℂ := Complex.I * ((a * (n:ℝ) + k : ℝ) : ℂ)
  let z := Complex.I * (k : ℂ)
  have ha : 0 < a := by dsimp [a]; positivity [Fact.out (p := 0 < P)]
  obtain ⟨hs, hs'⟩ := summable_of_fourierEigen ha he
  have hd : Summable (fun n => t n * u n) := by
    apply ((hs'.mul_left (Complex.I * (a : ℂ))).add (hs.mul_left z)).congr
    intro n
    dsimp [t,z]
    push_cast
    ring
  obtain ⟨g, hg, hgp, gcoeff⟩ := synthesize_continuous_coefficients (P := P) (fun n => u n) hs.norm
  obtain ⟨d, hdC, hdp, dcoeff⟩ := synthesize_continuous_coefficients (P := P) (fun n => t n * u n) hd.norm
  have hgu : periodicFourier hg hgp = u := lp.ext (funext gcoeff)
  let p (x : ℝ) := ((V x - E : ℝ) : ℂ) * g x
  have hpC : Continuous p := (Complex.continuous_ofReal.comp (V.continuous.sub continuous_const)).mul hg
  have hpp : Function.Periodic p P := fun x => by simp only [p, hV x, hgp x]
  have pcoeff (n : ℤ) : periodicFourier hpC hpp n = t n * (t n * u n) := by
    have hpot := periodicFourier_potential_minus V hV E hg hgp n
    change periodicFourier hpC hpp n = _ at hpot
    rw [hgu] at hpot
    have hn := he n
    change ((0 + (a * (n:ℝ) + k)^2 : ℝ) : ℂ) * u n +
      fourierPotential (descendPotential V hV) u n = (E : ℂ) * u n at hn
    rw [hpot]
    simp only [zero_add, Complex.ofReal_pow] at hn
    rw [show t n * (t n * u n) = (Complex.I * Complex.I) *
        ((((a * (n:ℝ) + k : ℝ) : ℂ))^2 * u n) by unfold t; ring, Complex.I_mul_I]
    linear_combination hn
  have hgd (x : ℝ) : HasDerivAt g (d x - z * g x) x := by
    apply hasDerivAt_of_periodicFourier_derivative hg (hdC.sub (continuous_const.mul hg)) hgp
      (fun x => by simp only [hgp x, hdp x]) _ x
    intro n
    rw [periodicFourier_sub_const_mul z hdC hg hdp hgp, gcoeff, dcoeff]
    dsimp [t,z,a]
    push_cast
    ring
  have hdd (x : ℝ) : HasDerivAt d (p x - z * d x) x := by
    apply hasDerivAt_of_periodicFourier_derivative hdC (hpC.sub (continuous_const.mul hdC)) hdp
      (fun x => by simp only [hpp x, hdp x]) _ x
    intro n
    rw [periodicFourier_sub_const_mul z hpC hdC hpp hdp, pcoeff, dcoeff]
    dsimp [t,z,a]
    push_cast
    ring
  let y : Solution (fun x => V x - E) :=
    { u := fun x => linePhase k x * g x
      du := fun x => linePhase k x * d x
      hu := fun x => by
        convert (hasDerivAt_linePhase k x).mul (hgd x) using 1
        dsimp [z]
        ring
      hdu := fun x => by
        convert (hasDerivAt_linePhase k x).mul (hdd x) using 1
        dsimp [z,p]
        ring }
  have hphase : linePhase k P = Complex.exp (((P*k : ℝ) : ℂ)*Complex.I) := by
    unfold linePhase
    congr 1
    push_cast
    ring
  refine ⟨y, ?_, fun x => ?_⟩
  · intro hz
    let q (x : ℝ) := V x - E
    have hq : Continuous q := V.continuous.sub continuous_const
    have hqp : Function.Periodic q P := fun x => by simp only [q, hV x]
    obtain ⟨s, hs⟩ := exists_normalized_pair hq (Fact.out : 0 < P) hqp
    have hg₀ (x : ℝ) : g x = 0 := by
      have hstate := congrFun (state_eq_transfer s hs y x) 0
      rw [hz, Matrix.mulVec_zero] at hstate
      change linePhase k x * g x = 0 at hstate
      exact (mul_eq_zero.mp hstate).resolve_left (Complex.exp_ne_zero _)
    apply hu
    apply lp.ext
    funext n
    rw [← gcoeff n, periodicFourier_apply]
    simp only [hg₀, mul_zero, intervalIntegral.integral_zero, smul_zero, lp.coeFn_zero, Pi.zero_apply]
  · funext i
    fin_cases i
    · change linePhase k (x+P) * g (x+P) = Complex.exp (((P*k : ℝ) : ℂ)*Complex.I) *
        (linePhase k x * g x)
      rw [linePhase_add, hgp x, ← hphase]
      ring
    · change linePhase k (x+P) * d (x+P) = Complex.exp (((P*k : ℝ) : ℂ)*Complex.I) *
        (linePhase k x * d x)
      rw [linePhase_add, hdp x, ← hphase]
      ring

/-- The fixed-phase discriminant equation is necessary for a nonzero eigenvector
of the physical Fourier Hill fiber. -/
theorem discriminant_of_fourierEigen (k : ℝ) (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (E : ℝ)
    (u : FourierL2) (hu : u ≠ 0)
    (he : FourierEigen (2 * Real.pi / P) k (fourierPotential (descendPotential V hV)) E u) :
    discriminant (V.continuous.sub continuous_const : Continuous (fun x => V x - E))
      (Fact.out : 0 < P) (fun x => by simp only [hV x]) = 2 * Real.cos (P*k) :=
  (fixed_phase_of_continuous_criterion _ (Fact.out : 0 < P)
    (fun x => by simp only [hV x]) (P*k)).2 (classical_of_fourierEigen k V hV E u hu he)

/-- Exact equivalence between the fixed-phase discriminant equation and the
existence of a nonzero eigenvector of the physical Fourier Hill fiber. -/
theorem discriminant_iff_fourierEigen (k : ℝ) (V : ℝ →ᵇ ℝ) (hV : Function.Periodic V P) (E : ℝ) :
    discriminant (V.continuous.sub continuous_const : Continuous (fun x => V x - E))
      (Fact.out : 0 < P) (fun x => by simp only [hV x]) = 2 * Real.cos (P*k) ↔
    ∃ u : FourierL2, u ≠ 0 ∧ FourierEigen (2 * Real.pi / P) k
      (fourierPotential (descendPotential V hV)) E u :=
  ⟨fourierEigen_of_discriminant k V hV E, fun ⟨u, hu, he⟩ => discriminant_of_fourierEigen k V hV E u hu he⟩

/-- For the concrete shifted resolvent, the discriminant equation also characterizes
the eigenvalue `(E + s)⁻¹` in its bounded compact inverse representation. -/
theorem discriminant_iff_shiftedInverse_eigen (k : ℝ) (V : ℝ →ᵇ ℝ)
    (hV : Function.Periodic V P) (E s : ℝ) (hEs : E + s ≠ 0)
    (R : FourierL2 →L[ℂ] FourierL2)
    (hR : ∀ u f, ShiftedSchrodinger (2 * Real.pi / P) k s
      (fourierPotential (descendPotential V hV)) u f ↔ R f = u) :
    discriminant (V.continuous.sub continuous_const : Continuous (fun x => V x - E))
      (Fact.out : 0 < P) (fun x => by simp only [hV x]) = 2 * Real.cos (P*k) ↔
    ∃ u : FourierL2, u ≠ 0 ∧ R u = (((E + s : ℝ) : ℂ)⁻¹) • u := by
  rw [discriminant_iff_fourierEigen k V hV E]
  simp_rw [fourierEigen_iff_inverse_eigen hR hEs]

end Classical
end Maxwell.Hill
