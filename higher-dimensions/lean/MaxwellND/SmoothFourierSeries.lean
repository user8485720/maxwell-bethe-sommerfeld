import MaxwellND.CellProfiles
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Smooth periodic representatives of all-order square-summable Fourier arrays. -/

noncomputable section

namespace MaxwellND.Cell

open Filter MeasureTheory
open scoped BigOperators ContDiff Topology

local instance smoothFourierCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance smoothFourierHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance smoothFourierProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n : ℕ} {ι : Type*} [Fintype ι]

private def latticeCast (m : Lattice n) : Physical.X n := fun j => (m j : ℝ)

private theorem latticeCast_injective : Function.Injective (@latticeCast n) := by
  intro m q h
  funext j
  exact Int.cast_inj.mp (congrFun h j)

private def coordinateDecay (z : ℤ) : ℝ := if z = 0 then 1 else ((z : ℝ)^2)⁻¹

private theorem coordinateDecay_nonneg : 0 ≤ coordinateDecay := by
  intro z
  unfold coordinateDecay
  split <;> positivity

private theorem coordinateDecay_summable : Summable coordinateDecay := by
  have h : Summable (fun z : ℤ => 1 / (z:ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  apply (h.add (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable).congr
  intro z
  by_cases hz : z = 0 <;> simp [coordinateDecay, hz, one_div]

private theorem coordinateDecay_product (n : ℕ) :
    Summable (fun m : Fin n → ℤ => ∏ j, coordinateDecay (m j)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    have h := coordinateDecay_summable.mul_of_nonneg ih coordinateDecay_nonneg
      (fun m => Finset.prod_nonneg fun j _ => coordinateDecay_nonneg (m j))
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ℤ)
    apply (h.comp_injective e.symm.injective).congr
    intro m
    rw [Fin.prod_univ_succ]
    all_goals rfl

private theorem latticeNorm_inv_summable (n : ℕ) :
    Summable (fun m : Lattice n => ‖latticeCast m‖⁻¹ ^ (2*(n+1))) := by
  refine (coordinateDecay_product n).of_nonneg_of_le (fun m => by positivity) fun m => ?_
  by_cases hm : m = 0
  · subst m
    have hzero : latticeCast (0 : Lattice n) = 0 := by ext; simp [latticeCast]
    rw [hzero, norm_zero, inv_zero, zero_pow (by omega : 2*(n+1) ≠ 0)]
    exact Finset.prod_nonneg fun j _ => coordinateDecay_nonneg _
  have hsome : ∃ j, m j ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  obtain ⟨j, hj⟩ := hsome
  let R : ℝ := ‖latticeCast m‖
  have hcoord (j : Fin n) : |(m j : ℝ)| ≤ R := by
    simpa only [latticeCast, Real.norm_eq_abs] using norm_le_pi_norm (latticeCast m) j
  have hR : 1 ≤ R := by
    have hI : (1:ℤ) ≤ |m j| := by
      rcases lt_or_gt_of_ne hj with h|h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    exact (show (1:ℝ) ≤ |(m j:ℝ)| by exact_mod_cast hI).trans (hcoord j)
  have hinv := inv_le_one_of_one_le₀ hR
  have hn : 0 ≤ R⁻¹ := inv_nonneg.mpr (by linarith)
  have hterm (i : Fin n) : R⁻¹ ^ 2 ≤ coordinateDecay (m i) := by
    by_cases hi : m i = 0
    · rw [coordinateDecay, if_pos hi]
      exact pow_le_one₀ hn hinv
    · have hne : (m i:ℝ) ≠ 0 := by exact_mod_cast hi
      have hh := inv_anti₀ (abs_pos.mpr hne) (hcoord i)
      have hh' := pow_le_pow_left₀ hn hh 2
      simpa [coordinateDecay, hi, inv_pow, sq_abs] using hh'
  have hout : (∏ _i : Fin n, R⁻¹ ^ 2) ≤ ∏ i, coordinateDecay (m i) :=
    Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => hterm i)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at hout
  exact (pow_le_pow_of_le_one hn hinv (show 2*n ≤ 2*(n+1) by omega)).trans hout

private theorem weighted_lattice_norm_squared_summable (u : Coefficients n ι)
    (hu : ∀ (r : ℕ) (j : Fin n), Summable (fun m : Lattice n => (m j : ℝ) ^ (2*r) * ‖u m‖^2))
    (r : ℕ) :
    Summable (fun m : Lattice n => ‖latticeCast m‖ ^ (2*r) * ‖u m‖^2) := by
  by_cases hn : n = 0
  · subst n
    have hzero (m : Lattice 0) : latticeCast m = 0 := funext fun j => Fin.elim0 j
    cases r with
    | zero => simpa using (lp.hasSum_norm (p := 2) (by norm_num) u).summable
    | succ r =>
      have hr : 2*(r+1) ≠ 0 := by omega
      have he : (fun m : Lattice 0 => ‖latticeCast m‖ ^ (2*(r+1)) * ‖u m‖^2) =
          fun _ => (0:ℝ) := by
        funext m
        rw [hzero m, norm_zero, zero_pow hr, zero_mul]
      exact he ▸ summable_zero
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have hs : Summable (fun m : Lattice n => ∑ j : Fin n, (m j : ℝ)^(2*r)*‖u m‖^2) :=
    summable_sum fun j _ => hu r j
  refine hs.of_nonneg_of_le (fun _ => by positivity) fun m => ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => |(m j : ℝ)|)
    Finset.univ_nonempty
  have hi' : ‖latticeCast m‖ ≤ |(m i : ℝ)| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => by
      simpa only [latticeCast, Real.norm_eq_abs] using hi j (Finset.mem_univ j)
  calc
    _ ≤ |(m i : ℝ)| ^ (2*r) * ‖u m‖^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi' _) (sq_nonneg _)
    _ = (m i : ℝ) ^ (2*r) * ‖u m‖^2 := by rw [pow_mul, sq_abs, ← pow_mul]
    _ ≤ _ := Finset.single_le_sum (f := fun j : Fin n => (m j : ℝ) ^ (2*r) * ‖u m‖^2)
      (fun j _ => mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (sq_nonneg _))
      (Finset.mem_univ i)

private theorem weighted_lattice_norm_summable (u : Coefficients n ι)
    (hu : ∀ (r : ℕ) (j : Fin n), Summable (fun m : Lattice n => (m j : ℝ) ^ (2*r) * ‖u m‖^2))
    (r : ℕ) : Summable (fun m : Lattice n => ‖latticeCast m‖ ^ r * ‖u m‖) := by
  let s := n+1
  have hs := (weighted_lattice_norm_squared_summable u hu (r+s)).add
    (latticeNorm_inv_summable n)
  have hsum : Summable (fun m : Lattice n =>
      ‖latticeCast m‖ ^ (2*(r+s)) * ‖u m‖^2 + ‖latticeCast m‖⁻¹ ^ (2*s) +
        (if m = 0 then ‖u 0‖ else 0)) := hs.add (hasSum_ite_eq 0 ‖u 0‖).summable
  refine hsum.of_nonneg_of_le (fun _ => by positivity) fun m => ?_
  by_cases hm : m = 0
  · subst m
    have hzero : latticeCast (0 : Lattice n) = 0 := by ext; simp [latticeCast]
    have hz : 2*s ≠ 0 := by dsimp [s]; omega
    simp only [hzero, norm_zero, inv_zero, zero_pow hz, add_zero]
    have hpow : (0 : ℝ)^r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hpow (norm_nonneg (u 0))).trans
      (le_add_of_nonneg_left (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 0) _) (sq_nonneg _)))
  · have hne : ‖latticeCast m‖ ≠ 0 := by
      intro hz
      apply hm
      apply latticeCast_injective
      rw [norm_eq_zero.mp hz]
      ext
      simp [latticeCast]
    let A := ‖latticeCast m‖ ^ (r+s) * ‖u m‖
    let B := ‖latticeCast m‖⁻¹ ^ s
    have hAB : ‖latticeCast m‖ ^ r * ‖u m‖ = A * B := by
      dsimp [A, B]
      rw [pow_add, inv_pow]
      field_simp
    have hsquares : A^2 + B^2 =
        ‖latticeCast m‖ ^ (2*(r+s)) * ‖u m‖^2 + ‖latticeCast m‖⁻¹ ^ (2*s) := by
      simp only [A, B, mul_pow, ← pow_mul, Nat.mul_comm (r+s) 2, Nat.mul_comm s 2]
    rw [if_neg hm, add_zero, hAB, ← hsquares]
    nlinarith [sq_nonneg (A-B), mul_nonneg (show 0 ≤ A by positivity) (show 0 ≤ B by positivity)]

private theorem norm_iteratedFDeriv_phase (k : Physical.X n) (r : ℕ) (x : Physical.X n) :
    ‖iteratedFDeriv ℝ r (Floquet.phase k) x‖ ≤ ‖Floquet.exponent k‖^r := by
  let L : ℂ →L[ℝ] (Physical.X n →L[ℝ] ℂ) :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (Floquet.exponent k)).restrictScalars ℝ
  have hL (z : ℂ) : L z = z • Floquet.exponent k := rfl
  have hLn : ‖L‖ ≤ ‖Floquet.exponent k‖ :=
    L.opNorm_le_bound (norm_nonneg _) (fun z => by rw [hL, norm_smul, mul_comm])
  have hD : fderiv ℝ (Floquet.phase k) = L ∘ Floquet.phase k := by
    funext y
    rw [(Floquet.hasFDerivAt_phase k y).fderiv]
    rfl
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← norm_iteratedFDeriv_fderiv, hD, pow_succ']
    have hr : ((r : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    exact (L.norm_iteratedFDeriv_comp_left (Smooth.contDiff_phase k (n := ∞)).contDiffAt hr).trans
      (mul_le_mul hLn ih (norm_nonneg _) (norm_nonneg _))

private theorem norm_exponent_wave (a : ℝ) (m : Lattice n) :
    ‖Floquet.exponent (Smooth.wave a 0 m)‖ ≤ ((n:ℝ)*|a|) * ‖latticeCast m‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [Floquet.exponent_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  calc
    ‖∑ j, Smooth.wave a 0 m j * x j‖ ≤ ∑ j, ‖Smooth.wave a 0 m j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, (|a| * ‖latticeCast m‖) * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [Smooth.wave, Pi.zero_apply, add_zero, norm_mul, norm_mul, Real.norm_eq_abs a, mul_assoc]
      have hm : ‖(m j : ℝ)‖ ≤ ‖latticeCast m‖ := norm_le_pi_norm (latticeCast m) j
      simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul hm (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)) (abs_nonneg a)
    _ = _ := by simp; ring

/-- The periodic plane with integer index (m) on the unit physical cell. -/
def reconstructionPlane (m : Lattice n) (x : Physical.X n) : ℂ :=
  UnitAddTorus.mFourier m (Smooth.cellProjection 1 x)

private theorem reconstructionPlane_phase (m : Lattice n) :
    reconstructionPlane m = Floquet.phase (Smooth.wave (2*Real.pi/1) 0 m) :=
  funext (Smooth.mFourier_cellProjection 1 m)

private theorem reconstructionPlane_periodic (m : Lattice n) :
    Floquet.Periodic 1 (reconstructionPlane m) := by
  rw [reconstructionPlane_phase]
  have hm : Smooth.wave (2*Real.pi/1) 0 m = Physical.planeMomentum 1 m := by
    funext j
    simp [Smooth.wave, Physical.planeMomentum]
  rw [hm]
  exact Physical.plane_periodic one_ne_zero m

private theorem reconstructionPlane_smooth (m : Lattice n) :
    ContDiff ℝ ∞ (reconstructionPlane m) := by
  rw [reconstructionPlane_phase]
  exact Smooth.contDiff_phase _

/-- The absolutely convergent coordinate Fourier series. -/
def smoothFourierSeries (u : Coefficients n ι) (j : ι) (x : Physical.X n) : ℂ :=
  ∑' m : Lattice n, u m j • reconstructionPlane m x

theorem smoothFourierSeries_periodic (u : Coefficients n ι) (j : ι) :
    Floquet.Periodic 1 (smoothFourierSeries u j) := by
  intro a x
  change (∑' m, u m j • reconstructionPlane m (x + Floquet.latticeVector 1 a)) =
    ∑' m, u m j • reconstructionPlane m x
  simp only [fun m => reconstructionPlane_periodic m a x]

theorem smoothFourierSeries_smooth (u : Coefficients n ι)
    (hu : ∀ (r : ℕ) (j : Fin n), Summable (fun m : Lattice n => (m j : ℝ)^(2*r)*‖u m‖^2))
    (j : ι) : ContDiff ℝ ∞ (smoothFourierSeries u j) := by
  let a : ℝ := 2 * Real.pi / 1
  let v (r : ℕ) (m : Lattice n) := ((n:ℝ)*|a|)^r * (‖latticeCast m‖^r * ‖u m‖)
  have hs (r : ℕ) : Summable (v r) := (weighted_lattice_norm_summable u hu r).mul_left _
  unfold smoothFourierSeries
  refine contDiff_tsum (v := v) (fun m => (reconstructionPlane_smooth m).const_smul _) (fun r _ => hs r) ?_
  intro r m x _
  have hcm : ContDiffAt ℝ (r : WithTop ℕ∞) (reconstructionPlane m) x :=
    ((reconstructionPlane_smooth m).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [iteratedFDeriv_const_smul_apply' hcm, norm_smul, reconstructionPlane_phase]
  have hn := norm_iteratedFDeriv_phase (Smooth.wave a 0 m) r x
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_exponent_wave a m) r
  calc
    _ ≤ ‖u m‖ * (((n:ℝ)*|a|) * ‖latticeCast m‖)^r :=
      mul_le_mul (PiLp.norm_apply_le (u m) j) (hn.trans hb) (norm_nonneg _) (norm_nonneg _)
    _ = v r m := by dsimp [v]; rw [mul_pow]; ring

private def scalarModeComponent (u : Coefficients n ι) (j : ι) : Floquet.LatticeL2 n :=
  ⟨fun m => u m j, by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    apply (lp.hasSum_norm (p := 2) (by norm_num) u).summable.of_nonneg_of_le
      (fun _ => sq_nonneg _) fun m => ?_
    simpa using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (u m) j) 2⟩

theorem physicalCoefficients_smoothFourierSeries (u : Coefficients n ι)
    (hu : ∀ (r : ℕ) (j : Fin n), Summable (fun m : Lattice n => (m j : ℝ)^(2*r)*‖u m‖^2)) :
    physicalCoefficients (smoothFourierSeries_periodic u)
      (fun j => (smoothFourierSeries_smooth u hu j).continuous) = u := by
  apply lp.ext
  funext m
  apply PiLp.ext
  intro j
  let f : Lattice n → C(Torus n,ℂ) := fun q => u q j • UnitAddTorus.mFourier q
  have hs₀ : Summable (fun q : Lattice n => ‖u q‖) := by
    simpa using weighted_lattice_norm_summable u hu 0
  have hf : Summable f := Summable.of_norm_bounded hs₀ fun q => by
    dsimp [f]
    rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]
    exact PiLp.norm_apply_le (u q) j
  let g := ∑' q, f q
  have hg : Smooth.descendCell one_ne_zero (smoothFourierSeries_periodic u j)
      (smoothFourierSeries_smooth u hu j).continuous = g := by
    apply ContinuousMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Smooth.cellProjection_surjective (d := n) (show (1:ℝ) ≠ 0 by norm_num) q
    rw [Smooth.descendCell_projection]
    have hmap := (ContinuousMap.evalCLM ℂ (Smooth.cellProjection 1 x)).map_tsum hf
    change g (Smooth.cellProjection 1 x) = ∑' q, f q (Smooth.cellProjection 1 x) at hmap
    rw [hmap]
    rfl
  let ev : C(Torus n,ℂ) →L[ℂ] Floquet.BrillouinL2 n := ContinuousMap.toLp 2 volume ℂ
  have hsum : HasSum (fun q : Lattice n => u q j • UnitAddTorus.mFourierLp 2 q) (ev g) := by
    simpa only [f, map_smul] using ev.hasSum hf.hasSum
  have hfourier : ev g = Floquet.latticeFourier (scalarModeComponent u j) :=
    hsum.unique (Floquet.latticeFourier_series (scalarModeComponent u j))
  rw [physicalCoefficients_apply, Smooth.cellCoefficient, hg]
  have hcoeff := Floquet.latticeFourier_coeff (scalarModeComponent u j) m
  rw [← hfourier] at hcoeff
  refine Eq.trans ?_ hcoeff
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume g] with q hq
  change ev g q = g q at hq
  rw [hq]

/-- Coordinate square moments of all orders suffice for a smooth, genuinely
periodic representative with the exact original Fourier coefficients. -/
theorem exists_smooth_periodic_coefficients (u : Coefficients n ι)
    (hu : ∀ (r : ℕ) (j : Fin n), Summable (fun m : Lattice n => (m j : ℝ)^(2*r)*‖u m‖^2)) :
    ∃ (U : ι → Physical.X n → ℂ) (hp : ∀ j, Floquet.Periodic 1 (U j))
      (hc : ∀ j, ContDiff ℝ ∞ (U j)),
      physicalCoefficients hp (fun j => (hc j).continuous) = u :=
  ⟨smoothFourierSeries u, smoothFourierSeries_periodic u, smoothFourierSeries_smooth u hu,
    physicalCoefficients_smoothFourierSeries u hu⟩

/-- For a smooth periodic representative, classical covariant derivatives
have the exact Fourier coefficients given by the shifted wavevector. -/
theorem physicalCoefficients_covD_apply (k : Physical.X n) {U : ι → Physical.X n → ℂ}
    (hp : ∀ j, Floquet.Periodic 1 (U j)) (hc : ∀ j, ContDiff ℝ 2 (U j))
    (i : Fin n) (m : Lattice n) (j : ι) :
    physicalCoefficients (F := fun l => Floquet.covD k i (U l))
      (fun l => (hp l).covD k i) (fun l => (Smooth.contDiff_covD k i (hc l)).continuous) m j =
      Complex.I * (Cell.wave k m i : ℂ) *
        physicalCoefficients hp (fun l => (hc l).continuous) m j := by
  rw [physicalCoefficients_apply, physicalCoefficients_apply]
  simpa [Smooth.wave, Cell.wave] using Smooth.cellCoefficient_covD one_ne_zero (hp j) (hc j) k i m

/-- A continuous periodic physical representative is determined pointwise by
its Fourier coefficients. -/
theorem physicalCoefficients_injective {U V : ι → Physical.X n → ℂ}
    (hUp : ∀ j, Floquet.Periodic 1 (U j)) (hUc : ∀ j, Continuous (U j))
    (hVp : ∀ j, Floquet.Periodic 1 (V j)) (hVc : ∀ j, Continuous (V j))
    (h : physicalCoefficients hUp hUc = physicalCoefficients hVp hVc) : U = V := by
  have hL := congrArg (cellFourier n ι) h
  simp only [physicalCoefficients, continuousCoefficients, LinearIsometryEquiv.apply_symm_apply] at hL
  have hh := (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ)
    (volume : Measure (Torus n))) hL
  funext j x
  have hv := congrArg (fun f : C(Torus n,EuclideanSpace ℂ ι) =>
    f (Smooth.cellProjection 1 x) j) hh
  simpa only [torusVector, profilesOnCell, ContinuousMap.coe_mk, PiLp.toLp_apply,
    Smooth.descendCell_projection] using hv

end MaxwellND.Cell

#print axioms MaxwellND.Cell.exists_smooth_periodic_coefficients
#print axioms MaxwellND.Cell.physicalCoefficients_covD_apply
