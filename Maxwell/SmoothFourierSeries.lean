import Maxwell.PlaneTests

/-! # Smooth periodic reconstruction from polynomially weighted Fourier modes -/

noncomputable section
namespace Maxwell.Fiber

open Filter MeasureTheory
open scoped ContDiff Topology

local instance smoothFourierMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance smoothFourierProbabilityUnitAddCircle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def latticeCast (n : Lattice) : Bloch.Space := fun i => (n i : ℝ)

private theorem latticeCast_injective : Function.Injective latticeCast := by
  intro n m h
  funext i
  exact Int.cast_inj.mp (congrFun h i)

private theorem latticeNorm_inv_four_summable :
    Summable (fun n : Lattice => ‖latticeCast n‖⁻¹ ^ 4) := by
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ Axis))
  letI : DiscreteTopology L := ZSpan.discreteTopology_pi_basisFun
  have hrank : Module.finrank ℤ L = 3 := by
    rw [ZLattice.rank ℝ L, Module.finrank_fintype_fun_eq_card]
    rfl
  let f (n : Lattice) : L :=
    ⟨latticeCast n, ((Pi.basisFun ℝ Axis).mem_span_iff_repr_mem ℤ _).mpr
      (fun i => ⟨n i, by simp [latticeCast]⟩)⟩
  have hf : Function.Injective f := fun _ _ h => latticeCast_injective (congrArg Subtype.val h)
  have hbound : Module.finrank ℤ L < 4 := by rw [hrank]; decide
  have hs := ZLattice.summable_norm_pow_inv L 4 hbound
  have hc := hs.comp_injective hf
  exact hc

private theorem weighted_lattice_norm_squared_summable (u : CellL2)
    (hu : ∀ (m : ℕ) (j : Axis), Summable (fun n : Lattice => (n j : ℝ) ^ (2 * m) * ‖u n‖ ^ 2))
    (m : ℕ) :
    Summable (fun n : Lattice => ‖latticeCast n‖ ^ (2 * m) * ‖u n‖ ^ 2) := by
  have hs : Summable (fun n : Lattice => ∑ j : Axis, (n j : ℝ) ^ (2 * m) * ‖u n‖ ^ 2) :=
    summable_sum fun j _ => hu m j
  refine hs.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : Axis => |(n i : ℝ)|)
    Finset.univ_nonempty
  have hi' : ‖latticeCast n‖ ≤ |(n i : ℝ)| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => by
      simpa only [latticeCast, Real.norm_eq_abs] using hi j (Finset.mem_univ j)
  calc
    _ ≤ |(n i : ℝ)| ^ (2 * m) * ‖u n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi' _) (sq_nonneg _)
    _ = (n i : ℝ) ^ (2 * m) * ‖u n‖ ^ 2 := by rw [pow_mul, sq_abs, ← pow_mul]
    _ ≤ _ := Finset.single_le_sum (f := fun j : Axis => (n j : ℝ) ^ (2 * m) * ‖u n‖ ^ 2)
      (fun j _ => mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (sq_nonneg _))
      (Finset.mem_univ i)

private theorem weighted_lattice_norm_summable (u : CellL2)
    (hu : ∀ (m : ℕ) (j : Axis), Summable (fun n : Lattice => (n j : ℝ) ^ (2 * m) * ‖u n‖ ^ 2))
    (m : ℕ) :
    Summable (fun n : Lattice => ‖latticeCast n‖ ^ m * ‖u n‖) := by
  have hs := (weighted_lattice_norm_squared_summable u hu (m + 2)).add
    latticeNorm_inv_four_summable
  have hsum : Summable (fun n : Lattice =>
      ‖latticeCast n‖ ^ (2 * (m + 2)) * ‖u n‖ ^ 2 + ‖latticeCast n‖⁻¹ ^ 4 +
        (if n = 0 then ‖u 0‖ else 0)) :=
    hs.add (hasSum_ite_eq 0 ‖u 0‖).summable
  refine hsum.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  by_cases hn : n = 0
  · subst n
    have hzero : latticeCast (0 : Lattice) = 0 := by ext; simp [latticeCast]
    simp only [hzero, norm_zero, inv_zero, zero_pow (by decide : (4 : ℕ) ≠ 0), add_zero]
    have hpow : (0 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hpow (norm_nonneg (u 0))).trans
      (le_add_of_nonneg_left (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 0) _) (sq_nonneg _)))
  · have hne : ‖latticeCast n‖ ≠ 0 := by
      intro hz
      apply hn
      apply latticeCast_injective
      rw [norm_eq_zero.mp hz]
      ext
      simp [latticeCast]
    let A := ‖latticeCast n‖ ^ (m + 2) * ‖u n‖
    let B := ‖latticeCast n‖⁻¹ ^ 2
    have hAB : ‖latticeCast n‖ ^ m * ‖u n‖ = A * B := by
      dsimp [A, B]
      rw [pow_add, inv_pow]
      field_simp
    have hsquares : A ^ 2 + B ^ 2 =
        ‖latticeCast n‖ ^ (2 * (m + 2)) * ‖u n‖ ^ 2 + ‖latticeCast n‖⁻¹ ^ 4 := by
      simp only [A, B, mul_pow, ← pow_mul, Nat.mul_comm (m + 2) 2]
    rw [if_neg hn, add_zero, hAB, ← hsquares]
    nlinarith [sq_nonneg (A - B), mul_nonneg (show 0 ≤ A by positivity) (show 0 ≤ B by positivity)]

private theorem norm_iteratedFDeriv_phase (k : Bloch.Space) (m : ℕ) (x : Bloch.Space) :
    ‖iteratedFDeriv ℝ m (Bloch.phase k) x‖ ≤ ‖Bloch.exponent k‖ ^ m := by
  let L : ℂ →L[ℝ] (Bloch.Space →L[ℝ] ℂ) :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (Bloch.exponent k)).restrictScalars ℝ
  have hL (z : ℂ) : L z = z • Bloch.exponent k := rfl
  have hLn : ‖L‖ ≤ ‖Bloch.exponent k‖ :=
    L.opNorm_le_bound (norm_nonneg _) (fun z => by rw [hL, norm_smul, mul_comm])
  have hD : fderiv ℝ (Bloch.phase k) = L ∘ Bloch.phase k := by
    funext y
    rw [(Bloch.hasFDerivAt_phase k y).fderiv]
    rfl
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    rw [hD, pow_succ']
    have hm : ((m : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
      WithTop.coe_le_coe.mpr le_top
    exact (L.norm_iteratedFDeriv_comp_left (Bloch.contDiff_phase k (n := ∞)).contDiffAt hm).trans
      (mul_le_mul hLn ih (norm_nonneg _) (norm_nonneg _))

private theorem norm_exponent_wave (a : ℝ) (n : Lattice) :
    ‖Bloch.exponent (wave a 0 n)‖ ≤ (3 * |a|) * ‖latticeCast n‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [Bloch.exponent_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  calc
    ‖∑ j, wave a 0 n j * x j‖ ≤ ∑ j, ‖wave a 0 n j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Axis, (|a| * ‖latticeCast n‖) * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [wave, Pi.zero_apply, add_zero, norm_mul, norm_mul, Real.norm_eq_abs a, mul_assoc]
      have hn : ‖(n j : ℝ)‖ ≤ ‖latticeCast n‖ := norm_le_pi_norm (latticeCast n) j
      simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul hn (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)) (abs_nonneg a)
    _ = _ := by simp; ring

private def planeFourierSeries (T : ℝ) (u : CellL2) : Bloch.VectorField :=
  fun i x => ∑' n : Lattice, u n i • planeScalar T n x

private theorem planeFourierSeries_periodic {T : ℝ} (hT : T ≠ 0) (u : CellL2) (i : Axis) :
    Bloch.Periodic T (planeFourierSeries T u i) := by
  intro n x
  unfold planeFourierSeries
  congr 1
  funext m
  rw [planeScalar_periodic hT m n x]

private theorem planeFourierSeries_smooth (T : ℝ) (u : CellL2)
    (hu : ∀ (m : ℕ) (j : Axis), Summable (fun n : Lattice => (n j : ℝ) ^ (2 * m) * ‖u n‖ ^ 2))
    (i : Axis) : ContDiff ℝ ∞ (planeFourierSeries T u i) := by
  let a := 2 * Real.pi / T
  let v (m : ℕ) (n : Lattice) := (3 * |a|) ^ m * (‖latticeCast n‖ ^ m * ‖u n‖)
  have hs (m : ℕ) : Summable (v m) := (weighted_lattice_norm_summable u hu m).mul_left _
  have hplane (n : Lattice) : planeScalar T n = Bloch.phase (wave a 0 n) :=
    funext (planeScalar_eq_phase T n)
  unfold planeFourierSeries
  refine contDiff_tsum (v := v) (fun n => (planeScalar_contDiff T n).const_smul _) (fun m _ => hs m) ?_
  intro m n x _
  let hcont : ContDiff ℝ ∞ (planeScalar T n) := planeScalar_contDiff T n
  have hcm : ContDiffAt ℝ (m : WithTop ℕ∞) (planeScalar T n) x :=
    (hcont.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [iteratedFDeriv_const_smul_apply' hcm, norm_smul, hplane]
  have hn := norm_iteratedFDeriv_phase (wave a 0 n) m x
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_exponent_wave a n) m
  calc
    _ ≤ ‖u n‖ * ((3 * |a|) * ‖latticeCast n‖) ^ m :=
      mul_le_mul (PiLp.norm_apply_le (u n) i) (hn.trans hb) (norm_nonneg _) (norm_nonneg _)
    _ = v m n := by dsimp [v]; rw [mul_pow]; ring

private def scalarModeComponent (u : CellL2) (i : Axis) : Bloch.LatticeL2 :=
  ⟨fun n => u n i, by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    apply (lp.hasSum_norm (p := 2) (by norm_num) u).summable.of_nonneg_of_le
      (fun _ => sq_nonneg _) fun n => ?_
    simpa using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (u n) i) 2⟩

private theorem cellCoefficients_planeFourierSeries {T : ℝ} (hT : T ≠ 0) (u : CellL2)
    (hu : ∀ (m : ℕ) (j : Axis), Summable (fun n : Lattice => (n j : ℝ) ^ (2 * m) * ‖u n‖ ^ 2)) :
    cellCoefficients hT (planeFourierSeries_periodic hT u)
      (fun i => (planeFourierSeries_smooth T u hu i).continuous) = u := by
  apply lp.ext
  funext n
  apply PiLp.ext
  intro i
  let f : Lattice → C(Bloch.BrillouinTorus, ℂ) := fun m => u m i • UnitAddTorus.mFourier m
  have hs₀ : Summable (fun m : Lattice => ‖u m‖) := by
    simpa using weighted_lattice_norm_summable u hu 0
  have hf : Summable f := Summable.of_norm_bounded hs₀ fun m => by
    dsimp [f]
    rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]
    exact PiLp.norm_apply_le (u m) i
  let g := ∑' m, f m
  have hg : descendCell hT (planeFourierSeries_periodic hT u i)
      (planeFourierSeries_smooth T u hu i).continuous = g := by
    apply ContinuousMap.ext
    intro q
    obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
    rw [descendCell_projection]
    have hmap := (ContinuousMap.evalCLM ℂ (cellProjection T x)).map_tsum hf
    change g (cellProjection T x) = ∑' m, f m (cellProjection T x) at hmap
    rw [hmap]
    rfl
  let ev : C(Bloch.BrillouinTorus, ℂ) →L[ℂ] Bloch.BrillouinL2 :=
    ContinuousMap.toLp 2 volume ℂ
  have hsum : HasSum (fun m : Lattice => u m i • UnitAddTorus.mFourierLp 2 m) (ev g) := by
    simpa only [f, map_smul] using ev.hasSum hf.hasSum
  have hfourier : ev g = Bloch.latticeFourier (scalarModeComponent u i) :=
    hsum.unique (Bloch.latticeFourier_series (scalarModeComponent u i))
  change cellCoefficients hT (planeFourierSeries_periodic hT u)
    (fun i => (planeFourierSeries_smooth T u hu i).continuous) n i = u n i
  rw [cellCoefficients_apply, cellCoefficient, hg]
  have hcoeff := Bloch.latticeFourier_coeff (scalarModeComponent u i) n
  rw [← hfourier] at hcoeff
  refine Eq.trans ?_ hcoeff
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume g] with q hq
  change ev g q = g q at hq
  rw [hq]

/-- An electric cell vector with square-summable Fourier moments of all integer
orders is represented by a smooth periodic field with those exact Fourier
coefficients. Moments of the separate lattice coordinates suffice. -/
theorem exists_smooth_periodic_cellCoefficients {T : ℝ} (hT : T ≠ 0) (u : CellL2)
    (hu : ∀ (m : ℕ) (j : Axis), Summable (fun n : Lattice => (n j : ℝ) ^ (2 * m) * ‖u n‖ ^ 2)) :
    ∃ (U : Bloch.VectorField) (hp : ∀ i, Bloch.Periodic T (U i))
      (hc : ∀ i, ContDiff ℝ ∞ (U i)),
      cellCoefficients hT hp (fun i => (hc i).continuous) = u :=
  ⟨planeFourierSeries T u, planeFourierSeries_periodic hT u,
    planeFourierSeries_smooth T u hu, cellCoefficients_planeFourierSeries hT u hu⟩

end Maxwell.Fiber
