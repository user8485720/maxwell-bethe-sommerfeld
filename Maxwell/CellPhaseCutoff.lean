import Maxwell.CellCutoff
import Maxwell.FloquetTests

/-! # Phase reset for compact cell localizations -/

noncomputable section
namespace Maxwell.Fiber

open Set Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction

local instance phaseCutoffMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

set_option maxHeartbeats 1000000

/-- A continuous complex-valued scalar in periodic physical coordinates. -/
structure CellScalar (T : ℝ) where
  val : Bloch.ScalarField
  periodic : Bloch.Periodic T val
  continuous : Continuous val

private def CellScalar.part {T : ℝ} (hT : T ≠ 0) (f : CellScalar T)
    (p : ℂ → ℝ) (hp : Continuous p) (hb : ∀ z, ‖p z‖ ≤ ‖z‖) : Bloch.Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (p ∘ f.val) (hp.comp f.continuous)
    ‖descendCell hT f.periodic f.continuous‖ (fun x =>
      (hb _).trans (by
        simpa only [descendCell_projection] using
          (descendCell hT f.periodic f.continuous).norm_coe_le_norm (cellProjection T x)))

private theorem CellScalar.part_periodic {T : ℝ} (hT : T ≠ 0) (f : CellScalar T)
    (p : ℂ → ℝ) (hp : Continuous p) (hb : ∀ z, ‖p z‖ ≤ ‖z‖) :
    Bloch.Periodic T (fun x => (f.part hT p hp hb x : ℂ)) :=
  fun n x => congrArg (fun z : ℂ => (p z : ℂ)) (f.periodic n x)

/-- Complex multiplication in cell Fourier coordinates. -/
def CellScalar.mulCell {T : ℝ} (hT : T ≠ 0) (f : CellScalar T) : CellL2 →L[ℂ] CellL2 :=
  cellMaterial hT (f.part hT Complex.re Complex.continuous_re Complex.abs_re_le_norm)
    (f.part_periodic hT _ _ _) +
  Complex.I • cellMaterial hT (f.part hT Complex.im Complex.continuous_im Complex.abs_im_le_norm)
    (f.part_periodic hT _ _ _)

theorem CellScalar.mulCell_ae {T : ℝ} (hT : T ≠ 0) (f : CellScalar T) (u : CellL2) :
    ∀ᵐ q ∂volume, cellFourier (f.mulCell hT u) q =
      descendCell hT f.periodic f.continuous q • cellFourier u q := by
  let fr := f.part hT Complex.re Complex.continuous_re Complex.abs_re_le_norm
  let fi := f.part hT Complex.im Complex.continuous_im Complex.abs_im_le_norm
  let hr := f.part_periodic hT Complex.re Complex.continuous_re Complex.abs_re_le_norm
  let hi := f.part_periodic hT Complex.im Complex.continuous_im Complex.abs_im_le_norm
  let R := cellFourier (cellMaterial hT fr hr u)
  let J := cellFourier (cellMaterial hT fi hi u)
  have hlin : cellFourier (f.mulCell hT u) = R + Complex.I • J := by
    simp only [CellScalar.mulCell, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      map_add, map_smul, R, J, fr, fi]
  rw [hlin]
  filter_upwards [Lp.coeFn_add R (Complex.I • J), Lp.coeFn_smul Complex.I J,
    cellMaterial_ae hT fr hr u, cellMaterial_ae hT fi hi u] with q hsum hsm hR hJ
  change (R + Complex.I • J) q = _
  rw [hsum, Pi.add_apply, hsm, Pi.smul_apply, show R q = _ from hR, show J q = _ from hJ,
    smul_smul, ← add_smul]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
  simp only [materialOnTorus_projection, descendCell_projection]
  change (((f.val x).re : ℂ) + Complex.I * ((f.val x).im : ℂ)) • cellFourier u (cellProjection T x) =
    f.val x • cellFourier u (cellProjection T x)
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- Complex cross correction for a prescribed coefficient in each direction. -/
def scalarCutoffError {T : ℝ} (hT : T ≠ 0) (d : Axis → CellScalar T) : CellL2 →L[ℂ] CellL2 :=
  ∑ j, (cellAxisCross j).comp ((d j).mulCell hT)

private theorem phaseCutoff_sum_ae (s : Finset Axis) (f : Axis → CellTorusL2) :
    ∀ᵐ q ∂volume, (∑ i ∈ s, f i) q = ∑ i ∈ s, f i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero Polarization 2 (volume : Measure Bloch.BrillouinTorus))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with q h e
    rw [h, Pi.add_apply, e, Finset.sum_insert hi]

theorem scalarCutoffError_ae {T : ℝ} (hT : T ≠ 0) (d : Axis → CellScalar T) (u : CellL2) :
    ∀ᵐ q ∂volume, cellFourier (scalarCutoffError hT d u) q =
      ∑ j, axisCross j (descendCell hT (d j).periodic (d j).continuous q • cellFourier u q) := by
  let v (j : Axis) := (d j).mulCell hT u
  have hf : cellFourier (scalarCutoffError hT d u) =
      ∑ j, cellFourier (cellAxisCross j (v j)) := by
    simp only [scalarCutoffError, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, v, map_sum]
  rw [hf]
  filter_upwards [phaseCutoff_sum_ae Finset.univ (fun j => cellFourier (cellAxisCross j (v j))),
    ae_all_iff.mpr (fun j => cellAxisCross_ae j (v j)),
    ae_all_iff.mpr (fun j => (d j).mulCell_ae hT u)] with q hsum hcross hmul
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hcross j, show cellFourier (v j) q = _ from hmul j]

private theorem covD_between_mul (χ : Bloch.ScalarField) (d : Axis → Bloch.ScalarField) (k k' : Wave)
    (hχ : Differentiable ℝ χ)
    (hd : ∀ j x, d j x = Bloch.partialD j χ x + (Complex.I * ((k' j - k j : ℝ) : ℂ)) * χ x)
    (j : Axis) {f : Bloch.ScalarField} (hf : Differentiable ℝ f) (x : Bloch.Space) :
    Bloch.covD k' j (χ * f) x = χ x * Bloch.covD k j f x + d j x * f x := by
  rw [hd]
  simp only [Bloch.covD, Bloch.partialD, fderiv_mul (hχ x) (hf x), ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, Pi.mul_apply, smul_eq_mul, Complex.ofReal_sub]
  ring

private theorem covCurl_between_mul
    (χ : Bloch.ScalarField) (d : Axis → Bloch.ScalarField) (k k' : Wave)
    (hχ : Differentiable ℝ χ)
    (hd : ∀ j x, d j x = Bloch.partialD j χ x + (Complex.I * ((k' j - k j : ℝ) : ℂ)) * χ x)
    (F : Bloch.VectorField) (hF : ∀ i, Differentiable ℝ (F i)) (i : Axis) (x : Bloch.Space) :
    Bloch.covCurl k' (fun l => χ * F l) i x = χ x * Bloch.covCurl k F i x +
      (∑ j, axisCross j (d j x • WithLp.toLp 2 (fun l => F l x))) i := by
  classical
  fin_cases i <;>
    simp [Bloch.curlWith, covD_between_mul χ d k k' hχ hd _ (hF _), Fin.sum_univ_three,
      axisCross, curlL, curl, Bloch.axisVector, Pi.single_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring_nf <;> simp [Complex.I_sq] <;> abel

private theorem cellCurl_scalar_mul_smooth {T : ℝ} (hT : T ≠ 0)
    (χ : CellScalar T) (hχ : ContDiff ℝ 2 χ.val) (d : Axis → CellScalar T) (k k' : Wave)
    (hd : ∀ j x, (d j).val x = Bloch.partialD j χ.val x +
      (Complex.I * ((k' j - k j : ℝ) : ℂ)) * χ.val x)
    {F : Bloch.VectorField} (hpF : ∀ i, Bloch.Periodic T (F i)) (hcF : ∀ i, ContDiff ℝ 2 (F i)) :
    CellCurl (2 * Real.pi / T) k'
      (χ.mulCell hT (cellCoefficients hT hpF (fun i => (hcF i).continuous)))
      (χ.mulCell hT (cellCoefficients hT (Bloch.periodic_covCurl hpF k)
        (fun i => (Bloch.contDiff_covCurl k hcF i).continuous)) +
        scalarCutoffError hT d (cellCoefficients hT hpF (fun i => (hcF i).continuous))) := by
  let Fχ : Bloch.VectorField := fun i => χ.val * F i
  have hpχ : ∀ i, Bloch.Periodic T (Fχ i) := fun i n x =>
    congrArg₂ (· * ·) (χ.periodic n x) (hpF i n x)
  have hcχ : ∀ i, ContDiff ℝ 2 (Fχ i) := fun i => hχ.mul (hcF i)
  let u := cellCoefficients hT hpF (fun i => (hcF i).continuous)
  let c := cellCoefficients hT (Bloch.periodic_covCurl hpF k)
    (fun i => (Bloch.contDiff_covCurl k hcF i).continuous)
  let uχ := cellCoefficients hT hpχ (fun i => (hcχ i).continuous)
  let cχ := cellCoefficients hT (Bloch.periodic_covCurl hpχ k')
    (fun i => (Bloch.contDiff_covCurl k' hcχ i).continuous)
  let U := cellVector hT hpF (fun i => (hcF i).continuous)
  have eU : cellFourier u = U := cellFourier.apply_symm_apply U
  have hu : χ.mulCell hT u = uχ := by
    apply cellFourier.injective
    rw [show cellFourier uχ = cellVector hT hpχ (fun i => (hcχ i).continuous)
      from cellFourier.apply_symm_apply _]
    apply Lp.ext
    filter_upwards [χ.mulCell_ae hT u, cellVector_ae hT hpF (fun i => (hcF i).continuous),
      cellVector_ae hT hpχ (fun i => (hcχ i).continuous)] with q h1 h2 h3
    rw [h1, eU, show U q = _ from h2, h3]
    obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, descendCell_projection, smul_eq_mul]
    rfl
  have heq : cχ = χ.mulCell hT c + scalarCutoffError hT d u := by
    apply cellFourier.injective
    rw [map_add]
    let C := cellVector hT (Bloch.periodic_covCurl hpF k)
      (fun i => (Bloch.contDiff_covCurl k hcF i).continuous)
    let D := cellVector hT (Bloch.periodic_covCurl hpχ k')
      (fun i => (Bloch.contDiff_covCurl k' hcχ i).continuous)
    let P := cellFourier (χ.mulCell hT c)
    let Q := cellFourier (scalarCutoffError hT d u)
    have eC : cellFourier c = C := cellFourier.apply_symm_apply C
    have eD : cellFourier cχ = D := cellFourier.apply_symm_apply D
    rw [eD]
    change D = P + Q
    apply Lp.ext
    filter_upwards [Lp.coeFn_add P Q, χ.mulCell_ae hT c, scalarCutoffError_ae hT d u,
      cellVector_ae hT hpF (fun i => (hcF i).continuous),
      cellVector_ae hT (Bloch.periodic_covCurl hpF k) (fun i => (Bloch.contDiff_covCurl k hcF i).continuous),
      cellVector_ae hT (Bloch.periodic_covCurl hpχ k') (fun i => (Bloch.contDiff_covCurl k' hcχ i).continuous)]
      with q hsum hmat herr huq hcq hdq
    rw [hsum, Pi.add_apply, show P q = _ from hmat, show Q q = _ from herr, eU, eC,
      show U q = _ from huq, show C q = _ from hcq, show D q = _ from hdq]
    obtain ⟨x, rfl⟩ := cellProjection_surjective hT q
    apply PiLp.ext
    intro i
    simp only [descendCell_projection, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact covCurl_between_mul χ.val (fun j => (d j).val) k k' (hχ.differentiable (by norm_num))
      hd F (fun j => (hcF j).differentiable (by norm_num)) i x
  change CellCurl _ k' (χ.mulCell hT u) (χ.mulCell hT c + scalarCutoffError hT d u)
  rw [hu, ← heq]
  exact cellCurl_covCurl hT hpχ hcχ k'

/-- Multiplication with its adjusted first derivatives transfers the full
weak curl graph between two Bloch momenta. -/
theorem CellCurl.scalar_mul_between {T : ℝ} (hT : T ≠ 0)
    (χ : CellScalar T) (hχ : ContDiff ℝ 2 χ.val) (d : Axis → CellScalar T) {k k' : Wave}
    (hd : ∀ j x, (d j).val x = Bloch.partialD j χ.val x +
      (Complex.I * ((k' j - k j : ℝ) : ℂ)) * χ.val x)
    {u c : CellL2} (h : CellCurl (2 * Real.pi / T) k u c) :
    CellCurl (2 * Real.pi / T) k' (χ.mulCell hT u) (χ.mulCell hT c + scalarCutoffError hT d u) := by
  apply cellCurl_from_fourierModes (2 * Real.pi / T) k k' _ _ _ h
  intro n v
  classical
  let hpF := planeVector_periodic hT n v
  let hcF (i : Axis) := planeVector_contDiff T n v i (r := 2)
  have hc := cellCurl_covCurl hT hpF hcF k
  have hu : cellCoefficients hT hpF (fun i => (hcF i).continuous) = lp.single 2 n v :=
    cellCoefficients_planeVector hT n v
  rw [hu] at hc
  have he : cellCoefficients hT (Bloch.periodic_covCurl hpF k)
      (fun i => (Bloch.contDiff_covCurl k hcF i).continuous) =
      lp.single 2 n (curl (wave (2 * Real.pi / T) k n) v) := by
    apply lp.ext
    funext m
    by_cases hm : m = n
    · subst m; simpa using (hc n).symm
    · rw [lp.single_apply_ne _ _ _ hm]
      have hh := (hc m).symm
      rw [lp.single_apply_ne _ _ _ hm] at hh
      simpa only [show curl (wave (2 * Real.pi / T) k m) (0 : Polarization) = 0 from
        (curlL _).map_zero] using hh
  simpa only [hu, he] using cellCurl_scalar_mul_smooth hT χ hχ d k k' hd hpF hcF

private theorem phase_zero (x : Bloch.Space) : Bloch.phase 0 x = 1 := by
  simp [Bloch.phase, Bloch.exponent_apply]

/-- The strict geometric interior of one fundamental cube. -/
def openCell (T : ℝ) : Set Bloch.Space :=
  {x | ∀ i : Axis, 0 < x i ∧ x i < T}

/-- A compactly supported scalar, periodized with its physical (k)-phase. -/
def phasePeriodization {T : ℝ} (hT : 0 < T) (k : Wave) (f : Bloch.ScalarField)
    (hf : Continuous f) (hc : HasCompactSupport f) : CellScalar T where
  val := Bloch.floquetSeries T 0 (Bloch.gauge k f)
  periodic := by
    intro n x
    simpa only [phase_zero, one_mul] using
      Bloch.quasiperiodic_floquetSeries T 0 (Bloch.gauge k f) n x
  continuous := (Bloch.contDiff_floquetSeries hT 0
    (contDiff_zero.2 ((Bloch.contDiff_phase (n := 0) k).continuous.mul hf : Continuous (Bloch.gauge k f)))
    (hc.mul_left (f := Bloch.phase k))).continuous

theorem phasePeriodization_smooth {T : ℝ} (hT : 0 < T) (k : Wave) (f : Bloch.ScalarField)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ContDiff ℝ 2 (phasePeriodization hT k f hf.continuous hc).val :=
  Bloch.contDiff_floquetSeries hT 0 ((Bloch.contDiff_phase k).mul hf) (hc.mul_left (f := Bloch.phase k))

/-- The directional correction carries the same phase as the cutoff itself. -/
def phaseDerivative {T : ℝ} (hT : 0 < T) (k : Wave) {f : Bloch.ScalarField}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (j : Axis) : CellScalar T :=
  phasePeriodization hT k (Bloch.partialD j f) (Bloch.contDiff_partialD j hf).continuous
    (hc.fderiv_apply (𝕜 := ℝ) (Bloch.axisVector j))

private theorem phaseDerivative_adjusted {T : ℝ} (hT : 0 < T) (k : Wave) {f : Bloch.ScalarField}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (j : Axis) (x : Bloch.Space) :
    (phaseDerivative hT k hf hc j).val x =
      Bloch.partialD j (phasePeriodization hT k f hf.continuous hc).val x +
        (Complex.I * (((0 : Wave) j - k j : ℝ) : ℂ)) * (phasePeriodization hT k f hf.continuous hc).val x := by
  have hgd : Differentiable ℝ (Bloch.gauge k f) :=
    ((Bloch.contDiff_phase k).mul hf : ContDiff ℝ 2 (Bloch.gauge k f)).differentiable (by norm_num)
  have hg : HasCompactSupport (Bloch.gauge k f) := hc.mul_left (f := Bloch.phase k)
  have hp := congrFun (Bloch.partialD_floquetSeries hT 0 hgd hg j) x
  rw [Bloch.partialD_gauge k j (hf.differentiable (by norm_num))] at hp
  let g := Bloch.gauge k (Bloch.partialD j f)
  let c := Complex.I * (k j : ℂ)
  let u := Bloch.gauge k f
  have hgc : HasCompactSupport g :=
    (hc.fderiv_apply (𝕜 := ℝ) (Bloch.axisVector j)).mul_left (f := Bloch.phase k)
  have he : Bloch.gauge k (Bloch.covD k j f) = g + c • u := by
    funext y
    simp only [g, c, u, Bloch.gauge, Bloch.covD, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsplit : Bloch.floquetSeries T 0 (Bloch.gauge k (Bloch.covD k j f)) x =
      Bloch.floquetSeries T 0 g x + c * Bloch.floquetSeries T 0 u x := by
    rw [he]
    simp only [Bloch.floquetSeries, phase_zero, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← tsum_mul_left]
    have h₁ := Bloch.summable_floquet_test hT 0 x hgc
    have h₂ := Bloch.summable_floquet_test hT 0 x hg
    simp only [phase_zero, one_mul, g, u] at h₁ h₂ ⊢
    apply h₁.tsum_add (h₂.mul_left c)
  change Bloch.floquetSeries T 0 g x =
    Bloch.partialD j (Bloch.floquetSeries T 0 u) x +
      (Complex.I * (((0 : Wave) j - k j : ℝ) : ℂ)) * Bloch.floquetSeries T 0 u x
  rw [hp, hsplit]
  simp only [Pi.zero_apply, zero_sub, Complex.ofReal_neg]
  dsimp only [c, u]
  ring

theorem phaseDerivative_zero_val {T : ℝ} (hT : 0 < T) {f : Bloch.ScalarField}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (j : Axis) :
    (phaseDerivative hT 0 hf hc j).val =
      Bloch.partialD j (phasePeriodization hT 0 f hf.continuous hc).val := by
  funext x
  simpa only [Pi.zero_apply, sub_self, Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    using phaseDerivative_adjusted hT (0 : Wave) hf hc j x

/-- A single compactly supported cutoff, with its phase periodized, moves an
arbitrary weak Bloch curl graph to the periodic fiber. -/
theorem CellCurl.phase_cutoff {T : ℝ} (hT : 0 < T) (k : Wave)
    {f : Bloch.ScalarField} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {u c : CellL2} (h : CellCurl (2 * Real.pi / T) k u c) :
    let M := (phasePeriodization hT k f hf.continuous hc).mulCell hT.ne'
    let R := scalarCutoffError hT.ne' (phaseDerivative hT k hf hc)
    CellCurl (2 * Real.pi / T) 0 (M u) (M c + R u) :=
  h.scalar_mul_between hT.ne' _ (phasePeriodization_smooth hT k f hf hc) _
    (phaseDerivative_adjusted hT k hf hc)

private theorem unique_cell_shift {T : ℝ} (hT : 0 < T) (x : Bloch.Space)
    {n m : Lattice} (hn : x - Bloch.latticeVector T n ∈ openCell T)
    (hm : x - Bloch.latticeVector T m ∈ openCell T) : n = m := by
  funext j
  have hnj : 0 < x j - T * (n j : ℝ) ∧ x j - T * (n j : ℝ) < T := hn j
  have hmj : 0 < x j - T * (m j : ℝ) ∧ x j - T * (m j : ℝ) < T := hm j
  have hq : (-1 : ℝ) < (n j : ℝ) - (m j : ℝ) ∧ (n j : ℝ) - (m j : ℝ) < 1 := by
    constructor
    · apply (mul_lt_mul_iff_left₀ hT).mp
      nlinarith [hnj.2, hmj.1]
    · apply (mul_lt_mul_iff_left₀ hT).mp
      nlinarith [hnj.1, hmj.2]
  have hq' : (-1 : ℤ) < n j - m j ∧ n j - m j < 1 := by exact_mod_cast hq
  omega

/-- All samples of the cutoff and its derivative share the same unit phase
after periodization when the physical cutoff is supported inside one cell. -/
theorem phase_cutoff_factor {T : ℝ} (hT : 0 < T) (k : Wave)
    {f : Bloch.ScalarField} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hInside : tsupport f ⊆ openCell T) (x : Bloch.Space) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      (phasePeriodization hT k f hf.continuous hc).val x =
        ζ * (phasePeriodization hT 0 f hf.continuous hc).val x ∧
      ∀ j, (phaseDerivative hT k hf hc j).val x = ζ * (phaseDerivative hT 0 hf hc j).val x := by
  classical
  let back (n : Lattice) := x - Bloch.latticeVector T n
  have hfzero (n : Lattice) (hn : back n ∉ tsupport f) : f (back n) = 0 :=
    image_eq_zero_of_notMem_tsupport hn
  have hdzero (j : Axis) (n : Lattice) (hn : back n ∉ tsupport f) :
      Bloch.partialD j f (back n) = 0 := by
    rw [Bloch.partialD, fderiv_of_notMem_tsupport ℝ hn, ContinuousLinearMap.zero_apply]
  have hvalue (g : Bloch.ScalarField) (a : Wave) :
      Bloch.floquetSeries T 0 (Bloch.gauge a g) x =
        ∑' n : Lattice, Bloch.phase a (back n) * g (back n) := by
    simp only [Bloch.floquetSeries, phase_zero, one_mul, Bloch.gauge, back]
  by_cases h : ∃ n : Lattice, back n ∈ tsupport f
  · obtain ⟨n, hn⟩ := h
    have hN (m : Lattice) (hm : m ≠ n) : back m ∉ tsupport f := fun hmem =>
      hm (unique_cell_shift hT x (hInside hmem) (hInside hn))
    have hex (a : Wave) (g : Bloch.ScalarField) (hg : ∀ m ≠ n, g (back m) = 0) :
        Bloch.floquetSeries T 0 (Bloch.gauge a g) x = Bloch.phase a (back n) * g (back n) := by
      rw [hvalue]
      exact tsum_eq_single n fun i hi => by rw [hg i hi, mul_zero]
    refine ⟨Bloch.phase k (back n), Bloch.norm_phase k _, ?_, fun j => ?_⟩
    · change Bloch.floquetSeries T 0 (Bloch.gauge k f) x =
        Bloch.phase k (back n) * Bloch.floquetSeries T 0 (Bloch.gauge 0 f) x
      rw [hex k f (fun m hm => hfzero m (hN m hm)), hex 0 f (fun m hm => hfzero m (hN m hm)),
        phase_zero, one_mul]
    · change Bloch.floquetSeries T 0 (Bloch.gauge k (Bloch.partialD j f)) x =
        Bloch.phase k (back n) * Bloch.floquetSeries T 0 (Bloch.gauge 0 (Bloch.partialD j f)) x
      rw [hex k _ (fun m hm => hdzero j m (hN m hm)), hex 0 _ (fun m hm => hdzero j m (hN m hm)),
        phase_zero, one_mul]
  · have hall (a : Wave) (g : Bloch.ScalarField) (hg : ∀ m, g (back m) = 0) :
        Bloch.floquetSeries T 0 (Bloch.gauge a g) x = 0 := by
      simp only [hvalue, hg, mul_zero, tsum_zero]
    refine ⟨1, norm_one, ?_, fun j => ?_⟩
    · change Bloch.floquetSeries T 0 (Bloch.gauge k f) x =
        1 * Bloch.floquetSeries T 0 (Bloch.gauge 0 f) x
      rw [hall k f (fun m => hfzero m (fun hm => h ⟨m, hm⟩)),
        hall 0 f (fun m => hfzero m (fun hm => h ⟨m, hm⟩)), mul_zero]
    · change Bloch.floquetSeries T 0 (Bloch.gauge k (Bloch.partialD j f)) x =
        1 * Bloch.floquetSeries T 0 (Bloch.gauge 0 (Bloch.partialD j f)) x
      rw [hall k _ (fun m => hdzero j m (fun hm => h ⟨m, hm⟩)),
        hall 0 _ (fun m => hdzero j m (fun hm => h ⟨m, hm⟩)), mul_zero]

/-- Phase reset preserves the norm of the sum of the cutoff residual
and the derivative error. -/
theorem norm_phase_cutoff_residual_eq {T : ℝ} (hT : 0 < T) (k : Wave)
    {f : Bloch.ScalarField} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hInside : tsupport f ⊆ openCell T) (u c : CellL2) :
    ‖(phasePeriodization hT k f hf.continuous hc).mulCell hT.ne' c +
      scalarCutoffError hT.ne' (phaseDerivative hT k hf hc) u‖ =
    ‖(phasePeriodization hT 0 f hf.continuous hc).mulCell hT.ne' c +
      scalarCutoffError hT.ne' (phaseDerivative hT 0 hf hc) u‖ := by
  let χ (p : Wave) := phasePeriodization hT p f hf.continuous hc
  let D (p : Wave) := phaseDerivative hT p hf hc
  let X (p : Wave) := cellFourier ((χ p).mulCell hT.ne' c)
  let Y (p : Wave) := cellFourier (scalarCutoffError hT.ne' (D p) u)
  have heq (p : Wave) : cellFourier ((χ p).mulCell hT.ne' c + scalarCutoffError hT.ne' (D p) u) =
      X p + Y p := map_add _ _ _
  rw [← cellFourier.norm_map ((χ k).mulCell hT.ne' c + scalarCutoffError hT.ne' (D k) u),
    ← cellFourier.norm_map ((χ 0).mulCell hT.ne' c + scalarCutoffError hT.ne' (D 0) u), heq, heq]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [cellTorus_norm_sq, cellTorus_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (X k) (Y k), Lp.coeFn_add (X 0) (Y 0),
    (χ k).mulCell_ae hT.ne' c, (χ 0).mulCell_ae hT.ne' c,
    scalarCutoffError_ae hT.ne' (D k) u, scalarCutoffError_ae hT.ne' (D 0) u]
    with q hsumk hsum0 hXk hX0 hYk hY0
  rw [hsumk, hsum0, Pi.add_apply, Pi.add_apply, show X k q = _ from hXk, show X 0 q = _ from hX0,
    show Y k q = _ from hYk, show Y 0 q = _ from hY0]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT.ne' q
  simp only [descendCell_projection]
  obtain ⟨ζ, hζ, hfζ, hdζ⟩ := phase_cutoff_factor hT k hf hc hInside x
  have hχζ : (χ k).val x = ζ * (χ 0).val x := hfζ
  have hDζ (j : Axis) : (D k j).val x = ζ * (D 0 j).val x := hdζ j
  simp only [hχζ, hDζ, mul_smul, map_smul, ← Finset.smul_sum, ← smul_add, norm_smul, hζ, one_mul]

theorem norm_phase_cutoff_field_eq {T : ℝ} (hT : 0 < T) (k : Wave)
    {f : Bloch.ScalarField} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hInside : tsupport f ⊆ openCell T) (u : CellL2) :
    ‖(phasePeriodization hT k f hf.continuous hc).mulCell hT.ne' u‖ =
      ‖(phasePeriodization hT 0 f hf.continuous hc).mulCell hT.ne' u‖ := by
  simpa only [map_zero, add_zero] using norm_phase_cutoff_residual_eq hT k hf hc hInside 0 u

/-- Material matching is unaffected by the phase reset. -/
theorem phase_cutoff_intertwines_materials {T : ℝ} (hT : 0 < T) (k : Wave)
    {f : Bloch.ScalarField} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hInside : tsupport f ⊆ openCell T)
    (A B : CellL2 →L[ℂ] CellL2) (a b : Bloch.BrillouinTorus → ℂ)
    (hA : ∀ u, ∀ᵐ q ∂volume, cellFourier (A u) q = a q • cellFourier u q)
    (hB : ∀ u, ∀ᵐ q ∂volume, cellFourier (B u) q = b q • cellFourier u q)
    (hm : ∀ᵐ q ∂volume,
      (a q - b q) * descendCell hT.ne' (phasePeriodization hT 0 f hf.continuous hc).periodic
        (phasePeriodization hT 0 f hf.continuous hc).continuous q = 0)
    (u : CellL2) :
    (phasePeriodization hT k f hf.continuous hc).mulCell hT.ne' (A u) =
      B ((phasePeriodization hT k f hf.continuous hc).mulCell hT.ne' u) := by
  let χ (p : Wave) := phasePeriodization hT p f hf.continuous hc
  let M := (χ k).mulCell hT.ne'
  apply cellFourier.injective
  apply Lp.ext
  filter_upwards [(χ k).mulCell_ae hT.ne' (A u), hA u, hB (M u), (χ k).mulCell_ae hT.ne' u, hm]
    with q h1 h2 h3 h4 h5
  change cellFourier (M (A u)) q = cellFourier (B (M u)) q
  rw [h1, h2, h3, h4, smul_smul, smul_smul]
  obtain ⟨x, rfl⟩ := cellProjection_surjective hT.ne' q
  simp only [descendCell_projection] at h5 ⊢
  obtain ⟨ζ, _, hζ, _⟩ := phase_cutoff_factor hT k hf hc hInside x
  have heq : (χ k).val x = ζ * (χ 0).val x := hζ
  rw [heq]
  congr 1
  have hh : (a (cellProjection T x) - b (cellProjection T x)) * (χ 0).val x = 0 := h5
  rw [sub_mul, sub_eq_zero] at hh
  linear_combination ζ * hh

/-- The exact phase-reset localization of both weak first-order Maxwell
equations, with material switching on the retained support. -/
theorem phase_cutoff_pair {T : ℝ} (hT : 0 < T) (k : Wave)
    {f : Bloch.ScalarField} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (A B : CellL2 →L[ℂ] CellL2) {z : ℂ}
    (hm : ∀ u, (phasePeriodization hT k f hf.continuous hc).mulCell hT.ne' (A u) =
      B ((phasePeriodization hT k f hf.continuous hc).mulCell hT.ne' u))
    {H E r s : CellL2} (hH : CellCurl (2 * Real.pi / T) k H (A E + r))
    (hE : CellCurl (2 * Real.pi / T) k E (z • H + s)) :
    let M := (phasePeriodization hT k f hf.continuous hc).mulCell hT.ne'
    let R := scalarCutoffError hT.ne' (phaseDerivative hT k hf hc)
    CellCurl (2 * Real.pi / T) 0 (M H) (B (M E) + (M r + R H)) ∧
    CellCurl (2 * Real.pi / T) 0 (M E) (z • M H + (M s + R E)) := by
  have hH' := hH.phase_cutoff hT k hf hc
  have hE' := hE.phase_cutoff hT k hf hc
  constructor
  · simpa only [map_add, hm, add_assoc] using hH'
  · simpa only [map_add, map_smul, add_assoc] using hE'

end Maxwell.Fiber
