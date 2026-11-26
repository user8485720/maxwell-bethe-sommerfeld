import Maxwell.ElectricRegularity
import Mathlib.Analysis.Normed.Group.Tannery

/-! # First electric derivatives and inhomogeneous cell regularity -/

noncomputable section
namespace Maxwell.Fiber

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal

/-- Fourier symbol of a derivative in a fractional cell coordinate. -/
def cellDerivativeSymbol (j : Axis) (n : Lattice) : ℂ :=
  (2 * Real.pi * (n j : ℝ) : ℝ) * Complex.I

private theorem norm_cellDerivativeSymbol (j : Axis) (n : Lattice) :
    ‖cellDerivativeSymbol j n‖ = (2 * Real.pi) * |(n j : ℝ)| := by
  simp [cellDerivativeSymbol, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le,
    mul_assoc]

private theorem derivative_mode_norm_sq (j : Axis) (n : Lattice) (v : Polarization) :
    ‖cellDerivativeSymbol j n • v‖ ^ 2 =
      (2 * Real.pi)^2 * ((n j : ℝ)^2 * ‖v‖^2) := by
  rw [norm_smul, norm_cellDerivativeSymbol, mul_pow, mul_pow, sq_abs, mul_assoc]

private theorem squaredModeSum (u : CellL2) :
    HasSum (fun n => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) u

/-- The actual square-integrable derivative, built from the Fourier coefficients. -/
def cellDerivative {u : CellL2} (hu : CellH1 u) (j : Axis) : CellL2 :=
  ⟨fun n => cellDerivativeSymbol j n • u n,
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2 <| by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, derivative_mode_norm_sq] using
        (hu j).mul_left ((2 * Real.pi)^2)⟩

@[simp] theorem cellDerivative_apply {u : CellL2} (hu : CellH1 u) (j : Axis) (n : Lattice) :
    cellDerivative hu j n = cellDerivativeSymbol j n • u n := rfl

/-- If the weak curl and its argument both have one derivative in (L²), then
their first derivatives have the same weak curl relation. -/
protected theorem CellCurl.cellDerivative {a : ℝ} {k : Wave} {u c : CellL2}
    (h : CellCurl a k u c) (hu : CellH1 u) (hc : CellH1 c) (j : Axis) :
    CellCurl a k (cellDerivative hu j) (cellDerivative hc j) := by
  intro n
  change curlL (wave a k n) (cellDerivativeSymbol j n • u n) = cellDerivativeSymbol j n • c n
  rw [map_smul]
  exact congrArg (cellDerivativeSymbol j n • ·) (h n)

/-- Every square-integrable first derivative controls all difference quotients
of that field along its coordinate. -/
theorem cellDifference_norm_le_derivative {u : CellL2} (hu : CellH1 u) (j : Axis)
    {t : ℝ} (ht : t ≠ 0) :
    ‖cellDifference j t u‖ ≤ 2 * ‖cellDerivative hu j‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  let v := cellDerivative hu j
  change ‖cellDifference j t u‖ ^ 2 ≤ (2 * ‖v‖) ^ 2
  rw [mul_pow, ← (squaredModeSum (cellDifference j t u)).tsum_eq,
    ← (squaredModeSum v).tsum_eq, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_) (squaredModeSum _).summable
    ((squaredModeSum v).summable.mul_left _)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [cellDifference_apply, norm_smul, show v n = _ from cellDerivative_apply hu j n,
    norm_smul, norm_cellDerivativeSymbol]
  calc
    _ ≤ (4 * Real.pi * |(n j : ℝ)|) * ‖u n‖ :=
      mul_le_mul_of_nonneg_right (norm_cellDifferenceSymbol_le j ht n) (norm_nonneg _)
    _ = _ := by ring

/-- One derivative of the given constitutive source allows the weak electric
regularity estimate with inhomogeneous graph equations. The electric curl
right-hand side is allowed to be any square-integrable field. -/
theorem cellH1_of_inhomogeneousCellCurl {a : ℝ} (ha : 0 < a) (k : Wave)
    (A : CellL2 →L[ℂ] CellL2) {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (hA : ∀ u, m * ‖u‖^2 ≤ (inner ℂ u (A u)).re)
    (hcomm : ∀ (j : Axis) (t : ℝ), t ≠ 0 → ∀ u : CellL2,
      ‖cellDifference j t (A u) - A (cellDifference j t u)‖ ≤ C * ‖u‖)
    {H E d F : CellL2} (hH : CellCurl a k H (A E + F)) (hE : CellCurl a k E d)
    (hF : CellH1 F) :
    CellH1 E ∧ CellH1 ((curlKernel a k).starProjection E) :=
  cellH1_of_inhomogeneousCellCurl_commutator ha k A hm hC hA hcomm hH hE
    (fun j => ⟨2 * ‖cellDerivative hF j‖, by positivity,
      fun _ ht => cellDifference_norm_le_derivative hF j ht⟩)

/-- Strong (L²) convergence of difference quotients for every field with a
square-integrable first derivative. -/
theorem tendsto_cellDifference_cellDerivative {u : CellL2} (hu : CellH1 u) (j : Axis) :
    Tendsto (fun t => cellDifference j t u) (𝓝[≠] (0 : ℝ)) (𝓝 (cellDerivative hu j)) := by
  let v := cellDerivative hu j
  let δ (t : ℝ) := cellDifference j t u - v
  have hsum : Tendsto (fun t => ∑' n : Lattice, ‖δ t n‖^2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hdom : Summable (fun n : Lattice => (6 * Real.pi)^2 * ((n j : ℝ)^2 * ‖u n‖^2)) :=
      (hu j).mul_left _
    have hmode (n : Lattice) : Tendsto (fun t => ‖δ t n‖^2) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hlim := ((tendsto_cellDifferenceSymbol j n).smul (tendsto_const_nhds (x := u n))).sub
        (tendsto_const_nhds (x := v n))
      simpa only [δ, lp.coeFn_sub, Pi.sub_apply, cellDifference_apply, v, cellDerivative_apply,
        cellDerivativeSymbol, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        hlim.norm.pow 2
    have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ n : Lattice,
        ‖‖δ t n‖^2‖ ≤ (6 * Real.pi)^2 * ((n j : ℝ)^2 * ‖u n‖^2) := by
      filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)] with t ht n
      have ht' : t ≠ 0 := ht
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (n j : ℝ), ← mul_pow, ← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      change ‖cellDifference j t u n - v n‖ ≤ _
      calc
        _ ≤ ‖cellDifference j t u n‖ + ‖v n‖ := norm_sub_le _ _
        _ ≤ (4 * Real.pi * |(n j : ℝ)|) * ‖u n‖ +
            ((2 * Real.pi) * |(n j : ℝ)|) * ‖u n‖ := by
          rw [cellDifference_apply, norm_smul, show v n = _ from cellDerivative_apply hu j n,
            norm_smul, norm_cellDerivativeSymbol]
          exact add_le_add (mul_le_mul_of_nonneg_right (norm_cellDifferenceSymbol_le j ht' n)
            (norm_nonneg _)) le_rfl
        _ = _ := by ring
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hdom hmode hbound
  have hlim : Tendsto (fun t => ‖δ t‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [(squaredModeSum _).tsum_eq] using hsum
  have hnorm : Tendsto (fun t => Real.sqrt (‖δ t‖ ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  have hzero : Tendsto δ (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm)
  have hf := hzero.add (tendsto_const_nhds (x := v))
  simpa only [δ, sub_add_cancel, zero_add] using hf

/-- Uniformly bounded first difference-quotient commutators preserve the first Sobolev domain. -/
theorem cellH1_clm_of_commutator_bound (A : CellL2 →L[ℂ] CellL2) {u : CellL2}
    (hu : CellH1 u) {C : ℝ} (hC : 0 ≤ C)
    (hcomm : ∀ (j : Axis) (t : ℝ), t ≠ 0 →
      ‖cellDifference j t (A u) - A (cellDifference j t u)‖ ≤ C * ‖u‖) :
    CellH1 (A u) := by
  apply cellH1_of_diff_bound
  intro j
  let B := ‖A‖ * (2 * ‖cellDerivative hu j‖) + C * ‖u‖
  refine ⟨B, by dsimp only [B]; positivity, fun t ht => ?_⟩
  calc
    _ = ‖A (cellDifference j t u) + (cellDifference j t (A u) - A (cellDifference j t u))‖ := by
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (cellDifference_norm_le_derivative hu j ht) (norm_nonneg _))) (hcomm j t ht))

theorem cellDerivative_eq_of_tendsto_cellDifference {u v : CellL2} (hu : CellH1 u) {j : Axis}
    (h : Tendsto (fun t => cellDifference j t u) (𝓝[≠] (0 : ℝ)) (𝓝 v)) :
    cellDerivative hu j = v :=
  tendsto_nhds_unique (tendsto_cellDifference_cellDerivative hu j) h

/-- A strong commutator limit gives a Leibniz rule for the corresponding
bounded operator on the first Sobolev domain. -/
theorem cellDerivative_leibniz_of_commutator_limit (A : CellL2 →L[ℂ] CellL2)
    {u : CellL2} (hu : CellH1 u) (hAu : CellH1 (A u)) (v : Axis → CellL2)
    (h : ∀ j, Tendsto (fun t => cellDifference j t (A u) - A (cellDifference j t u))
      (𝓝[≠] (0 : ℝ)) (𝓝 (v j))) :
    ∀ j, cellDerivative hAu j = A (cellDerivative hu j) + v j := by
  have hlim (j : Axis) : Tendsto (fun t => cellDifference j t (A u)) (𝓝[≠] (0 : ℝ))
      (𝓝 (A (cellDerivative hu j) + v j)) := by
    have ha : Tendsto (fun t => A (cellDifference j t u)) (𝓝[≠] (0 : ℝ))
        (𝓝 (A (cellDerivative hu j))) :=
      (A.continuous.tendsto _).comp (tendsto_cellDifference_cellDerivative hu j)
    simpa only [add_sub_cancel] using ha.add (h j)
  exact fun j => cellDerivative_eq_of_tendsto_cellDifference hAu (hlim j)

protected theorem CellH1.add {u v : CellL2} (hu : CellH1 u) (hv : CellH1 v) : CellH1 (u + v) := by
  apply cellH1_of_diff_bound
  intro j
  refine ⟨2 * ‖cellDerivative hu j‖ + 2 * ‖cellDerivative hv j‖, by positivity, fun t ht => ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add
    (cellDifference_norm_le_derivative hu j ht) (cellDifference_norm_le_derivative hv j ht))

protected theorem CellH1.smul {u : CellL2} (hu : CellH1 u) (z : ℂ) : CellH1 (z • u) := by
  apply cellH1_of_diff_bound
  intro j
  refine ⟨‖z‖ * (2 * ‖cellDerivative hu j‖), by positivity, fun t ht => ?_⟩
  rw [map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (cellDifference_norm_le_derivative hu j ht) (norm_nonneg _)

theorem cellH1_zero : CellH1 (0 : CellL2) := by
  apply cellH1_of_diff_bound
  exact fun _ => ⟨0, le_rfl, fun _ _ => by simp only [map_zero, norm_zero, le_refl]⟩

theorem cellDerivative_add {u v : CellL2} (hu : CellH1 u) (hv : CellH1 v) (j : Axis) :
    cellDerivative (hu.add hv) j = cellDerivative hu j + cellDerivative hv j := by
  apply lp.ext
  funext n
  simp only [cellDerivative_apply, lp.coeFn_add, Pi.add_apply, smul_add]

theorem cellDerivative_smul {u : CellL2} (hu : CellH1 u) (z : ℂ) (j : Axis) :
    cellDerivative (hu.smul z) j = z • cellDerivative hu j := by
  apply lp.ext
  funext n
  simp only [cellDerivative_apply, lp.coeFn_smul, Pi.smul_apply]
  exact smul_comm _ _ _

theorem cellDerivative_zero (j : Axis) : cellDerivative cellH1_zero j = 0 := by
  apply lp.ext
  funext n
  change cellDerivativeSymbol j n • (0 : Polarization) = 0
  exact smul_zero _

end Maxwell.Fiber
